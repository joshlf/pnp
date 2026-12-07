/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovPRGClosureOperatorCore
import PNP.AtseriasDalmauWidthDuality
import PNP.SBIKDNFResolutionLowerBounds

/-!
# Closure-Based Width and `k`-DNF Resolution Lower Bounds for Generator Tautologies

This module proves `Res(k)` (`k`-DNF Resolution) lower bounds for Nisan–Wigderson generator
tautologies along the route of Alexander A. Razborov (Annals of Mathematics 181(2):415–472, 2015):
a closure-based adversary gives Resolution width lower bounds that survive random restrictions, and
a switching lemma for small restrictions turns a short `Res(k)` refutation into a narrow Resolution
refutation of a restricted formula.

## Main Components

1. **Closure-consistent partial assignments (Section 1).** `ClosureConsistent G f b s e ρ` says that
   some seed extending `ρ` satisfies every output constraint in the closure of the variables that
   `ρ` assigns. Such assignments falsify no clause of `tauCNF G f b`
   (`ClosureConsistent.locallyConsistent`), are inherited by sub-assignments, and extend to any
   further variable whenever the enlarged closure stays within `s` rows
   (`ClosureConsistent.forth`).
2. **Closure width lower bound (Section 2).** On an `(r, c)`-boundary expander with `q`-immune
   predicates (`q ≤ d < c + q`), the closure-consistent assignments of size at most `M` form an
   Atserias–Dalmau consistency family (`closureFamily`), so every DAG-like Resolution refutation of
   `tauCNF G f b` has width at least `M` (`tauCNF_width_ge_of_closure`), in particular at least
   `(c + q - d) * (r / 2)` (`tauCNF_width_ge_half`).
3. **XOR-encoded generator tautologies (Section 3).** `liftedTau G f b K` writes each seed bit as
   the XOR of `K + 1` fresh variables. Its semantics are exact (`liftXorCNF_eval`), and it is
   unsatisfiable exactly when `b` is not an output of the generator (`liftedTau_unsat_iff`).
4. **`Res(k)` lower bounds (Section 4).** Combining the closure width bound with the library's
   small-restriction switching lemma gives `liftedTau_resK_lb`. On the explicit degree-`8`
   expander with `n = 1208 * R ^ (2 * (k ^ 2 + 1))` seed bits and `7 ≤ q ≤ 8` (covering
   `xorPred 8` and the non-linear `xorAndPred 8`), every `Res(k)` refutation of the encoded
   tautology has symbol size greater than `2 ^ (R ^ (k ^ 2 + 1) - 2) = 2 ^ (√(n / 1208) - 2)`
   (`explicit_liftedTau_resK_exp_lb`), for every fixed `k`.

## Scope

- The `Res(k)` bound concerns the XOR-encoded formula `liftedTau`, not `tauCNF G f b` itself. Under
  independent random restrictions of the plain seed bits, a constant fraction of output rows has all
  `d = 8` inputs fixed, so the restricted plain formula typically contains falsified clauses. The
  XOR encoding, taken from Segerlind, Buss, and Impagliazzo, keeps the restricted formula hard. The
  paper's own treatment of restrictions (its encoding of the generator and its strengthened
  switching lemma) and its regime of very large stretch are not formalized here.
- The switching step is the library's small-restriction switching lemma of Segerlind, Buss, and
  Impagliazzo (2004), with its original parameters.
- The explicit base generator has `m = 2 * n` outputs; the encoded formula has `n * (K + 1)`
  variables with `K = 4 * (k ^ 2 + 1) + 16`, which exceeds `m`.
- The closure width bound is an independent proof of a bound of the same order as the library's
  `absrw_nw_kImmune_res_width_lb`.

## References

- Alexander A. Razborov (2015), *Pseudorandom generators hard for `k`-DNF resolution and polynomial
  calculus resolution*, Annals of Mathematics 181(2):415–472, `doi:10.4007/annals.2015.181.2.1`.
- Nathan Segerlind, Sam Buss, and Russell Impagliazzo (2004), *A switching lemma for small
  restrictions and lower bounds for `k`-DNF resolution*, SIAM J. Comput. 33(5):1171–1200.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3):323–334.
-/

set_option linter.unusedSectionVars false

namespace PNP.RazborovPRGResKLowerBound

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ABSRWGenerator hiding Word
open PNP.ABSRWGeneratorTautologyCore
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.ResKCoreAndHierarchy
open PNP.SBIKDNFResolutionLowerBounds
open PNP.ResKSwitchingAndSeparations
open PNP.ResKSwitchingCore
open PNP.RazborovPRGClosureOperatorCore

variable {m n d : Nat}

/-! ## Section 1: Closure-Consistent Partial Assignments -/

/-- The set of variables assigned by a partial assignment `ρ`. -/
def domSet (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- Membership in `domSet ρ`. -/
theorem mem_domSet (ρ : PartialAssign n) (v : Fin n) : v ∈ domSet ρ ↔ (ρ v).isSome = true := by
  simp [domSet]

/-- The number of assigned variables, `assignCard ρ`, is the size of `domSet ρ`. -/
theorem assignCard_eq_card_domSet (ρ : PartialAssign n) : assignCard ρ = (domSet ρ).card := by
  have hnd := assignDom_nodup ρ
  rw [assignCard, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  rw [List.mem_toFinset, mem_assignDom_iff, mem_domSet]

/-- A total seed `x` extends the partial assignment `ρ`. -/
def Agrees (ρ : PartialAssign n) (x : Assignment n) : Prop :=
  ∀ v a, ρ v = some a → x v = a

/-- **Closure-consistent partial assignments.** `ρ` is closure-consistent (for block size `s` and
excess `e`) when some seed extending `ρ` satisfies every output constraint in the closure of the
assigned variables. -/
def ClosureConsistent (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) (s e : Nat) (ρ : PartialAssign n) : Prop :=
  ∃ x : Assignment n, Agrees ρ x ∧ ∀ i ∈ closure G s e (domSet ρ), RowSat G f b x i

/-- A sub-assignment has a smaller domain. -/
theorem domSet_mono_of_subAssign {ρ₁ ρ₂ : PartialAssign n} (h : SubAssign ρ₁ ρ₂) :
    domSet ρ₁ ⊆ domSet ρ₂ := by
  intro v hv
  rw [mem_domSet] at hv ⊢
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
  rw [h v a ha]
  rfl

/-- Closure consistency is inherited by sub-assignments. -/
theorem ClosureConsistent.mono {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {s e : Nat}
    {ρ₁ ρ₂ : PartialAssign n} (h : ClosureConsistent G f b s e ρ₂) (hsub : SubAssign ρ₁ ρ₂) :
    ClosureConsistent G f b s e ρ₁ := by
  obtain ⟨x, hx, hsat⟩ := h
  exact ⟨x, fun v a ha => hx v a (hsub v a ha),
    fun i hi => hsat i (closure_mono G s e (domSet_mono_of_subAssign hsub) hi)⟩

/-- A clause falsified by `ρ` is falsified by every seed extending `ρ`. -/
theorem clause_eval_false_of_falsifiedBy {ρ : PartialAssign n} {x : Assignment n}
    (hx : Agrees ρ x) {c : Clause n} (hc : c.falsifiedBy ρ = true) : Clause.eval c x = false := by
  rw [Clause.falsifiedBy_iff] at hc
  cases hce : Clause.eval c x with
  | false => rfl
  | true =>
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c x).mp hce
    have hxl := hx _ _ (hc l hl)
    simp only [Lit.eval, hxl, beq_iff_eq] at hle
    cases hs : l.sign <;> simp [hs] at hle

/-- Closure-consistent assignments falsify no clause of `tauCNF G f b` (blocks of size `1`
suffice: a falsified clause assigns every neighbor of its row, which forces the row into the
closure). -/
theorem ClosureConsistent.locallyConsistent {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {s e : Nat} (hs : 1 ≤ s)
    {ρ : PartialAssign n} (h : ClosureConsistent G f b s e ρ) :
    LocallyConsistent (tauCNF G f b) ρ := by
  obtain ⟨x, hx, hsat⟩ := h
  rw [locallyConsistent_iff]
  intro c hc
  cases hcf : c.falsifiedBy ρ with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hci
    have hfals := (Clause.falsifiedBy_iff ρ _).mp hcf
    have hnbr : rowNbr G i ⊆ domSet ρ := by
      intro u hu
      obtain ⟨p, rfl⟩ := (mem_rowNbr G i u).mp hu
      have hl : (⟨G.nbr i p, !(v p)⟩ : Lit n) ∈ forbidLocalClause (G.nbr i) v :=
        List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩
      have h1 := hfals _ hl
      rw [mem_domSet]
      simp only at h1
      rw [h1]
      rfl
    have hrow := hsat i (mem_closure_of_rowNbr_subset G e hs hnbr)
    have hrows := (tauRowClauses_eval_iff G f b i x).mpr hrow
    have hct := (CNF.eval_eq_true_iff _ x).mp hrows _ hci
    rw [clause_eval_false_of_falsifiedBy hx hcf] at hct
    cases hct

/-- **One more variable.** If `ρ` is closure-consistent with excess `d - q` and the closure of
`dom(ρ) ∪ {v}` has at most `s` rows, then `v` can be assigned so that the result stays
closure-consistent. -/
theorem ClosureConsistent.forth {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {s q : Nat} (hqd : q ≤ d)
    (himm : ∀ i, IsKImmunePred (f i) q) {ρ : PartialAssign n}
    (h : ClosureConsistent G f b s (d - q) ρ) (v : Fin n)
    (hcl : (closure G s (d - q) (insert v (domSet ρ))).card ≤ s) :
    ∃ a : Bool, ClosureConsistent G f b s (d - q) (assignSet ρ v a) := by
  obtain ⟨x, hx, hsat⟩ := h
  obtain ⟨x', hagree, hsat'⟩ := closure_extend G f b hqd himm (domSet ρ) x hsat
    (closure G s (d - q) (insert v (domSet ρ))) hcl
  refine ⟨x' v, x', fun u a hu => ?_, fun i hi => ?_⟩
  · by_cases huv : u = v
    · subst huv
      rw [assignSet_self] at hu
      exact Option.some.inj hu
    · rw [assignSet_ne ρ huv] at hu
      have hud : u ∈ domSet ρ := by rw [mem_domSet, hu]; rfl
      rw [hagree u (subset_colClosure G s (d - q) (domSet ρ) hud)]
      exact hx u a hu
  · have hdom : domSet (assignSet ρ v (x' v)) = insert v (domSet ρ) := by
      ext u
      rw [mem_domSet, Finset.mem_insert, mem_domSet]
      by_cases huv : u = v
      · subst huv
        simp
      · rw [assignSet_ne ρ huv]
        simp [huv]
    rw [hdom] at hi
    exact hsat' i (Finset.mem_union_right _ hi)

/-! ## Section 2: The Closure Consistency Family and the Width Lower Bound -/

/-- **Closure strategy as an Atserias–Dalmau consistency family.** On an `(r, c)`-boundary expander
with `q`-immune predicates (`q ≤ d < c + q`, slack `γ = c + q - d`), block size `1 ≤ s ≤ r`, and
`M ≤ γ * s`, `M ≤ γ * (r - s)`, the closure-consistent partial assignments of size at most `M` form
an `M`-consistency family for `tauCNF G f b`. -/
noncomputable def closureFamily {G : BipartiteGenGraph m n d} {r c s q M : Nat}
    (hexp : IsExpander G r c) (hsr : s ≤ r) (hs : 1 ≤ s) (hqd : q ≤ d) (hdcq : d < c + q)
    (hMs : M ≤ (c + q - d) * s) (hMr : M ≤ (c + q - d) * (r - s))
    (f : Fin m → (Fin d → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin m → Bool) : KConsistencyFamily (tauCNF G f b) M where
  mem ρ := assignCard ρ ≤ M ∧ ClosureConsistent G f b s (d - q) ρ
  witness := emptyAssign n
  witness_mem := by
    refine ⟨by simp, fun _ => false, fun v a h => by simp [emptyAssign] at h, fun i hi => ?_⟩
    have hdom : domSet (emptyAssign n) = ∅ := by
      ext v
      simp [mem_domSet, emptyAssign]
    rw [hdom, closure_empty_eq (γ := c + q - d) hexp hsr (by omega) (by omega)] at hi
    simp at hi
  card_le := fun h => h.1
  locally_consistent := fun h => h.2.locallyConsistent hs
  downward_closed := fun h hsub =>
    ⟨le_trans (assignCard_mono_of_subAssign hsub) h.1, h.2.mono hsub⟩
  forth := by
    intro ρ v hρ hcard
    by_cases hv : (ρ v).isSome
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
      refine ⟨a, ?_⟩
      rw [assignSet_eq_self_of_some ha]
      exact hρ
    · have hnone : ρ v = none := Option.not_isSome_iff_eq_none.mp hv
      have hvd : v ∉ domSet ρ := by rw [mem_domSet]; exact hv
      have hcardJ : (insert v (domSet ρ)).card ≤ M := by
        rw [Finset.card_insert_of_notMem hvd, ← assignCard_eq_card_domSet]
        exact hcard
      have hsize := closure_card_le (γ := c + q - d) (e := d - q) (J := insert v (domSet ρ))
        hexp hsr (by omega) (by omega) (le_trans hcardJ hMr)
      have hcl : (closure G s (d - q) (insert v (domSet ρ))).card ≤ s := by
        by_contra hlt
        push Not at hlt
        have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < c + q - d by omega)
        omega
      obtain ⟨a, ha⟩ := hρ.2.forth hqd himm v hcl
      refine ⟨a, ?_, ha⟩
      rw [assignCard_assignSet_of_none hnone]
      exact hcard

/-- **Closure-based Resolution width lower bound.** Under the hypotheses of `closureFamily`, every
DAG-like Resolution refutation of `tauCNF G f b` has width at least `M`. -/
theorem tauCNF_width_ge_of_closure {G : BipartiteGenGraph m n d} {r c s q M : Nat}
    (hexp : IsExpander G r c) (hsr : s ≤ r) (hs : 1 ≤ s) (hqd : q ≤ d) (hdcq : d < c + q)
    (hMs : M ≤ (c + q - d) * s) (hMr : M ≤ (c + q - d) * (r - s))
    (f : Fin m → (Fin d → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin m → Bool) (π : DAGResProof (tauCNF G f b)) : M ≤ π.width := by
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  by_contra hlt
  push Not at hlt
  exact kConsistencyFamily_blocks_width_k_refutation
    (closureFamily hexp hsr hs hqd hdcq hMs hMr f himm b) π (by omega)

/-- **Closure width bound at half the expansion radius.** On an `(r, c)`-boundary expander with
`2 ≤ r` and `q`-immune predicates (`q ≤ d < c + q`), every DAG-like Resolution refutation of
`tauCNF G f b` has width at least `(c + q - d) * (r / 2)`. -/
theorem tauCNF_width_ge_half {G : BipartiteGenGraph m n d} {r c q : Nat}
    (hexp : IsExpander G r c) (hr : 2 ≤ r) (hqd : q ≤ d) (hdcq : d < c + q)
    (f : Fin m → (Fin d → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin m → Bool) (π : DAGResProof (tauCNF G f b)) : (c + q - d) * (r / 2) ≤ π.width :=
  tauCNF_width_ge_of_closure (s := r / 2) hexp (Nat.div_le_self r 2) (by omega) hqd hdcq le_rfl
    (Nat.mul_le_mul_left _ (by omega)) f himm b π

/-! ## Section 3: XOR-Encoded Generator Tautologies -/

/-- XOR of the values of `y` on the variable list `zs`. -/
def xorOf {N : Nat} (y : Assignment N) : List (Fin N) → Bool
  | [] => false
  | z :: zs => bne (y z) (xorOf y zs)

/-- Prefixing every clause of `cs` with literal `l` yields a CNF true exactly when `l` is true or
`cs` is true. -/
theorem cnf_eval_map_cons {N : Nat} (l : Lit N) (cs : CNF N) (y : Assignment N) :
    CNF.eval (cs.map (l :: ·)) y = true ↔ l.eval y = true ∨ CNF.eval cs y = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h
    by_cases hl : l.eval y = true
    · exact Or.inl hl
    · refine Or.inr fun c hc => ?_
      have h1 := h (l :: c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      obtain ⟨l', hl', hle⟩ := (Clause.eval_eq_true_iff _ y).mp h1
      rcases List.mem_cons.mp hl' with rfl | hl'c
      · exact absurd hle hl
      · exact (Clause.eval_eq_true_iff c y).mpr ⟨l', hl'c, hle⟩
  · rintro (hl | hcs) c hc
    · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
      exact (Clause.eval_eq_true_iff _ y).mpr ⟨l, List.mem_cons_self, hl⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨l', hl', hle⟩ := (Clause.eval_eq_true_iff c' y).mp (hcs c' hc')
      exact (Clause.eval_eq_true_iff _ y).mpr ⟨l', List.mem_cons_of_mem _ hl', hle⟩

/-- **Semantics of XOR blocks.** `xorBlockClauses zs sgn` holds exactly when the XOR of the
variables `zs` equals `sgn`. -/
theorem xorBlockClauses_eval {N : Nat} (y : Assignment N) :
    ∀ (zs : List (Fin N)) (sgn : Bool),
      CNF.eval (xorBlockClauses zs sgn) y = true ↔ xorOf y zs = sgn
  | [], false => by simp [xorBlockClauses, xorOf, CNF.eval_eq_true_iff]
  | [], true => by
      simp only [xorBlockClauses, xorOf, CNF.eval_eq_true_iff, List.mem_singleton, forall_eq]
      simp
  | [z], sgn => by
      simp only [xorBlockClauses, xorOf, CNF.eval_eq_true_iff, List.mem_singleton, forall_eq,
        Clause.eval_eq_true_iff, exists_eq_left, Lit.eval, beq_iff_eq]
      cases y z <;> cases sgn <;> simp
  | z :: z₂ :: zs, sgn => by
      have ih1 := xorBlockClauses_eval y (z₂ :: zs) sgn
      have ih2 := xorBlockClauses_eval y (z₂ :: zs) (!sgn)
      simp only [xorBlockClauses]
      rw [CNF.eval_eq_true_iff]
      simp only [List.mem_append]
      have hA := cnf_eval_map_cons (⟨z, true⟩ : Lit N) (xorBlockClauses (z₂ :: zs) sgn) y
      have hB := cnf_eval_map_cons (⟨z, false⟩ : Lit N) (xorBlockClauses (z₂ :: zs) (!sgn)) y
      rw [CNF.eval_eq_true_iff] at hA hB
      rw [ih1] at hA
      rw [ih2] at hB
      constructor
      · intro h
        have h1 := hA.mp fun c hc => h c (Or.inl hc)
        have h2 := hB.mp fun c hc => h c (Or.inr hc)
        simp only [Lit.eval, beq_iff_eq] at h1 h2
        show bne (y z) (xorOf y (z₂ :: zs)) = sgn
        cases hyz : y z <;> cases hx : xorOf y (z₂ :: zs) <;> cases sgn <;> simp_all
      · intro h c hc
        have h' : bne (y z) (xorOf y (z₂ :: zs)) = sgn := h
        rcases hc with hc | hc
        · refine hA.mpr ?_ c hc
          simp only [Lit.eval, beq_iff_eq]
          cases hyz : y z <;> cases hx : xorOf y (z₂ :: zs) <;> cases sgn <;> simp_all
        · refine hB.mpr ?_ c hc
          simp only [Lit.eval, beq_iff_eq]
          cases hyz : y z <;> cases hx : xorOf y (z₂ :: zs) <;> cases sgn <;> simp_all

/-- The base seed encoded by a lifted assignment: bit `u` is the XOR of block `u`. -/
def compress {M K : Nat} (y : Assignment (M * (K + 1))) : Assignment M :=
  fun u => xorOf y (blockVarsList M K u)

/-- **Semantics of lifted clauses.** `liftXorClause M K C` holds under `y` exactly when `C` holds
under the compressed seed `compress y`. -/
theorem liftXorClause_eval {M K : Nat} (y : Assignment (M * (K + 1))) :
    ∀ C : Clause M, CNF.eval (liftXorClause M K C) y = true ↔ Clause.eval C (compress y) = true
  | [] => by
      simp [liftXorClause, CNF.eval_eq_true_iff, Clause.eval_eq_true_iff]
  | l :: ls => by
      have ih := liftXorClause_eval y ls
      have hblk := xorBlockClauses_eval y (blockVarsList M K l.var) l.sign
      simp only [liftXorClause]
      rw [CNF.eval_eq_true_iff]
      rw [CNF.eval_eq_true_iff] at hblk ih
      have hcons : Clause.eval (l :: ls) (compress y) = true ↔
          xorOf y (blockVarsList M K l.var) = l.sign ∨ Clause.eval ls (compress y) = true := by
        rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
        simp only [List.mem_cons, exists_eq_or_imp, Lit.eval, compress, beq_iff_eq]
      rw [hcons, ← hblk, ← ih]
      constructor
      · intro h
        by_cases hA : ∀ c₁ ∈ xorBlockClauses (blockVarsList M K l.var) l.sign, c₁.eval y = true
        · exact Or.inl hA
        · push Not at hA
          obtain ⟨c₁, hc₁, hc₁f⟩ := hA
          refine Or.inr fun c₂ hc₂ => ?_
          have h12 := h (c₁ ++ c₂) (List.mem_flatMap.mpr ⟨c₁, hc₁, List.mem_map.mpr ⟨c₂, hc₂, rfl⟩⟩)
          obtain ⟨l', hl', hle⟩ := (Clause.eval_eq_true_iff _ y).mp h12
          rcases List.mem_append.mp hl' with h1 | h2
          · exact absurd ((Clause.eval_eq_true_iff c₁ y).mpr ⟨l', h1, hle⟩) (by simp [hc₁f])
          · exact (Clause.eval_eq_true_iff c₂ y).mpr ⟨l', h2, hle⟩
      · intro h c hc
        obtain ⟨c₁, hc₁, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hc
        rcases h with hA | hB
        · obtain ⟨l', hl', hle⟩ := (Clause.eval_eq_true_iff c₁ y).mp (hA c₁ hc₁)
          exact (Clause.eval_eq_true_iff _ y).mpr ⟨l', List.mem_append_left _ hl', hle⟩
        · obtain ⟨l', hl', hle⟩ := (Clause.eval_eq_true_iff c₂ y).mp (hB c₂ hc₂)
          exact (Clause.eval_eq_true_iff _ y).mpr ⟨l', List.mem_append_right _ hl', hle⟩

/-- **Semantics of XOR-lifted CNFs.** `liftXorCNF H K` holds under `y` exactly when `H` holds under
`compress y`. -/
theorem liftXorCNF_eval {M K : Nat} (H : CNF M) (y : Assignment (M * (K + 1))) :
    CNF.eval (liftXorCNF H K) y = CNF.eval H (compress y) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h C hC
    exact (liftXorClause_eval y C).mp
      ((CNF.eval_eq_true_iff _ y).mpr fun c hc => h c (List.mem_flatMap.mpr ⟨C, hC, hc⟩))
  · intro h c hc
    obtain ⟨C, hC, hcC⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff _ y).mp ((liftXorClause_eval y C).mpr (h C hC)) c hcC

/-- XOR over variables that are all `false` is `false`. -/
theorem xorOf_eq_false_of_all {N : Nat} {y : Assignment N} :
    ∀ zs : List (Fin N), (∀ z ∈ zs, y z = false) → xorOf y zs = false
  | [], _ => rfl
  | z :: zs, h => by
      simp only [xorOf, h z List.mem_cons_self,
        xorOf_eq_false_of_all zs fun z' hz' => h z' (List.mem_cons_of_mem _ hz')]
      rfl

/-- Encode a base seed `x` by placing `x u` on coordinate `0` of block `u` and `false` elsewhere. -/
def spread {M K : Nat} (x : Assignment M) : Assignment (M * (K + 1)) :=
  fun v => if (varCoord v).val = 0 then x (varBlock v) else false

/-- Compressing a spread seed recovers it. -/
theorem compress_spread {M K : Nat} (x : Assignment M) : compress (spread (K := K) x) = x := by
  funext u
  simp only [compress, blockVarsList]
  rw [List.finRange_succ, List.map_cons, List.map_map, xorOf]
  have h0 : spread (K := K) x (blockVar M K u 0) = x u := by
    simp [spread]
  rw [h0, xorOf_eq_false_of_all]
  · cases x u <;> rfl
  · intro z hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    simp [spread]

/-- **XOR-encoded generator tautology (`liftedTau G f b K`).** Each seed bit `x_j` of the
Nisan–Wigderson generator `(G, f)` is written as the XOR of `K + 1` fresh variables, and every
clause of `tauCNF G f b` is expanded accordingly. The formula has `n * (K + 1)` variables. -/
def liftedTau (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) (K : Nat) : CNF (n * (K + 1)) :=
  liftXorCNF (tauCNF G f b) K

/-- **The encoded formula is a tautology exactly for non-outputs.** `liftedTau G f b K` is
unsatisfiable iff `b` is not in the range of the generator `NW_{G, f}`. -/
theorem liftedTau_unsat_iff (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) (K : Nat) :
    (liftedTau G f b K).Unsatisfiable ↔ ¬ InNWRange G f b := by
  rw [← tauCNF_unsat_iff]
  constructor
  · intro h x
    have hy := h (spread (K := K) x)
    rw [liftedTau, liftXorCNF_eval, compress_spread] at hy
    exact hy
  · intro h y
    rw [liftedTau, liftXorCNF_eval]
    exact h (compress y)

/-! ## Section 4: The `Res(k)` Lower Bound for XOR-Encoded Generator Tautologies -/

/-- **`Res(k)` lower bound from the closure width bound.** Let `G` be an `(r, c)`-boundary expander
with `2 ≤ r`, and let every `f i` be `q`-immune with `q ≤ d < c + q`; write
`W = (c + q - d) * (r / 2)`. Use independent small restrictions with `4 * R` codes over the
`n * (K + 1)` encoded variables. If bad restrictions are rare (`2 * (n * (K + 1)) * 2 ^ K <
(4 * R) ^ K`), the restricted clause width `d * (K + 1)` is below `W`, and the switching height
satisfies `3 * ((1 + k * (4 * R) ^ k) ^ k * (s + 1)) ≤ W`, then every `Res(k)` refutation of
`liftedTau G f b K` has symbol size greater than `2 ^ (s - 1)`. -/
theorem liftedTau_resK_lb {G : BipartiteGenGraph m n d} {r c q : Nat}
    (hexp : IsExpander G r c) (hr : 2 ≤ r) (hqd : q ≤ d) (hdcq : d < c + q)
    (f : Fin m → (Fin d → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin m → Bool) (k K R s : Nat) (hR : 1 ≤ R) (hs : 1 ≤ s)
    (hbad : 2 * (n * (K + 1)) * 2 ^ K < (4 * R) ^ K)
    (hw1 : d * (K + 1) < (c + q - d) * (r / 2))
    (hw2 : 3 * ((1 + k * (4 * R) ^ k) ^ k * (s + 1)) ≤ (c + q - d) * (r / 2))
    (π : ResKProof k (liftedTau G f b K)) : 2 ^ (s - 1) < π.symbolSize :=
  sbi_resK_liftXor_lb k K R s d ((c + q - d) * (r / 2)) (tauCNF G f b) hR hs
    (fun C hC => le_of_eq (tauCNF_clause_len G f b C hC))
    (fun δ => tauCNF_width_ge_half hexp hr hqd hdcq f himm b δ) hbad hw1 hw2 π

/-- `2416 * (K + 1) < 2 ^ K` for `K ≥ 16`. -/
private theorem mul_succ_lt_two_pow (K : Nat) (hK : 16 ≤ K) : 2416 * (K + 1) < 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K _ ih =>
      rw [pow_succ]
      omega

/-- **Explicit exponential `Res(k)` lower bound.** Fix `k` and `R ≥ 3 * sbiLiftConst k + 32 * k ^ 2
+ 200`, let `n = 1208 * R ^ (2 * (k ^ 2 + 1))`, and let `G = explicitNWGenGraph n hn` (`2 * n`
outputs, `d = 8`). For every family of `q`-immune predicates with `7 ≤ q ≤ 8` (for instance
`xorPred 8`, or the non-linear `xorAndPred 8`) and every target `b`, every `Res(k)` refutation of
the XOR-encoded generator tautology `liftedTau G f b (4 * (k ^ 2 + 1) + 16)` has symbol size greater
than `2 ^ (R ^ (k ^ 2 + 1) - 2)`, which is `2 ^ (√(n / 1208) - 2)`. -/
theorem explicit_liftedTau_resK_exp_lb (k R : Nat) (hR : 3 * sbiLiftConst k + 32 * k ^ 2 + 200 ≤ R)
    (n : Nat) (hn : 8 ≤ n) (hnR : n = 1208 * R ^ (2 * (k ^ 2 + 1))) (q : Nat) (hq7 : 7 ≤ q)
    (hq8 : q ≤ 8) (f : Fin (2 * n) → (Fin 8 → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin (2 * n) → Bool)
    (π : ResKProof k (liftedTau (explicitNWGenGraph n hn) f b (4 * (k ^ 2 + 1) + 16))) :
    2 ^ (R ^ (k ^ 2 + 1) - 2) < π.symbolSize := by
  have hR1 : 1 ≤ R := by omega
  have hTpos : 0 < R ^ (2 * (k ^ 2 + 1)) := Nat.pow_pos hR1
  have hRT : R ≤ R ^ (2 * (k ^ 2 + 1)) := Nat.le_self_pow (by omega) R
  have hRs : R ≤ R ^ (k ^ 2 + 1) := Nat.le_self_pow (by omega) R
  have hr : n / 604 = 2 * R ^ (2 * (k ^ 2 + 1)) := by rw [hnR]; omega
  have hhalf : n / 604 / 2 = R ^ (2 * (k ^ 2 + 1)) := by rw [hr]; omega
  have hexp := explicitNWGenGraph_isExpander n hn
  have hW : R ^ (2 * (k ^ 2 + 1)) ≤ (2 + q - 8) * (n / 604 / 2) := by
    rw [hhalf]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hKk : 2 * (k ^ 2 + 1) ≤ 4 * (k ^ 2 + 1) + 16 := by omega
  have h2416 := mul_succ_lt_two_pow (4 * (k ^ 2 + 1) + 16) (by omega)
  have hbad : 2 * (n * (4 * (k ^ 2 + 1) + 16 + 1)) * 2 ^ (4 * (k ^ 2 + 1) + 16) <
      (4 * R) ^ (4 * (k ^ 2 + 1) + 16) := by
    have h4 : (4 * R) ^ (4 * (k ^ 2 + 1) + 16) = 2 ^ (4 * (k ^ 2 + 1) + 16) *
        R ^ (4 * (k ^ 2 + 1) + 16) * 2 ^ (4 * (k ^ 2 + 1) + 16) := by
      rw [show (4 : Nat) * R = 2 * 2 * R by ring, mul_pow, mul_pow]
      ring
    rw [h4]
    have hTK : R ^ (2 * (k ^ 2 + 1)) ≤ R ^ (4 * (k ^ 2 + 1) + 16) := Nat.pow_le_pow_right hR1 hKk
    calc 2 * (n * (4 * (k ^ 2 + 1) + 16 + 1)) * 2 ^ (4 * (k ^ 2 + 1) + 16)
        = 2416 * (4 * (k ^ 2 + 1) + 16 + 1) * R ^ (2 * (k ^ 2 + 1)) *
            2 ^ (4 * (k ^ 2 + 1) + 16) := by rw [hnR]; ring
      _ < 2 ^ (4 * (k ^ 2 + 1) + 16) * R ^ (2 * (k ^ 2 + 1)) * 2 ^ (4 * (k ^ 2 + 1) + 16) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2416 hTpos)
            (Nat.pow_pos (by norm_num))
      _ ≤ 2 ^ (4 * (k ^ 2 + 1) + 16) * R ^ (4 * (k ^ 2 + 1) + 16) *
            2 ^ (4 * (k ^ 2 + 1) + 16) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTK)
  have hw1 : 8 * (4 * (k ^ 2 + 1) + 16 + 1) < (2 + q - 8) * (n / 604 / 2) := by omega
  have hA := height_factor_le k R hR1
  have hsT : R ^ (k ^ 2 + 1) - 1 + 1 = R ^ (k ^ 2 + 1) := by omega
  have hw2 : 3 * ((1 + k * (4 * R) ^ k) ^ k * (R ^ (k ^ 2 + 1) - 1 + 1)) ≤
      (2 + q - 8) * (n / 604 / 2) := by
    rw [hsT]
    have hsplit : R ^ (2 * (k ^ 2 + 1)) = R * R ^ (k * k + (k ^ 2 + 1)) := by
      rw [← pow_succ']
      congr 1
      ring
    refine le_trans ?_ hW
    rw [hsplit]
    calc 3 * ((1 + k * (4 * R) ^ k) ^ k * R ^ (k ^ 2 + 1))
        ≤ 3 * (sbiLiftConst k * R ^ (k * k) * R ^ (k ^ 2 + 1)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hA)
      _ = (3 * sbiLiftConst k) * R ^ (k * k + (k ^ 2 + 1)) := by rw [pow_add]; ring
      _ ≤ R * R ^ (k * k + (k ^ 2 + 1)) := Nat.mul_le_mul_right _ (by omega)
  have h := liftedTau_resK_lb hexp (by omega) (by omega : q ≤ 8) (by omega : 8 < 2 + q) f himm b
    k (4 * (k ^ 2 + 1) + 16) R (R ^ (k ^ 2 + 1) - 1) hR1 (by omega) hbad hw1 hw2 π
  have hs : R ^ (k ^ 2 + 1) - 1 - 1 = R ^ (k ^ 2 + 1) - 2 := by omega
  rwa [hs] at h

end PNP.RazborovPRGResKLowerBound
