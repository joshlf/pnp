/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakPigeonholeResArbitraryMCore

/-!
# Pigeon-Width Engine for Weak Pigeonhole Refutations with Arbitrarily Many Pigeons

The resolution lower bounds of Raz (*JACM* 2004) and Razborov (*TCS* 2003) for `wphpCNF m n` must
be insensitive to the number of pigeons `m`, which may be exponential in `n`. The Ben-Sasson–Wigderson
width–size relation `S ≥ 2 ^ ((w - w₀) ^ 2 / N)` cannot be used directly, because `N = m * n` and
the initial width is already `n`. Razborov's remedy is to measure clauses by the *pigeons* they
mention rather than by their literals. This module develops the `m`-independent ingredients of that
approach, all proved without any assumption on `m`:

1. **Critical matching semantics (`CritSat`).** A clause `C` is critically implied by a pigeon list
   `S` when every partial matching (list of pigeon–hole pairs with distinct pigeons and distinct
   holes) that places every pigeon of `S` satisfies `C`. Axioms are implied by at most one pigeon,
   implication is subadditive under resolution (`critSat_resolve`), and the empty clause is not
   implied by any list of at most `n` pigeons (`not_critSat_nil`), whatever `m` is.
2. **Progress lemma (`dagRes_exists_medium_clause`).** For every `2 ≤ t ≤ n + 1`, every `DAGRes`
   refutation of `fwphpCNF m n` contains a clause implied by fewer than `2 * t` pigeons but by no
   list of fewer than `t` pigeons.
3. **Pigeon-width lemma (`pigeonWidth_of_minimal`).** A clause whose minimal implying pigeon list
   has length `s` mentions at least `min s (n + 1 - s)` distinct pigeons. The argument is a
   minimal-counterexample matching argument that never looks at pigeons outside the matching.
4. **Pigeon-width lower bound (`fwphp_dagRes_pigeonWidth_lb`).** For `n ≥ 4` and every `m`, every
   `DAGRes` refutation of `fwphpCNF m n` (and of `wphpCNF m n`) contains a clause mentioning at least
   `(n + 2) / 3` distinct pigeons, while every axiom mentions at most two.
5. **Pigeon pruning (`fwphp_dagRes_prune`).** Every refutation of size `S` is literally a
   refutation of the relativized formula `fwphpOn U n` whose pigeon clauses come from a duplicate-free
   list `U` with `n + 1 ≤ |U| ≤ S`. This is the reduction that turns bounds depending on the number of
   pigeons into bounds independent of `m`.
6. **Hole-width restriction count (`survivors_le_of_hole_width`).** If a clause contains, for every
   pigeon of a list `P`, at least `w` positive literals `x_{p, j}`, then at most `(n - w) ^ |P|` of the
   `n ^ |P|` hole assignments of `P` leave it unsatisfied (exact count: `survivors_length`). The count
   involves only the pigeons of `P`, so it is independent of `m`.

## Scope

These are the combinatorial, `m`-independent components of the pseudo-width method. They do not by
themselves give an exponential size lower bound; the size bound is assembled in
`PNP.RazRazborovWPHPDAGResLB`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovPseudoWidthWPHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM

/-! ## Section 1: Partial Matchings and Critical Implication -/

/-- A list of pigeon–hole pairs with distinct pigeons and distinct holes. -/
def IsListMatching {m n : Nat} (M : List (Fin m × Fin n)) : Prop :=
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup

/-- The total assignment induced by a list matching: `x_{p, j}` is true iff `(p, j) ∈ M`. -/
def matchAssign {m n : Nat} (M : List (Fin m × Fin n)) : Assignment (m * n) :=
  fun v => M.any fun pr => decide (wphpVar m n pr.1 pr.2 = v)

/-- Reading `x_{p, j}` under a list matching tests membership of `(p, j)`. -/
theorem matchAssign_var {m n : Nat} (M : List (Fin m × Fin n)) (p : Fin m) (j : Fin n) :
    matchAssign M (wphpVar m n p j) = true ↔ (p, j) ∈ M := by
  simp only [matchAssign, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q, k⟩, hqk, h⟩
    obtain ⟨rfl, rfl⟩ := wphpVar_inj h
    exact hqk
  · intro h; exact ⟨(p, j), h, rfl⟩

/-- In a list matching, a hole receives at most one pigeon. -/
theorem IsListMatching.hole_inj {m n : Nat} {M : List (Fin m × Fin n)} (hM : IsListMatching M)
    {p q : Fin m} {j : Fin n} (hp : (p, j) ∈ M) (hq : (q, j) ∈ M) : p = q := by
  have := List.inj_on_of_nodup_map hM.2 hp hq rfl
  simpa using this

/-- In a list matching, a pigeon sits in at most one hole. -/
theorem IsListMatching.pigeon_inj {m n : Nat} {M : List (Fin m × Fin n)} (hM : IsListMatching M)
    {p : Fin m} {j k : Fin n} (hj : (p, j) ∈ M) (hk : (p, k) ∈ M) : j = k := by
  have := List.inj_on_of_nodup_map hM.1 hj hk rfl
  simpa using this

/-- Sublists of list matchings are list matchings. -/
theorem IsListMatching.sublist {m n : Nat} {M M' : List (Fin m × Fin n)} (hM : IsListMatching M)
    (h : M'.Sublist M) : IsListMatching M' :=
  ⟨hM.1.sublist (h.map _), hM.2.sublist (h.map _)⟩

/-- `C` is critically implied by `S`: every list matching placing all pigeons of `S` satisfies `C`. -/
def CritSat {m n : Nat} (S : List (Fin m)) (C : Clause (m * n)) : Prop :=
  ∀ M : List (Fin m × Fin n), IsListMatching M → (∀ i ∈ S, i ∈ M.map Prod.fst) →
    C.eval (matchAssign M) = true

/-- Critical implication is monotone in the pigeon list. -/
theorem critSat_mono_set {m n : Nat} {S S' : List (Fin m)} {C : Clause (m * n)} (h : CritSat S C)
    (hS : ∀ i ∈ S, i ∈ S') : CritSat S' C :=
  fun M hM hcov => h M hM fun i hi => hcov i (hS i hi)

/-- Critical implication is closed under weakening of the clause. -/
theorem critSat_weaken {m n : Nat} {S : List (Fin m)} {A E : Clause (m * n)} (h : CritSat S A)
    (hAE : ∀ l ∈ A, l ∈ E) : CritSat S E := by
  intro M hM hcov
  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff A _).mp (h M hM hcov)
  exact (Clause.eval_eq_true_iff E _).mpr ⟨l, hAE l hl, hev⟩

/-- Pointwise soundness of a resolution inference. -/
theorem clause_eval_resolve {N : Nat} (a : Assignment N) (v : Fin N) {A B E : Clause N}
    (hA : A.eval a = true) (hB : B.eval a = true)
    (hAE : ∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ E) (hBE : ∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ E) :
    E.eval a = true := by
  cases hav : a v with
  | false =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff A a).mp hA
      rcases hAE l hl with rfl | h
      · simp [Lit.eval, hav] at hev
      · exact (Clause.eval_eq_true_iff E a).mpr ⟨l, h, hev⟩
  | true =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff B a).mp hB
      rcases hBE l hl with rfl | h
      · simp [Lit.eval, hav] at hev
      · exact (Clause.eval_eq_true_iff E a).mpr ⟨l, h, hev⟩

/-- **Subadditivity:** critical implication is preserved by resolution with the union of pigeon lists. -/
theorem critSat_resolve {m n : Nat} {S₁ S₂ : List (Fin m)} {A B E : Clause (m * n)} (v : Fin (m * n))
    (hA : CritSat S₁ A) (hB : CritSat S₂ B)
    (hAE : ∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ E) (hBE : ∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ E) :
    CritSat (S₁ ++ S₂) E := by
  intro M hM hcov
  exact clause_eval_resolve _ v
    (hA M hM fun i hi => hcov i (List.mem_append_left _ hi))
    (hB M hM fun i hi => hcov i (List.mem_append_right _ hi)) hAE hBE

/-- The pigeon clause of `i` is critically implied by `[i]`. -/
theorem critSat_totality {m n : Nat} (i : Fin m) : CritSat [i] (wphpTotalityClause m n i) := by
  intro M _ hcov
  obtain ⟨⟨p, j⟩, hpj, hp⟩ := List.mem_map.mp (hcov i List.mem_cons_self)
  simp only at hp
  subst hp
  refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨wphpVar m n p j, true⟩, ?_, ?_⟩
  · exact List.mem_map_of_mem (List.mem_finRange j)
  · simp only [Lit.eval, beq_iff_eq]
    exact (matchAssign_var M p j).mpr hpj

/-- A two-literal negative clause on two distinct pairs that no list matching can contain together
is implied by the empty pigeon list. -/
theorem critSat_neg_pair {m n : Nat} (p₁ p₂ : Fin m) (j₁ j₂ : Fin n)
    (hbad : ∀ M : List (Fin m × Fin n), IsListMatching M → (p₁, j₁) ∈ M → (p₂, j₂) ∈ M → False) :
    CritSat (n := n) [] [⟨wphpVar m n p₁ j₁, false⟩, ⟨wphpVar m n p₂ j₂, false⟩] := by
  intro M hM _
  cases h₁ : matchAssign M (wphpVar m n p₁ j₁) with
  | false =>
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨wphpVar m n p₁ j₁, false⟩, List.mem_cons_self, ?_⟩
      simp [Lit.eval, h₁]
  | true =>
      cases h₂ : matchAssign M (wphpVar m n p₂ j₂) with
      | false =>
          refine (Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨wphpVar m n p₂ j₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [Lit.eval, h₂]
      | true =>
          exact (hbad M hM ((matchAssign_var M _ _).mp h₁) ((matchAssign_var M _ _).mp h₂)).elim

/-- Injectivity clauses are implied by the empty pigeon list. -/
theorem critSat_inj {m n : Nat} {i₁ i₂ : Fin m} (hlt : i₁.val < i₂.val) (j : Fin n) :
    CritSat [] (wphpInjectivityClause m n i₁ i₂ j) :=
  critSat_neg_pair i₁ i₂ j j fun _ hM h₁ h₂ => by
    have := hM.hole_inj h₁ h₂
    subst this
    omega

/-- Functionality clauses are implied by the empty pigeon list. -/
theorem critSat_func {m n : Nat} (i : Fin m) {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    CritSat [] (fwphpFunctionalityClause m n i j₁ j₂) :=
  critSat_neg_pair i i j₁ j₂ fun _ hM h₁ h₂ => by
    have := hM.pigeon_inj h₁ h₂
    subst this
    omega

/-- Every clause of `fwphpCNF m n` is critically implied by at most one pigeon. -/
theorem critSat_axiom {m n : Nat} {c : Clause (m * n)} (hc : c ∈ fwphpCNF m n) :
    ∃ S : List (Fin m), S.length ≤ 1 ∧ CritSat S c := by
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
  · exact ⟨[i], by simp, critSat_totality i⟩
  · exact ⟨[], by simp, critSat_inj hlt j⟩
  · exact ⟨[], by simp, critSat_func i hlt⟩

/-- The second projection of a `zip` is a sublist of the second list. -/
theorem map_snd_zip_sublist {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map Prod.snd).Sublist l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp
  | cons a l₁ ih =>
      intro l₂
      cases l₂ with
      | nil => simp
      | cons b l₂ => simpa using (ih l₂).cons_cons b

/-- A duplicate-free list of at most `n` pigeons is placed by an explicit list matching. -/
theorem exists_matching_covering {m n : Nat} (S : List (Fin m)) (hS : S.Nodup) (hlen : S.length ≤ n) :
    ∃ M : List (Fin m × Fin n), IsListMatching M ∧ M.map Prod.fst = S := by
  refine ⟨S.zip (List.finRange n), ⟨?_, ?_⟩, ?_⟩
  · rw [List.map_fst_zip (by simpa using hlen)]; exact hS
  · exact (List.nodup_finRange n).sublist (map_snd_zip_sublist _ _)
  · exact List.map_fst_zip (by simpa using hlen)

/-- **The empty clause needs more than `n` pigeons, independently of `m`.** -/
theorem not_critSat_nil {m n : Nat} (S : List (Fin m)) (hS : S.length ≤ n) :
    ¬CritSat (n := n) S [] := by
  intro h
  obtain ⟨M, hM, hfst⟩ := exists_matching_covering S.dedup (List.nodup_dedup S)
    (Nat.le_trans (List.dedup_sublist S).length_le hS)
  have := h M hM fun i hi => by rw [hfst]; exact List.mem_dedup.mpr hi
  simp [Clause.eval] at this

/-! ## Section 2: Progress Lemma -/

/-- `C` is critically implied by fewer than `t` pigeons. -/
def EasyClause {m n : Nat} (t : Nat) (C : Clause (m * n)) : Prop :=
  ∃ S : List (Fin m), S.length < t ∧ CritSat S C

/-- If no derived clause is of medium complexity, every derived clause is easy. -/
theorem steps_easy {m n : Nat} {cnf : CNF (m * n)}
    (hax : ∀ c ∈ cnf, ∃ S : List (Fin m), S.length ≤ 1 ∧ CritSat S c) (t : Nat) (ht : 2 ≤ t) :
    ∀ (steps : List (DAGResStep (m * n))),
      (∀ C ∈ steps.map DAGResStep.clause,
        (∃ S : List (Fin m), S.length < 2 * t ∧ CritSat S C) → EasyClause t C) →
      ∀ prev : List (Clause (m * n)), (∀ c ∈ prev, EasyClause t c) →
        dagStepsValid cnf prev steps = true →
        ∀ C ∈ steps.map DAGResStep.clause, EasyClause t C := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ C hC; cases hC
  | cons s ss ih =>
      intro hmed prev hprev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hs : EasyClause t s.clause := by
        cases s with
        | axiomClause c =>
            obtain ⟨S, hS, hcS⟩ := hax c (of_decide_eq_true hv.1)
            exact ⟨S, by omega, hcS⟩
        | weaken idx c =>
            have h1 := hv.1
            simp only [DAGResStep.isValid] at h1
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at h1; cases h1
            · rw [hget] at h1
              obtain ⟨S, hS, hcS⟩ := hprev c₀ (List.mem_of_getElem? hget)
              exact ⟨S, hS, critSat_weaken hcS fun l hl =>
                of_decide_eq_true (List.all_eq_true.mp h1 l hl)⟩
        | resolve v iL iR c =>
            have h1 := hv.1
            simp only [DAGResStep.isValid] at h1
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at h1; cases h1
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at h1; cases h1
              · rw [hL, hR] at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at h1
                obtain ⟨⟨_, hsubL⟩, hsubR⟩ := h1
                obtain ⟨S₁, hS₁, hc₁⟩ := hprev cL (List.mem_of_getElem? hL)
                obtain ⟨S₂, hS₂, hc₂⟩ := hprev cR (List.mem_of_getElem? hR)
                have hres := critSat_resolve v hc₁ hc₂ hsubL hsubR
                exact hmed c List.mem_cons_self ⟨S₁ ++ S₂, by simp; omega, hres⟩
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hs
      · refine ih (fun C' hC' => hmed C' (List.mem_cons_of_mem _ hC')) (prev ++ [s.clause]) ?_ hv.2 C hC'
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hprev c h
        · rw [List.mem_singleton.mp h]; exact hs

/-- **Progress lemma.** For `2 ≤ t ≤ n + 1`, every `DAGRes` refutation of a sub-formula of
`fwphpCNF m n` contains a clause implied by fewer than `2 * t` pigeons and by no list of fewer than
`t` pigeons. -/
theorem dagRes_exists_medium_clause {m n : Nat} {cnf : CNF (m * n)}
    (hcnf : ∀ c ∈ cnf, c ∈ fwphpCNF m n) (π : DAGResProof cnf) (t : Nat) (ht2 : 2 ≤ t)
    (htn : t ≤ n + 1) :
    ∃ C ∈ π.steps.map DAGResStep.clause,
      (∃ S : List (Fin m), S.length < 2 * t ∧ CritSat S C) ∧ ¬EasyClause t C := by
  by_contra hno
  have hmed : ∀ C ∈ π.steps.map DAGResStep.clause,
      (∃ S : List (Fin m), S.length < 2 * t ∧ CritSat S C) → EasyClause t C := by
    intro C hC h
    by_contra hE
    exact hno ⟨C, hC, h, hE⟩
  have hall := steps_easy (fun c hc => critSat_axiom (hcnf c hc)) t ht2 π.steps hmed [] (by simp)
    π.valid
  obtain ⟨S, hS, hcS⟩ := hall [] (by
    rw [← π.last_nil]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty))
  exact not_critSat_nil S (by omega) hcS

/-! ## Section 3: Pigeon Width of Medium Clauses -/

/-- Clause `C` mentions pigeon `p` (some literal of `C` is on a variable `x_{p, j}`). -/
def mentionsPigeon {m n : Nat} (C : Clause (m * n)) (p : Fin m) : Bool :=
  C.any fun l => (List.finRange n).any fun j => decide (l.var = wphpVar m n p j)

/-- `mentionsPigeon` unfolded. -/
theorem mentionsPigeon_iff {m n : Nat} (C : Clause (m * n)) (p : Fin m) :
    mentionsPigeon C p = true ↔ ∃ l ∈ C, ∃ j : Fin n, l.var = wphpVar m n p j := by
  simp [mentionsPigeon]

/-- Pigeon width: the number of distinct pigeons mentioned by `C`. -/
def pigeonWidth {m n : Nat} (C : Clause (m * n)) : Nat :=
  ((List.finRange m).filter fun p => mentionsPigeon C p).length

/-- A duplicate-free list of mentioned pigeons bounds the pigeon width from below. -/
theorem length_le_pigeonWidth {m n : Nat} (C : Clause (m * n)) (P : List (Fin m)) (hP : P.Nodup)
    (hm : ∀ p ∈ P, mentionsPigeon C p = true) : P.length ≤ pigeonWidth C :=
  nodup_length_le_of_subset _ _ hP fun p hp =>
    List.mem_filter.mpr ⟨List.mem_finRange p, hm p hp⟩

/-- Flipping a clause from false to true by changing one variable forces that variable into it. -/
theorem lit_var_of_flip {N : Nat} (C : Clause N) (a a' : Assignment N) (v : Fin N)
    (hagree : ∀ u, u ≠ v → a u = a' u) (h₁ : C.eval a = false) (h₂ : C.eval a' = true) :
    ∃ l ∈ C, l.var = v := by
  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff C a').mp h₂
  refine ⟨l, hl, ?_⟩
  by_contra hne
  have : l.eval a = true := by simpa [Lit.eval, hagree l.var hne] using hev
  have := (Clause.eval_eq_true_iff C a).mpr ⟨l, hl, this⟩
  rw [h₁] at this; cases this

/-- Erasing one pair changes the induced assignment only at that pair's variable. -/
theorem matchAssign_erase_agree {m n : Nat} (M : List (Fin m × Fin n)) (hM : IsListMatching M)
    (pr : Fin m × Fin n) (u : Fin (m * n)) (hu : u ≠ wphpVar m n pr.1 pr.2) :
    matchAssign M u = matchAssign (M.erase pr) u := by
  obtain ⟨q, k, rfl⟩ := exists_wphpVar_eq u
  have hnd : M.Nodup := hM.1.of_map _
  have hne : (q, k) ≠ pr := fun h => hu (by rw [← h])
  apply Bool.eq_iff_iff.mpr
  rw [matchAssign_var, matchAssign_var, hnd.mem_erase_iff]
  exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-- Adding one pair changes the induced assignment only at that pair's variable. -/
theorem matchAssign_cons_agree {m n : Nat} (M : List (Fin m × Fin n)) (pr : Fin m × Fin n)
    (u : Fin (m * n)) (hu : u ≠ wphpVar m n pr.1 pr.2) :
    matchAssign M u = matchAssign (pr :: M) u := by
  obtain ⟨q, k, rfl⟩ := exists_wphpVar_eq u
  have hne : (q, k) ≠ pr := fun h => hu (by rw [← h])
  apply Bool.eq_iff_iff.mpr
  rw [matchAssign_var, matchAssign_var, List.mem_cons]
  exact ⟨fun h => Or.inr h, fun h => h.resolve_left hne⟩

/-- A minimal implying list is duplicate-free. -/
theorem nodup_of_minimal {m n : Nat} {C : Clause (m * n)} {S : List (Fin m)} (hS : CritSat S C)
    (hmin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSat S' C) : S.Nodup := by
  by_contra hnd
  have hle : S.dedup.length ≤ S.length := (List.dedup_sublist S).length_le
  have hlt : S.dedup.length < S.length := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd ((List.dedup_sublist S).eq_of_length h ▸ List.nodup_dedup S) hnd
  exact hmin _ hlt (critSat_mono_set hS fun i hi => List.mem_dedup.mpr hi)

/-- If some pigeon `i` of a minimal implying list is not mentioned by `C`, then `C` mentions at
least `n + 1 - |S|` pigeons outside `S`. -/
theorem pigeonWidth_of_unmentioned {m n : Nat} (C : Clause (m * n)) (S : List (Fin m))
    (hS : CritSat S C) (hmin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSat S' C)
    (i : Fin m) (hi : i ∈ S) (hni : mentionsPigeon C i = false) :
    n + 1 - S.length ≤ pigeonWidth C := by
  classical
  have hSnd := nodup_of_minimal hS hmin
  have hlenE : (S.erase i).length = S.length - 1 := List.length_erase_of_mem hi
  have hnot : ¬CritSat (S.erase i) C := hmin _ (by rw [hlenE]; have := List.length_pos_of_mem hi; omega)
  let P : Nat → Prop := fun ℓ => ∃ M : List (Fin m × Fin n), M.length = ℓ ∧ IsListMatching M ∧
    (∀ x ∈ S.erase i, x ∈ M.map Prod.fst) ∧ C.eval (matchAssign M) = false
  have hex : ∃ ℓ, P ℓ := by
    simp only [CritSat, not_forall] at hnot
    obtain ⟨M, hM, hcov, hev⟩ := hnot
    exact ⟨M.length, M, rfl, hM, hcov, by simpa using hev⟩
  obtain ⟨M, hMlen, hM, hcov, hev⟩ := Nat.find_spec hex
  have hfind := fun ℓ (hℓ : ℓ < Nat.find hex) => Nat.find_min hex hℓ
  have hcovS : ∀ x ∈ S, x ≠ i → x ∈ M.map Prod.fst := fun x hx hxi =>
    hcov x ((List.mem_erase_of_ne hxi).mpr hx)
  -- (i) `i` is not placed by `M`.
  have hiM : i ∉ M.map Prod.fst := by
    intro hiM
    have := hS M hM fun x hx => if hxi : x = i then hxi ▸ hiM else hcovS x hx hxi
    rw [hev] at this; cases this
  -- (iii) `M` uses every hole, otherwise `C` would mention `i`.
  have hfull : n ≤ M.length := by
    by_contra hlt
    have hfree : ∃ j₀ : Fin n, j₀ ∉ M.map Prod.snd := by
      by_contra hall
      have hall' : ∀ j : Fin n, j ∈ M.map Prod.snd := fun j => by
        by_contra h
        exact hall ⟨j, h⟩
      have := nodup_length_le_of_subset _ _ (List.nodup_finRange n) fun j _ => hall' j
      simp at this
      omega
    obtain ⟨j₀, hj₀⟩ := hfree
    have hM'' : IsListMatching ((i, j₀) :: M) := by
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hiM, hM.1⟩
      · simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hj₀, hM.2⟩
    have htrue := hS _ hM'' fun x hx => by
      by_cases hxi : x = i
      · subst hxi; simp
      · exact List.mem_cons_of_mem _ (hcovS x hx hxi)
    obtain ⟨l, hl, hlv⟩ := lit_var_of_flip C _ _ _ (matchAssign_cons_agree M (i, j₀)) hev htrue
    have : mentionsPigeon C i = true := (mentionsPigeon_iff C i).mpr ⟨l, hl, j₀, hlv⟩
    rw [hni] at this; cases this
  -- (ii) every placed pigeon outside `S` is mentioned.
  let E := (M.map Prod.fst).filter fun p => decide (p ∉ S)
  have hEm : ∀ p ∈ E, mentionsPigeon C p = true := by
    intro p hp
    obtain ⟨hpM, hpS⟩ := List.mem_filter.mp hp
    have hpS' : p ∉ S := of_decide_eq_true hpS
    obtain ⟨⟨p', j⟩, hpj, rfl⟩ := List.mem_map.mp hpM
    let M' := M.erase (p', j)
    have hM' : IsListMatching M' := hM.sublist (List.erase_sublist)
    have hcov' : ∀ x ∈ S.erase i, x ∈ M'.map Prod.fst := by
      intro x hx
      obtain ⟨⟨x', k⟩, hxk, hx'⟩ := List.mem_map.mp (hcov x hx)
      simp only at hx'
      subst hx'
      have hne : (x', k) ≠ (p', j) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hpS' (h.1 ▸ (List.mem_of_mem_erase hx))
      exact List.mem_map.mpr ⟨(x', k), (hM.1.of_map _).mem_erase_iff.mpr ⟨hne, hxk⟩, rfl⟩
    have hlen' : M'.length < Nat.find hex := by
      rw [← hMlen, List.length_erase_of_mem hpj]
      have := List.length_pos_of_mem hpj
      omega
    have htrue : C.eval (matchAssign M') = true := by
      by_contra hf
      exact hfind _ hlen' ⟨M', rfl, hM', hcov', by simpa using hf⟩
    obtain ⟨l, hl, hlv⟩ := lit_var_of_flip C _ _ _ (matchAssign_erase_agree M hM (p', j)) hev htrue
    exact (mentionsPigeon_iff C p').mpr ⟨l, hl, j, hlv⟩
  -- Counting.
  have hEnd : E.Nodup := hM.1.filter _
  have hsplit := List.length_eq_length_filter_add (l := M.map Prod.fst) (fun p => decide (p ∉ S))
  have hin : ((M.map Prod.fst).filter fun p => !decide (p ∉ S)).length ≤ S.length - 1 := by
    rw [← hlenE]
    refine nodup_length_le_of_subset _ _ (hM.1.filter _) fun x hx => ?_
    obtain ⟨hxM, hxS⟩ := List.mem_filter.mp hx
    have hxS' : x ∈ S := by simpa using hxS
    have hxi : x ≠ i := fun h => hiM (h ▸ hxM)
    exact (List.mem_erase_of_ne hxi).mpr hxS'
  have hE := length_le_pigeonWidth C E hEnd hEm
  have hEdef : E.length = ((M.map Prod.fst).filter fun p => decide (p ∉ S)).length := rfl
  simp only [List.length_map] at hsplit
  have := List.length_pos_of_mem hi
  rw [Nat.sub_le_iff_le_add]
  omega

/-- **Pigeon-width lemma.** If `S` is an implying pigeon list of minimal length for `C`, then `C`
mentions at least `min |S| (n + 1 - |S|)` distinct pigeons. -/
theorem pigeonWidth_of_minimal {m n : Nat} (C : Clause (m * n)) (S : List (Fin m))
    (hS : CritSat S C) (hmin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSat S' C) :
    min S.length (n + 1 - S.length) ≤ pigeonWidth C := by
  by_cases hall : ∀ i ∈ S, mentionsPigeon C i = true
  · exact Nat.le_trans (Nat.min_le_left _ _)
      (length_le_pigeonWidth C S (nodup_of_minimal hS hmin) hall)
  · obtain ⟨i, hi, hni⟩ : ∃ i ∈ S, mentionsPigeon C i ≠ true := by
      by_contra h
      exact hall fun i hi => by
        by_contra h'
        exact h ⟨i, hi, h'⟩
    exact Nat.le_trans (Nat.min_le_right _ _)
      (pigeonWidth_of_unmentioned C S hS hmin i hi (by simpa using hni))

/-- A medium clause (implied by fewer than `2 * t` pigeons, by no list of fewer than `t`) has pigeon
width at least `min t (n + 2 - 2 * t)`. -/
theorem pigeonWidth_of_medium {m n : Nat} (C : Clause (m * n)) (t : Nat)
    (hupper : ∃ S : List (Fin m), S.length < 2 * t ∧ CritSat S C) (hlower : ¬EasyClause t C) :
    min t (n + 2 - 2 * t) ≤ pigeonWidth C := by
  classical
  have hex : ∃ s, ∃ S : List (Fin m), S.length = s ∧ CritSat S C := by
    obtain ⟨S, _, hS⟩ := hupper
    exact ⟨S.length, S, rfl, hS⟩
  obtain ⟨S, hSlen, hS⟩ := Nat.find_spec hex
  have hmin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSat S' C := by
    intro S' hS' hc
    rw [hSlen] at hS'
    exact Nat.find_min hex hS' ⟨S', rfl, hc⟩
  have hge : t ≤ S.length := by
    by_contra hlt
    exact hlower ⟨S, by omega, hS⟩
  have hlt : S.length < 2 * t := by
    obtain ⟨S₀, hS₀, hc₀⟩ := hupper
    have : Nat.find hex ≤ S₀.length := Nat.find_min' hex ⟨S₀, rfl, hc₀⟩
    omega
  have h := pigeonWidth_of_minimal C S hS hmin
  have h1 : min t (n + 2 - 2 * t) ≤ min S.length (n + 1 - S.length) := by
    apply Nat.le_min.mpr
    constructor
    · exact Nat.le_trans (Nat.min_le_left _ _) hge
    · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  exact Nat.le_trans h1 h

/-! ## Section 4: `m`-Independent Pigeon-Width Lower Bound -/

/-- **Pigeon-width lower bound for every pigeon count (`fwphp`).** For `n ≥ 4` and every `m`, every
`DAGRes` refutation of `fwphpCNF m n` contains a clause mentioning at least `(n + 2) / 3` distinct
pigeons. -/
theorem fwphp_dagRes_pigeonWidth_lb (m n : Nat) (hn : 4 ≤ n) (π : DAGResProof (fwphpCNF m n)) :
    ∃ C ∈ π.steps.map DAGResStep.clause, (n + 2) / 3 ≤ pigeonWidth C := by
  obtain ⟨C, hC, hup, hlow⟩ :=
    dagRes_exists_medium_clause (fun _ h => h) π ((n + 2) / 3) (by omega) (by omega)
  refine ⟨C, hC, Nat.le_trans ?_ (pigeonWidth_of_medium C _ hup hlow)⟩
  apply Nat.le_min.mpr
  constructor
  · exact Nat.le_refl _
  · omega

/-- **Pigeon-width lower bound for every pigeon count (`wphp`).** -/
theorem wphp_dagRes_pigeonWidth_lb (m n : Nat) (hn : 4 ≤ n) (π : DAGResProof (wphpCNF m n)) :
    ∃ C ∈ π.steps.map DAGResStep.clause, (n + 2) / 3 ≤ pigeonWidth C :=
  fwphp_dagRes_pigeonWidth_lb m n hn (dagResOfSubCNF (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π)

/-- Every axiom of `fwphpCNF m n` mentions at most two pigeons. -/
theorem pigeonWidth_axiom_le_two {m n : Nat} {c : Clause (m * n)} (hc : c ∈ fwphpCNF m n) :
    pigeonWidth c ≤ 2 := by
  have key : ∀ (P : List (Fin m)), (∀ p, mentionsPigeon c p = true → p ∈ P) →
      pigeonWidth c ≤ P.length := by
    intro P hP
    have := nodup_length_le_of_subset ((List.finRange m).filter fun p => mentionsPigeon c p)
      P.dedup ((List.nodup_finRange m).filter _) fun p hp =>
        List.mem_dedup.mpr (hP p (List.mem_filter.mp hp).2)
    exact Nat.le_trans this (List.dedup_sublist P).length_le
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, _, rfl⟩ | ⟨i, j₁, j₂, _, rfl⟩
  · refine Nat.le_trans (key [i] fun p hp => ?_) (by simp)
    obtain ⟨l, hl, j, hlj⟩ := (mentionsPigeon_iff _ p).mp hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    simp [(wphpVar_inj hlj).1]
  · refine key [i₁, i₂] fun p hp => ?_
    obtain ⟨l, hl, k, hlk⟩ := (mentionsPigeon_iff _ p).mp hp
    simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with rfl | rfl
    · simp [(wphpVar_inj hlk).1]
    · simp [(wphpVar_inj hlk).1]
  · refine Nat.le_trans (key [i] fun p hp => ?_) (by simp)
    obtain ⟨l, hl, k, hlk⟩ := (mentionsPigeon_iff _ p).mp hp
    simp only [fwphpFunctionalityClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [(wphpVar_inj hlk).1]
    · simp [(wphpVar_inj hlk).1]

/-! ## Section 5: Pigeon Pruning -/

/-- All injectivity clauses of `wphpCNF m n`. -/
def wphpInjClauses (m n : Nat) : CNF (m * n) :=
  (List.finRange m).flatMap fun i₁ =>
    ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
      (List.finRange n).map fun j => wphpInjectivityClause m n i₁ i₂ j

/-- `wphpCNF m n` splits into pigeon clauses followed by injectivity clauses. -/
theorem wphpCNF_eq_split (m n : Nat) :
    wphpCNF m n = (List.finRange m).map (wphpTotalityClause m n) ++ wphpInjClauses m n :=
  rfl

/-- The functional weak pigeonhole formula relativized to the pigeon clauses of a list `U`. -/
def fwphpOn {m : Nat} (U : List (Fin m)) (n : Nat) : CNF (m * n) :=
  U.map (wphpTotalityClause m n) ++ (wphpInjClauses m n ++ fwphpFunctionalityClauses m n)

/-- Relativizing to all pigeons gives back `fwphpCNF m n` (as a set of clauses). -/
theorem mem_fwphpOn_finRange {m n : Nat} (c : Clause (m * n)) :
    c ∈ fwphpOn (List.finRange m) n ↔ c ∈ fwphpCNF m n := by
  simp only [fwphpOn, fwphpCNF, wphpCNF_eq_split, List.mem_append, or_assoc]

/-- Every clause of `fwphpOn U n` is a clause of `fwphpCNF m n`. -/
theorem mem_fwphpCNF_of_mem_fwphpOn {m n : Nat} {U : List (Fin m)} {c : Clause (m * n)}
    (hc : c ∈ fwphpOn U n) : c ∈ fwphpCNF m n := by
  simp only [fwphpOn, List.mem_append] at hc
  rcases hc with h | h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact mem_fwphpCNF_of_mem_wphpCNF (wphpTotalityClause_mem i)
  · exact mem_fwphpCNF_of_mem_wphpCNF (List.mem_append_right _ h)
  · exact List.mem_append_right _ h

/-- Every clause of `fwphpOn U n` is implied by the pigeon list `U`. -/
theorem critSat_fwphpOn {m n : Nat} (U : List (Fin m)) {c : Clause (m * n)} (hc : c ∈ fwphpOn U n) :
    CritSat U c := by
  simp only [fwphpOn, List.mem_append] at hc
  rcases hc with h | h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact critSat_mono_set (critSat_totality i) fun x hx => (List.mem_singleton.mp hx) ▸ hi
  · obtain ⟨i₁, _, h₁⟩ := List.mem_flatMap.mp h
    obtain ⟨i₂, hi₂, h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
    exact critSat_mono_set (critSat_inj (of_decide_eq_true (List.mem_filter.mp hi₂).2) j)
      fun _ hx => by cases hx
  · obtain ⟨i, _, h₁⟩ := List.mem_flatMap.mp h
    obtain ⟨j₁, _, h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp h₂
    exact critSat_mono_set (critSat_func i (of_decide_eq_true (List.mem_filter.mp hj₂).2))
      fun _ hx => by cases hx

/-- `fwphpOn U n` is satisfiable when `U` is duplicate-free with at most `n` pigeons. -/
theorem fwphpOn_satisfiable {m n : Nat} (U : List (Fin m)) (hU : U.Nodup) (hlen : U.length ≤ n) :
    ∃ a : Assignment (m * n), CNF.eval (fwphpOn U n) a = true := by
  obtain ⟨M, hM, hfst⟩ := exists_matching_covering (n := n) U hU hlen
  refine ⟨matchAssign M, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
  exact critSat_fwphpOn U hc M hM fun i hi => by rw [hfst]; exact hi

/-- `dagStepsValid` transfers to any axiom set containing the axioms actually used. -/
theorem dagStepsValid_transfer {N : Nat} {F G : CNF N} :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      (∀ c, DAGResStep.axiomClause c ∈ steps → c ∈ F → c ∈ G) →
      dagStepsValid F prev steps = true → dagStepsValid G prev steps = true := by
  intro steps
  induction steps with
  | nil => intro _ _ _; rfl
  | cons s ss ih =>
      intro prev hax h
      simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ (fun c hc hcF => hax c (List.mem_cons_of_mem _ hc) hcF) h.2⟩
      cases s with
      | axiomClause c => exact decide_eq_true (hax c List.mem_cons_self (of_decide_eq_true h.1))
      | weaken idx c => exact h.1
      | resolve v iL iR c => exact h.1

/-- Pigeons whose pigeon clause is used as an axiom step. -/
def axiomPigeons {m n : Nat} (steps : List (DAGResStep (m * n))) : List (Fin m) :=
  steps.filterMap fun s => match s with
    | .axiomClause c => (List.finRange m).find? fun i => decide (c = wphpTotalityClause m n i)
    | _ => none

/-- **Pigeon pruning (`fwphp_dagRes_prune`).** Every `DAGRes` refutation of `fwphpCNF m n` is, with
the same steps, a refutation of `fwphpOn U n` for a duplicate-free pigeon list `U` with
`n + 1 ≤ |U| ≤ size`. In particular the number of pigeons that matter is bounded by the proof size,
whatever `m` is. -/
theorem fwphp_dagRes_prune {m n : Nat} (π : DAGResProof (fwphpCNF m n)) :
    ∃ U : List (Fin m), U.Nodup ∧ U.length ≤ π.size ∧ n + 1 ≤ U.length ∧
      ∃ π' : DAGResProof (fwphpOn U n), π'.size = π.size := by
  let U := (axiomPigeons (n := n) π.steps).dedup
  have hax : ∀ c, DAGResStep.axiomClause c ∈ π.steps → c ∈ fwphpCNF m n → c ∈ fwphpOn U n := by
    intro c hcs hc
    rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
    · have hsome : ((List.finRange m).find? fun i' =>
          decide (wphpTotalityClause m n i = wphpTotalityClause m n i')).isSome := by
        rw [List.find?_isSome]
        exact ⟨i, List.mem_finRange i, by simp⟩
      obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
      have hpred := List.find?_some hi'
      have heq : wphpTotalityClause m n i = wphpTotalityClause m n i' := of_decide_eq_true hpred
      have hmem : i' ∈ U := by
        refine List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hcs, ?_⟩)
        exact hi'
      rw [heq]
      exact List.mem_append_left _ (List.mem_map_of_mem hmem)
    · refine List.mem_append_right _ (List.mem_append_left _ ?_)
      refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _, List.mem_flatMap.mpr ⟨i₂, ?_, ?_⟩⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩
      · exact List.mem_map_of_mem (List.mem_finRange j)
    · refine List.mem_append_right _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _, ?_⟩⟩
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩)
  let π' : DAGResProof (fwphpOn U n) :=
    ⟨π.steps, dagStepsValid_transfer π.steps [] hax π.valid, π.nonempty, π.last_nil⟩
  have hUnd : U.Nodup := List.nodup_dedup _
  refine ⟨U, hUnd, ?_, ?_, π', rfl⟩
  · exact Nat.le_trans (List.dedup_sublist _).length_le (List.length_filterMap_le _ _)
  · by_contra hlt
    obtain ⟨a, ha⟩ := fwphpOn_satisfiable (n := n) U hUnd (by omega)
    have := dagRes_sound π' a
    rw [ha] at this
    cases this

/-- The `wphp` version of `fwphp_dagRes_prune`. -/
theorem wphp_dagRes_prune {m n : Nat} (π : DAGResProof (wphpCNF m n)) :
    ∃ U : List (Fin m), U.Nodup ∧ U.length ≤ π.size ∧ n + 1 ≤ U.length ∧
      ∃ π' : DAGResProof (fwphpOn U n), π'.size = π.size :=
  fwphp_dagRes_prune (dagResOfSubCNF (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π)

/-! ## Section 6: Summary of the `m`-Independent Engine -/

/-- **`m`-independent pigeon-width engine.** For `n ≥ 4` and every number of pigeons `m`, every
`DAGRes` refutation `π` of `fwphpCNF m n`:
- uses the pigeon clauses of between `n + 1` and `π.size` distinct pigeons, and is a refutation of
  the corresponding relativized formula `fwphpOn U n`;
- contains a clause mentioning at least `(n + 2) / 3` distinct pigeons, while every axiom mentions at
  most two. -/
theorem razborov_pigeon_width_engine (m n : Nat) (hn : 4 ≤ n) (π : DAGResProof (fwphpCNF m n)) :
    (∃ U : List (Fin m), U.Nodup ∧ U.length ≤ π.size ∧ n + 1 ≤ U.length ∧
      ∃ π' : DAGResProof (fwphpOn U n), π'.size = π.size) ∧
    (∃ C ∈ π.steps.map DAGResStep.clause, (n + 2) / 3 ≤ pigeonWidth C) ∧
    (∀ c ∈ fwphpCNF m n, pigeonWidth c ≤ 2) :=
  ⟨fwphp_dagRes_prune π, fwphp_dagRes_pigeonWidth_lb m n hn π, fun _ hc => pigeonWidth_axiom_le_two hc⟩

/-! ## Section 7: Hole Assignments Kill Clauses of Large Hole Width, Independently of `m` -/

/-- Holes `j` such that the positive literal `x_{p, j}` occurs in `C` (the hole width of `C` at `p`). -/
def posHoles {m n : Nat} (C : Clause (m * n)) (p : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (⟨wphpVar m n p j, true⟩ ∈ C)

/-- All hole assignments for a list of pigeons, as hole lists aligned with the pigeon list. -/
def holeMaps {m : Nat} (n : Nat) : List (Fin m) → List (List (Fin n))
  | [] => [[]]
  | _ :: P => (List.finRange n).flatMap fun j => (holeMaps n P).map fun σ => j :: σ

/-- `C` survives the hole assignment `σ` of the pigeons `P`: no pigeon lands on a hole whose positive
literal occurs in `C`. -/
def survives {m n : Nat} (C : Clause (m * n)) : List (Fin m) → List (Fin n) → Bool
  | p :: P, j :: σ => !decide (⟨wphpVar m n p j, true⟩ ∈ C) && survives C P σ
  | _, _ => true

/-- There are `n ^ |P|` hole assignments. -/
theorem holeMaps_length {m : Nat} (n : Nat) : ∀ P : List (Fin m), (holeMaps n P).length = n ^ P.length
  | [] => rfl
  | _ :: P => by
      simp only [holeMaps, List.length_flatMap, List.length_map, holeMaps_length n P,
        List.length_cons, Nat.pow_succ]
      rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, Nat.mul_comm]

/-- Counting the holes of `Fin n` avoided by `C` at pigeon `p`. -/
theorem countP_not_posHoles {m n : Nat} (C : Clause (m * n)) (p : Fin m) :
    (List.finRange n).countP (fun j => !decide (⟨wphpVar m n p j, true⟩ ∈ C)) =
      n - (posHoles C p).length := by
  have h := List.length_eq_countP_add_countP (fun j : Fin n => decide (⟨wphpVar m n p j, true⟩ ∈ C))
    (l := List.finRange n)
  rw [List.length_finRange] at h
  unfold posHoles
  rw [← List.countP_eq_length_filter]
  have : (List.finRange n).countP (fun j => !decide (⟨wphpVar m n p j, true⟩ ∈ C)) =
      (List.finRange n).countP (fun j => ¬decide (⟨wphpVar m n p j, true⟩ ∈ C) = true) := by
    congr 1; funext j; simp
  omega

/-- A weighted sum over a list where each term is `K` or `0`. -/
theorem sum_map_ite_const {α : Type} (f : α → Bool) (K : Nat) :
    ∀ l : List α, (l.map fun x => if f x then K else 0).sum = l.countP f * K := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
      split <;> simp [Nat.add_mul, Nat.add_comm]

/-- **Exact survivor count.** The number of hole assignments of `P` under which `C` survives is
`∏_{p ∈ P} (n - |posHoles C p|)`; no pigeon outside `P` (and so no dependence on `m`) is involved. -/
theorem survivors_length {m n : Nat} (C : Clause (m * n)) :
    ∀ P : List (Fin m), ((holeMaps n P).filter (survives C P)).length =
      (P.map fun p => n - (posHoles C p).length).prod
  | [] => rfl
  | p :: P => by
      have ih := survivors_length C P
      simp only [holeMaps, List.filter_flatMap, List.length_flatMap, List.map_cons, List.prod_cons]
      have hterm : ∀ j : Fin n,
          (((holeMaps n P).map fun σ => j :: σ).filter (survives C (p :: P))).length =
            if !decide (⟨wphpVar m n p j, true⟩ ∈ C) then
              ((holeMaps n P).filter (survives C P)).length else 0 := by
        intro j
        rw [List.filter_map]
        have hcomp : (survives C (p :: P) ∘ fun σ => j :: σ) =
            fun σ => !decide (⟨wphpVar m n p j, true⟩ ∈ C) && survives C P σ := rfl
        rw [hcomp, List.length_map]
        cases hb : (!decide (⟨wphpVar m n p j, true⟩ ∈ C)) <;> simp
      simp only [hterm]
      rw [sum_map_ite_const, countP_not_posHoles, ih]

/-- **Hole-width restriction bound.** If `C` has hole width at least `w` at every pigeon of `P`, then
at most `(n - w) ^ |P|` of the `n ^ |P|` hole assignments of `P` leave `C` unsatisfied, uniformly in
the total number of pigeons `m`. -/
theorem survivors_le_of_hole_width {m n : Nat} (C : Clause (m * n)) (P : List (Fin m)) (w : Nat)
    (hw : ∀ p ∈ P, w ≤ (posHoles C p).length) :
    ((holeMaps n P).filter (survives C P)).length ≤ (n - w) ^ P.length ∧
      (holeMaps n P).length = n ^ P.length := by
  refine ⟨?_, holeMaps_length n P⟩
  rw [survivors_length]
  induction P with
  | nil => simp
  | cons p P ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
      have h1 : n - (posHoles C p).length ≤ n - w := by
        have := hw p List.mem_cons_self; omega
      have h2 := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
      rw [Nat.mul_comm (_ ^ _)]
      exact Nat.mul_le_mul h1 h2

/-- A non-surviving hole assignment places some pigeon of `P` on a hole whose positive literal occurs
in `C`, so every assignment making those placements true satisfies `C`. -/
theorem exists_hit_of_not_survives {m n : Nat} (C : Clause (m * n)) :
    ∀ (P : List (Fin m)) (σ : List (Fin n)), survives C P σ = false →
      ∃ pj ∈ P.zip σ, (⟨wphpVar m n pj.1 pj.2, true⟩ : Lit (m * n)) ∈ C
  | [], _, h => by simp [survives] at h
  | _ :: _, [], h => by simp [survives] at h
  | p :: P, j :: σ, h => by
      simp only [survives, Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
        decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨(p, j), List.mem_cons_self, h⟩
      · obtain ⟨pj, hpj, hC⟩ := exists_hit_of_not_survives C P σ h
        exact ⟨pj, List.mem_cons_of_mem _ hpj, hC⟩

end PNP.RazborovPseudoWidthWPHP
