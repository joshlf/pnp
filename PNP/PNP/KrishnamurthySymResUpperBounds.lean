/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SymmetryRuleResolutionCore
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BussFregePHPPolyProof
import PNP.OntoAndBijectivePHPCore
import PNP.TreeCPCommunicationCore
import PNP.AC0FregeTseitinCore

/-!
# Krishnamurthy's (1985) Polynomial-Size `Sym-Res` Refutations and `DAGRes ⊊_p Sym-Res`

This module formalizes Krishnamurthy's (1985) polynomial-size Symmetry-Resolution (`Sym-Res`)
refutations of symmetric combinatorial contradictions and deduces the unconditional exponential
separation `DAGRes ⊊_p Sym-Res`:

1. **Canonical `S_{n+1} × S_n` Embedding into `Aut(phpCNF n)` (`Section 1`):**
   - Defines finite permutations `FinPerm m` and constructs the canonical group action
     `phpPerm n σ τ : SignedPerm ((n + 1) * n)` permuting pigeons by `σ` and holes by `τ`.
   - Proves group homomorphism laws (`phpPerm_id`, `phpPerm_comp`, `phpPerm_invPerm`), faithfulness
     (`phpPerm_injective` for `1 ≤ n`), and invariance of `phpCNF n`, `fphpCNF n`, `ontoPHPCNF n`,
     and `bijectivePHPCNF n`.
2. **Krishnamurthy's `O(n^2)` `Sym-Res` Refutation of `phpCNF n` (`Section 2`):**
   - Constructs `krishnamurthy_symRes_php_poly_ub`: an explicit `SymResProof (phpCNF n)` of size
     at most `4 * (n + 1) ^ 2` using diagonal elimination and single-step hole swaps via the
     Symmetry Rule.
   - Lifts the proof verbatim to `bijectivePHPCNF n`, `fphpCNF n`, and `ontoPHPCNF n`.
3. **Unconditional Exponential Separation `DAGRes ⊊_p Sym-Res` (`Section 3`):**
   - Combines `krishnamurthy_symRes_php_poly_ub` with the `DAGRes` superpolynomial and exponential
     lower bounds on `phpCNF n` (`TreeCPCommunicationCore`) to prove
     `dagRes_cannot_p_simulate_symRes` and `dagRes_strictly_below_symRes_via_php`.
4. **Symmetric `Count_2(K_{2m+1})` Odd-Matching `O(m^2)` `Sym-Res` Refutation (`Section 4`):**
   - Formalizes the complete-graph odd-matching principle `count2CNF m` on `K_{2m+1}`, embeds
     `S_{2m+1}` into `Aut(count2CNF m)`, constructs an `O(m^2)` `SymResProof (count2CNF m)`,
     and unites all symmetric upper bounds in `krishnamurthy_symRes_symmetric_ub`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrishnamurthySymRes

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.OntoAndBijectivePHPCore
open PNP.TreeCPCommunicationCore
open PNP.AC0FregeTseitinCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.SymmetryRule

/-! ## Section 1: Finite Permutations and the `S_{n+1} × S_n ↪ Aut(phpCNF n)` Embedding -/

/-- A choice-free bijection on `Fin m` representing an element of the symmetric group `S_m`. -/
structure FinPerm (m : Nat) where
  fwd : Fin m → Fin m
  inv : Fin m → Fin m
  left_inv : ∀ i : Fin m, inv (fwd i) = i
  right_inv : ∀ i : Fin m, fwd (inv i) = i

/-- Extensionality for `FinPerm m`: equality of forward maps determines the permutation. -/
theorem FinPerm.ext {m : Nat} {a b : FinPerm m} (h : ∀ i : Fin m, a.fwd i = b.fwd i) : a = b := by
  have h1 : a.fwd = b.fwd := funext h
  have h2 : a.inv = b.inv := funext fun i => by
    have hr := b.right_inv i
    rw [← h1] at hr
    have hl := a.left_inv (b.inv i)
    rw [hr] at hl
    exact hl
  cases a; cases b; cases h1; cases h2; rfl

/-- Identity element of `FinPerm m`. -/
def FinPerm.id (m : Nat) : FinPerm m where
  fwd := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition in `FinPerm m` (`a.comp b` applies `b` then `a`). -/
def FinPerm.comp {m : Nat} (a b : FinPerm m) : FinPerm m where
  fwd := fun i => a.fwd (b.fwd i)
  inv := fun i => b.inv (a.inv i)
  left_inv := fun i => by rw [a.left_inv, b.left_inv]
  right_inv := fun i => by rw [b.right_inv, a.right_inv]

/-- Inverse in `FinPerm m`. -/
def FinPerm.invPerm {m : Nat} (a : FinPerm m) : FinPerm m where
  fwd := a.inv
  inv := a.fwd
  left_inv := a.right_inv
  right_inv := a.left_inv

/-- Transposition swapping `u` and `v` in `FinPerm m`. -/
def FinPerm.swap {m : Nat} (u v : Fin m) : FinPerm m where
  fwd := swapFin u v
  inv := swapFin u v
  left_inv := swapFin_invol u v
  right_inv := swapFin_invol u v

/-- Forward map of `FinPerm` is injective. -/
theorem FinPerm.fwd_injective {m : Nat} (a : FinPerm m) {i₁ i₂ : Fin m}
    (h : a.fwd i₁ = a.fwd i₂) : i₁ = i₂ := by
  have := congrArg a.inv h
  simpa only [a.left_inv] using this

/-- `decodePhpVar n` is left-inverse to `phpVar n`. -/
@[simp] theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_decodePhpVar n (phpVar n i j)
  obtain ⟨h1, h2⟩ := phpVar_inj h
  exact Prod.ext h1 h2

/-- Canonical `S_{n+1} × S_n` action on `phpCNF n` variables `x_{i, j} ↦ x_{σ(i), τ(j)}`. -/
def phpPerm (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) : SignedPerm ((n + 1) * n) :=
  SignedPerm.ofVarPerm
    (fun v => let p := decodePhpVar n v; phpVar n (σ.fwd p.1) (τ.fwd p.2))
    (fun v => let p := decodePhpVar n v; phpVar n (σ.inv p.1) (τ.inv p.2))
    (fun v => by
      dsimp only
      rw [decodePhpVar_phpVar, σ.left_inv, τ.left_inv, phpVar_decodePhpVar])
    (fun v => by
      dsimp only
      rw [decodePhpVar_phpVar, σ.right_inv, τ.right_inv, phpVar_decodePhpVar])

/-- Action of `phpPerm n σ τ` on a literal `⟨phpVar n i j, s⟩`. -/
@[simp] theorem phpPerm_actLit (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n)
    (i : Fin (n + 1)) (j : Fin n) (s : Bool) :
    (phpPerm n σ τ).actLit ⟨phpVar n i j, s⟩ = ⟨phpVar n (σ.fwd i) (τ.fwd j), s⟩ := by
  dsimp only [phpPerm, SignedPerm.ofVarPerm, SignedPerm.actLit]
  rw [decodePhpVar_phpVar]
  cases s <;> rfl

/-- `phpPerm` maps `(id, id)` to `SignedPerm.id`. -/
theorem phpPerm_id (n : Nat) :
    phpPerm n (FinPerm.id (n + 1)) (FinPerm.id n) = SignedPerm.id ((n + 1) * n) :=
  SignedPerm.ext (fun v => by
    dsimp only [phpPerm, SignedPerm.ofVarPerm, FinPerm.id, SignedPerm.id]
    exact phpVar_decodePhpVar n v) (fun _ => rfl)

/-- `phpPerm` is a group homomorphism in `(σ, τ)`. -/
theorem phpPerm_comp (n : Nat) (σ₁ σ₂ : FinPerm (n + 1)) (τ₁ τ₂ : FinPerm n) :
    (phpPerm n σ₁ τ₁).comp (phpPerm n σ₂ τ₂) = phpPerm n (σ₁.comp σ₂) (τ₁.comp τ₂) :=
  SignedPerm.ext (fun v => by
    dsimp only [phpPerm, SignedPerm.ofVarPerm, SignedPerm.comp, FinPerm.comp]
    rw [decodePhpVar_phpVar]) (fun _ => rfl)

/-- `phpPerm` preserves group inverses. -/
theorem phpPerm_invPerm (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    (phpPerm n σ τ).invPerm = phpPerm n σ.invPerm τ.invPerm :=
  SignedPerm.ext (fun _ => rfl) (fun _ => rfl)

/-- Faithfulness of the `S_{n+1} × S_n ↪ SignedPerm ((n + 1) * n)` embedding for every `1 ≤ n`. -/
theorem phpPerm_injective {n : Nat} (hn : 1 ≤ n)
    {σ₁ σ₂ : FinPerm (n + 1)} {τ₁ τ₂ : FinPerm n}
    (h : phpPerm n σ₁ τ₁ = phpPerm n σ₂ τ₂) : σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  let j₀ : Fin n := ⟨0, hn⟩
  let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  refine ⟨FinPerm.ext fun i => ?_, FinPerm.ext fun j => ?_⟩
  · have hv := congrArg (fun p => p.fwd (phpVar n i j₀)) h
    dsimp only [phpPerm, SignedPerm.ofVarPerm] at hv
    rw [decodePhpVar_phpVar] at hv
    exact (phpVar_inj hv).1
  · have hv := congrArg (fun p => p.fwd (phpVar n i₀ j)) h
    dsimp only [phpPerm, SignedPerm.ofVarPerm] at hv
    rw [decodePhpVar_phpVar] at hv
    exact (phpVar_inj hv).2

private theorem phpPerm_preserves_phpCNF_fwd (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    ∀ c ∈ phpCNF n, ∃ c' ∈ phpCNF n, ClauseEquiv ((phpPerm n σ τ).actClause c) c' := by
  intro c hc
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
    refine ⟨phpTotalityClause n (σ.fwd i), phpTotalityClause_mem_phpCNF n (σ.fwd i), fun l => ?_⟩
    constructor
    · intro hl
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl₀
      rw [phpPerm_actLit]
      exact List.mem_map.mpr ⟨τ.fwd j, List.mem_finRange _, rfl⟩
    · intro hl
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hl
      refine List.mem_map.mpr ⟨⟨phpVar n i (τ.inv j'), true⟩,
        List.mem_map.mpr ⟨τ.inv j', List.mem_finRange _, rfl⟩, ?_⟩
      rw [phpPerm_actLit, τ.right_inv]
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, h2, h3⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h3
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp h2).2
    have hne : σ.fwd i₁ ≠ σ.fwd i₂ := fun heq => by
      have := σ.fwd_injective heq
      rw [this] at hlt
      exact Nat.lt_irrefl _ hlt
    cases hcmp : decide ((σ.fwd i₁).val < (σ.fwd i₂).val) with
    | true =>
        have hlt' : (σ.fwd i₁).val < (σ.fwd i₂).val := of_decide_eq_true hcmp
        refine ⟨phpInjectivityClause n (σ.fwd i₁) (σ.fwd i₂) (τ.fwd j),
          phpInjectivityClause_mem_phpCNF hlt' (τ.fwd j), fun l => ?_⟩
        simp [phpInjectivityClause, SignedPerm.actClause]
    | false =>
        have hge : ¬ (σ.fwd i₁).val < (σ.fwd i₂).val := of_decide_eq_false hcmp
        have hlt' : (σ.fwd i₂).val < (σ.fwd i₁).val := by
          have hval_ne : (σ.fwd i₁).val ≠ (σ.fwd i₂).val := fun hv => hne (Fin.ext hv)
          omega
        refine ⟨phpInjectivityClause n (σ.fwd i₂) (σ.fwd i₁) (τ.fwd j),
          phpInjectivityClause_mem_phpCNF hlt' (τ.fwd j), fun l => ?_⟩
        simp only [phpInjectivityClause, SignedPerm.actClause, List.map_cons, List.map_nil,
          phpPerm_actLit, List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm

/-- Every `(σ, τ) ∈ S_{n+1} × S_n` acts as a global CNF automorphism of `phpCNF n`. -/
theorem phpPerm_isAut_phpCNF (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    IsCNFAutomorphism (phpCNF n) (phpPerm n σ τ) :=
  ⟨phpPerm_preserves_phpCNF_fwd n σ τ, by
    rw [phpPerm_invPerm]
    exact phpPerm_preserves_phpCNF_fwd n σ.invPerm τ.invPerm⟩

private theorem phpPerm_preserves_ontoHoleCNF_fwd (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    ∀ c ∈ ontoHoleCNF n, ∃ c' ∈ ontoHoleCNF n, ClauseEquiv ((phpPerm n σ τ).actClause c) c' := by
  intro c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  refine ⟨ontoHoleClause n (τ.fwd j),
    List.mem_map.mpr ⟨τ.fwd j, List.mem_finRange _, rfl⟩, fun l => ?_⟩
  constructor
  · intro hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl₀
    rw [phpPerm_actLit]
    exact List.mem_map.mpr ⟨σ.fwd i, List.mem_finRange _, rfl⟩
  · intro hl
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp hl
    refine List.mem_map.mpr ⟨⟨phpVar n (σ.inv i') j, true⟩,
      List.mem_map.mpr ⟨σ.inv i', List.mem_finRange _, rfl⟩, ?_⟩
    rw [phpPerm_actLit, σ.right_inv]

private theorem phpPerm_preserves_pigeonFuncCNF_fwd (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    ∀ c ∈ pigeonFuncCNF n,
      ∃ c' ∈ pigeonFuncCNF n, ClauseEquiv ((phpPerm n σ τ).actClause c) c' := by
  intro c hc
  obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc
  obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp h2
  have hlt : j₁.val < j₂.val := of_decide_eq_true (List.mem_filter.mp hj₂).2
  have hne : τ.fwd j₁ ≠ τ.fwd j₂ := fun heq => by
    have := τ.fwd_injective heq
    rw [this] at hlt
    exact Nat.lt_irrefl _ hlt
  have hmem_fn : ∀ (i' : Fin (n + 1)) (a b : Fin n), a.val < b.val →
      pigeonFuncClause n i' a b ∈ pigeonFuncCNF n := fun i' a b hab => by
    refine List.mem_flatMap.mpr ⟨i', List.mem_finRange _, ?_⟩
    refine List.mem_flatMap.mpr ⟨a, List.mem_finRange _, ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hab⟩, rfl⟩
  cases hcmp : decide ((τ.fwd j₁).val < (τ.fwd j₂).val) with
  | true =>
      have hlt' : (τ.fwd j₁).val < (τ.fwd j₂).val := of_decide_eq_true hcmp
      refine ⟨pigeonFuncClause n (σ.fwd i) (τ.fwd j₁) (τ.fwd j₂),
        hmem_fn (σ.fwd i) (τ.fwd j₁) (τ.fwd j₂) hlt', fun l => ?_⟩
      simp [pigeonFuncClause, SignedPerm.actClause]
  | false =>
      have hge : ¬ (τ.fwd j₁).val < (τ.fwd j₂).val := of_decide_eq_false hcmp
      have hlt' : (τ.fwd j₂).val < (τ.fwd j₁).val := by
        have hval_ne : (τ.fwd j₁).val ≠ (τ.fwd j₂).val := fun hv => hne (Fin.ext hv)
        omega
      refine ⟨pigeonFuncClause n (σ.fwd i) (τ.fwd j₂) (τ.fwd j₁),
        hmem_fn (σ.fwd i) (τ.fwd j₂) (τ.fwd j₁) hlt', fun l => ?_⟩
      simp only [pigeonFuncClause, SignedPerm.actClause, List.map_cons, List.map_nil,
        phpPerm_actLit, List.mem_cons, List.not_mem_nil, or_false]
      exact or_comm

/-- Every `(σ, τ) ∈ S_{n+1} × S_n` acts as a global CNF automorphism of `fphpCNF n`. -/
theorem phpPerm_isAut_fphpCNF (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    IsCNFAutomorphism (fphpCNF n) (phpPerm n σ τ) := by
  have hfwd : ∀ (a : FinPerm (n + 1)) (b : FinPerm n) (c : Clause ((n + 1) * n)),
      c ∈ fphpCNF n →
      ∃ c' ∈ fphpCNF n, ClauseEquiv ((phpPerm n a b).actClause c) c' := by
    intro a b c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_phpCNF_fwd n a b c h1
      exact ⟨c', List.mem_append_left _ hc', heq⟩
    · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_pigeonFuncCNF_fwd n a b c h2
      exact ⟨c', List.mem_append_right _ hc', heq⟩
  exact ⟨hfwd σ τ, by rw [phpPerm_invPerm]; exact hfwd σ.invPerm τ.invPerm⟩

/-- Every `(σ, τ) ∈ S_{n+1} × S_n` acts as a global CNF automorphism of `ontoPHPCNF n`. -/
theorem phpPerm_isAut_ontoPHPCNF (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    IsCNFAutomorphism (ontoPHPCNF n) (phpPerm n σ τ) := by
  have hfwd : ∀ (a : FinPerm (n + 1)) (b : FinPerm n) (c : Clause ((n + 1) * n)),
      c ∈ ontoPHPCNF n →
      ∃ c' ∈ ontoPHPCNF n, ClauseEquiv ((phpPerm n a b).actClause c) c' := by
    intro a b c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_phpCNF_fwd n a b c h1
      exact ⟨c', List.mem_append_left _ hc', heq⟩
    · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_ontoHoleCNF_fwd n a b c h2
      exact ⟨c', List.mem_append_right _ hc', heq⟩
  exact ⟨hfwd σ τ, by rw [phpPerm_invPerm]; exact hfwd σ.invPerm τ.invPerm⟩

/-- Every `(σ, τ) ∈ S_{n+1} × S_n` acts as a global CNF automorphism of `bijectivePHPCNF n`. -/
theorem phpPerm_isAut_bijectivePHPCNF (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n) :
    IsCNFAutomorphism (bijectivePHPCNF n) (phpPerm n σ τ) := by
  have hfwd : ∀ (a : FinPerm (n + 1)) (b : FinPerm n) (c : Clause ((n + 1) * n)),
      c ∈ bijectivePHPCNF n →
      ∃ c' ∈ bijectivePHPCNF n, ClauseEquiv ((phpPerm n a b).actClause c) c' := by
    intro a b c hc
    dsimp only [bijectivePHPCNF, fOntoPhpCNF] at hc ⊢
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_phpCNF_fwd n a b c h1
        exact ⟨c', List.mem_append_left _ (List.mem_append_left _ hc'), heq⟩
      · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_ontoHoleCNF_fwd n a b c h2
        exact ⟨c', List.mem_append_left _ (List.mem_append_right _ hc'), heq⟩
    · obtain ⟨c', hc', heq⟩ := phpPerm_preserves_pigeonFuncCNF_fwd n a b c h3
      exact ⟨c', List.mem_append_right _ hc', heq⟩
  exact ⟨hfwd σ τ, by rw [phpPerm_invPerm]; exact hfwd σ.invPerm τ.invPerm⟩

/-- Hole-swap automorphism on `phpCNF n` exchanging holes `j₁` and `j₂` while fixing all pigeons. -/
def phpHoleSwap (n : Nat) (j₁ j₂ : Fin n) : SignedPerm ((n + 1) * n) :=
  phpPerm n (FinPerm.id (n + 1)) (FinPerm.swap j₁ j₂)

/-- `phpHoleSwap n j₁ j₂` is an automorphism of `phpCNF n`. -/
theorem phpHoleSwap_isAut_phpCNF (n : Nat) (j₁ j₂ : Fin n) :
    IsCNFAutomorphism (phpCNF n) (phpHoleSwap n j₁ j₂) :=
  phpPerm_isAut_phpCNF n (FinPerm.id (n + 1)) (FinPerm.swap j₁ j₂)

/-- `phpHoleSwap n j₁ j₂` is an automorphism of `bijectivePHPCNF n`. -/
theorem phpHoleSwap_isAut_bijectivePHPCNF (n : Nat) (j₁ j₂ : Fin n) :
    IsCNFAutomorphism (bijectivePHPCNF n) (phpHoleSwap n j₁ j₂) :=
  phpPerm_isAut_bijectivePHPCNF n (FinPerm.id (n + 1)) (FinPerm.swap j₁ j₂)

/-! ## Section 2: Krishnamurthy's (1985) `O(n^2)` `Sym-Res` Refutation of `phpCNF n` -/

/-- The `r`-th diagonal clause `diagClause n r = ⋁_{n - r ≤ j < n} ¬x_{j + 1, j}`.
At `r = n` this is `⋁_{0 ≤ j < n} ¬x_{j + 1, j}`; at `r = 0` this is the empty clause `[]`. -/
def diagClause (n r : Nat) : Clause ((n + 1) * n) :=
  ((List.finRange n).filter fun j => decide (n - r ≤ j.val)).map fun j =>
    ⟨phpVar n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ j, false⟩

/-- `diagClause n 0` is the empty clause `[]`. -/
theorem diagClause_zero (n : Nat) : diagClause n 0 = [] := by
  dsimp only [diagClause]
  have hnil : (List.finRange n).filter (fun j : Fin n => decide (n - 0 ≤ j.val)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j _
    simp only [Nat.sub_zero, decide_eq_true_eq]
    exact Nat.not_le_of_lt j.isLt
  rw [hnil]; rfl

/-- Membership characterization for `diagClause n r`. -/
theorem mem_diagClause_iff {n r : Nat} {l : Lit ((n + 1) * n)} :
    l ∈ diagClause n r ↔
      ∃ j : Fin n, n - r ≤ j.val ∧
        l = ⟨phpVar n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ j, false⟩ := by
  dsimp only [diagClause]
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, of_decide_eq_true (List.mem_filter.mp hj).2, rfl⟩
  · rintro ⟨j, hge, rfl⟩
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hge⟩, rfl⟩

/-- Under a hole swap `phpHoleSwap n j₀ ⟨n - r - 1, _⟩` with `j₀ < n - r`, `diagClause n (r + 1)`
maps modulo `ClauseEquiv` to `⟨phpVar n ⟨n - r, _⟩ j₀, false⟩ :: diagClause n r`. -/
theorem phpHoleSwap_diagClause_equiv {n r : Nat} (hr : r < n) (j₀ : Fin n) (hj₀ : j₀.val < n - r) :
    let jPiv : Fin n := ⟨n - r - 1, by omega⟩
    let p : Fin (n + 1) := ⟨n - r, by omega⟩
    ClauseEquiv ((phpHoleSwap n j₀ jPiv).actClause (diagClause n (r + 1)))
      (⟨phpVar n p j₀, false⟩ :: diagClause n r) := by
  intro jPiv p l
  constructor
  · intro hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hge, rfl⟩ := mem_diagClause_iff.mp hl₀
    dsimp only [phpHoleSwap]
    rw [phpPerm_actLit]
    dsimp only [FinPerm.id, FinPerm.swap, swapFin]
    cases hcmp : decide (j = jPiv) with
    | true =>
        have hjeq : j = jPiv := of_decide_eq_true hcmp
        subst hjeq
        have hp_eq : (⟨jPiv.val + 1, Nat.succ_lt_succ jPiv.isLt⟩ : Fin (n + 1)) = p :=
          Fin.ext (by dsimp only [jPiv, p]; omega)
        have hsw : (if jPiv = j₀ then jPiv else if jPiv = jPiv then j₀ else jPiv) = j₀ := by
          cases h0 : decide (jPiv = j₀) with
          | true =>
              have heq := of_decide_eq_true h0
              simp [heq]
          | false =>
              have hne := of_decide_eq_false h0
              simp [hne]
        rw [hp_eq, hsw]
        exact List.mem_cons_self
    | false =>
        have hjne : j ≠ jPiv := of_decide_eq_false hcmp
        have hj_ge_nr : n - r ≤ j.val := by
          have hv : j.val ≠ n - r - 1 := fun hv => hjne (Fin.ext hv)
          omega
        have hjne0 : j ≠ j₀ := fun heq => by rw [heq] at hj_ge_nr; omega
        simp only [hjne0, hjne, ↓reduceIte]
        exact List.mem_cons_of_mem _ (mem_diagClause_iff.mpr ⟨j, hj_ge_nr, rfl⟩)
  · intro hl
    rcases List.mem_cons.mp hl with rfl | hrest
    · refine List.mem_map.mpr ⟨⟨phpVar n p jPiv, false⟩, ?_, ?_⟩
      · refine mem_diagClause_iff.mpr ⟨jPiv, by dsimp only [jPiv]; omega, ?_⟩
        have hp_eq : (⟨jPiv.val + 1, Nat.succ_lt_succ jPiv.isLt⟩ : Fin (n + 1)) = p :=
          Fin.ext (by dsimp only [jPiv, p]; omega)
        rw [hp_eq]
      · dsimp only [phpHoleSwap]
        rw [phpPerm_actLit]
        dsimp only [FinPerm.id, FinPerm.swap, swapFin]
        cases h0 : decide (jPiv = j₀) with
        | true =>
            have heq := of_decide_eq_true h0
            simp [heq]
        | false =>
            have hne := of_decide_eq_false h0
            simp [hne]
    · obtain ⟨j, hge, rfl⟩ := mem_diagClause_iff.mp hrest
      have hjne0 : j ≠ j₀ := fun heq => by rw [heq] at hge; omega
      have hjnep : j ≠ jPiv := fun heq => by
        have := congrArg Fin.val heq
        dsimp only [jPiv] at this; omega
      refine List.mem_map.mpr ⟨⟨phpVar n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ j, false⟩,
        mem_diagClause_iff.mpr ⟨j, by omega, rfl⟩, ?_⟩
      dsimp only [phpHoleSwap]
      rw [phpPerm_actLit]
      dsimp only [FinPerm.id, FinPerm.swap, swapFin]
      simp [hjne0, hjnep]

/-- All symmetries used in a `SymResBuilder` satisfy `SymOk`. -/
private def BuilderSymsOk {n : Nat} {cnf : CNF n} (SymOk : SignedPerm n → Prop)
    (b : SymResBuilder cnf) : Prop :=
  ∀ s ∈ b.steps, ∀ idx p c, s = .sym idx p c → SymOk p

private theorem builderSymsOk_push {n : Nat} {cnf : CNF n} {SymOk : SignedPerm n → Prop}
    {b : SymResBuilder cnf} (hb : BuilderSymsOk SymOk b)
    (s : SymResStep n) (hs : s.isValid cnf b.clauses = true)
    (hstep : ∀ idx p c, s = .sym idx p c → SymOk p) :
    BuilderSymsOk SymOk (b.push s hs).1 := by
  intro x hx idx p c hxeq
  dsimp only [SymResBuilder.push] at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hb x h1 idx p c hxeq
  · rw [List.mem_singleton.mp h2] at hxeq
    exact hstep idx p c hxeq

/-- Sequentially resolve away every positive pivot literal in `pivots` (using a `P`-guarded
partner generator that emits 1 step per pivot), preserving `BuilderSymsOk SymOk`. -/
private def resolvePivotsGuard {n : Nat} {cnf : CNF n}
    (SymOk : SignedPerm n → Prop)
    (P : Fin n → Prop) (tail : Clause n)
    (stepPartner : (b : SymResBuilder cnf) → BuilderSymsOk SymOk b → (v : Fin n) → P v →
      { p : SymResBuilder cnf × Nat //
        p.1.steps.length = b.steps.length + 1 ∧
        BuilderSymsOk SymOk p.1 ∧
        (∀ (i : Nat) (c : Clause n), b.clauses[i]? = some c → p.1.clauses[i]? = some c) ∧
        ∃ d, p.1.clauses[p.2]? = some d ∧
          ⟨v, false⟩ ∈ d ∧
          (∀ lt ∈ d, lt = ⟨v, false⟩ ∨ lt ∈ tail) })
    (b : SymResBuilder cnf) (hb : BuilderSymsOk SymOk b)
    (idxCur : Nat) (pivots : List (Fin n)) (hpiv : ∀ v ∈ pivots, P v)
    (hcur : b.clauses[idxCur]? = some (pivots.map (fun v => ⟨v, true⟩) ++ tail)) :
    { p : SymResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 2 * pivots.length ∧
      BuilderSymsOk SymOk p.1 ∧
      (∀ (i : Nat) (c : Clause n), b.clauses[i]? = some c → p.1.clauses[i]? = some c) ∧
      p.1.clauses[p.2]? = some tail } :=
  match pivots with
  | [] => ⟨(b, idxCur), by simp, hb, fun _ _ h => h, by simpa using hcur⟩
  | v :: vs =>
      let r1 := stepPartner b hb v (hpiv v List.mem_cons_self)
      let b1 := r1.1.1
      let idxP := r1.1.2
      have hcur1 : b1.clauses[idxCur]? =
          some (⟨v, true⟩ :: (vs.map (fun w => ⟨w, true⟩) ++ tail)) := by
        have := r1.2.2.2.1 idxCur _ hcur
        simpa only [List.map_cons, List.cons_append] using this
      let nextC : Clause n := vs.map (fun w => ⟨w, true⟩) ++ tail
      let sRes : SymResStep n := .resolve v idxCur idxP nextC
      have hsRes : sRes.isValid cnf b1.clauses = true := by
        obtain ⟨d, hd, hneg_d, hsub_d⟩ := r1.2.2.2.2
        dsimp only [sRes, SymResStep.isValid]
        rw [hcur1, hd]
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨List.mem_cons_self, hneg_d⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · rcases List.mem_cons.mp hlt with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr hmem
        · rcases hsub_d lt hlt with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hmem)
      let r2 := b1.push sRes hsRes
      have hr2 := b1.push_spec sRes hsRes
      have hb2 : BuilderSymsOk SymOk r2.1 :=
        builderSymsOk_push r1.2.2.1 sRes hsRes (fun _ _ _ h => by dsimp only [sRes] at h; cases h)
      have hcur2 : r2.1.clauses[r2.2]? = some (vs.map (fun w => ⟨w, true⟩) ++ tail) := by
        simpa only [r2, sRes, nextC, SymResStep.clause] using hr2.2.2.2
      have hrec := resolvePivotsGuard SymOk P tail stepPartner r2.1 hb2 r2.2 vs
        (fun w hw => hpiv w (List.mem_cons_of_mem _ hw)) hcur2
      ⟨hrec.1,
        by
          rw [hrec.2.1, hr2.1, r1.2.1]
          simp only [List.length_cons]
          omega,
        hrec.2.2.1,
        fun i c hi => hrec.2.2.2.1 i c (hr2.2.2.1 i c (r1.2.2.2.1 i c hi)),
        hrec.2.2.2.2⟩

/-- Predicate identifying hole-swap automorphisms of `phpCNF n`. -/
private def IsPhpHoleSwap (n : Nat) (p : SignedPerm ((n + 1) * n)) : Prop :=
  ∃ j₁ j₂ : Fin n, p = phpHoleSwap n j₁ j₂

/-- Base stage of Krishnamurthy's PHP proof: derive `diagClause n n` in `2 * n + 2` steps. -/
private theorem buildDiagBase (n : Nat) :
    ∃ (b : SymResBuilder (phpCNF n)) (idx : Nat),
      b.steps.length = 2 * n + 2 ∧
      BuilderSymsOk (IsPhpHoleSwap n) b ∧
      b.clauses[idx]? = some (diagClause n n) := by
  let b0 := SymResBuilder.empty (phpCNF n)
  let p0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let sTot : SymResStep ((n + 1) * n) := .axiomClause (phpTotalityClause n p0)
  have hsTot : sTot.isValid (phpCNF n) b0.clauses = true :=
    decide_eq_true (phpTotalityClause_mem_phpCNF n p0)
  let rTot := b0.push sTot hsTot
  have hrTot := b0.push_spec sTot hsTot
  let pivots : List (Fin ((n + 1) * n)) := (List.finRange n).map (fun j => phpVar n p0 j)
  let sWk : SymResStep ((n + 1) * n) :=
    .weaken rTot.2 (pivots.map (fun v => ⟨v, true⟩) ++ diagClause n n)
  have hsWk : sWk.isValid (phpCNF n) rTot.1.clauses = true := by
    dsimp only [sWk, SymResStep.isValid]
    rw [hrTot.2.2.2, List.all_eq_true]
    intro lt hlt
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
    refine decide_eq_true (List.mem_append_left _ ?_)
    exact List.mem_map.mpr ⟨phpVar n p0 j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
  let rWk := rTot.1.push sWk hsWk
  have hrWk := rTot.1.push_spec sWk hsWk
  have hbWk : BuilderSymsOk (IsPhpHoleSwap n) rWk.1 :=
    builderSymsOk_push
      (builderSymsOk_push (fun _ hx => by cases hx) sTot hsTot
        (fun _ _ _ h => by dsimp only [sTot] at h; cases h))
      sWk hsWk (fun _ _ _ h => by dsimp only [sWk] at h; cases h)
  let P : Fin ((n + 1) * n) → Prop := fun v => ∃ j : Fin n, v = phpVar n p0 j
  have hpiv : ∀ v ∈ pivots, P v := fun v hv => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨j, rfl⟩
  have hpartner : (b : SymResBuilder (phpCNF n)) → BuilderSymsOk (IsPhpHoleSwap n) b →
      (v : Fin ((n + 1) * n)) → P v →
      { p : SymResBuilder (phpCNF n) × Nat //
        p.1.steps.length = b.steps.length + 1 ∧
        BuilderSymsOk (IsPhpHoleSwap n) p.1 ∧
        (∀ (i : Nat) (c : Clause ((n + 1) * n)), b.clauses[i]? = some c → p.1.clauses[i]? = some c) ∧
        ∃ d, p.1.clauses[p.2]? = some d ∧
          ⟨v, false⟩ ∈ d ∧
          (∀ lt ∈ d, lt = ⟨v, false⟩ ∨ lt ∈ diagClause n n) } := by
    intro b hb v hv
    let j : Fin n := (decodePhpVar n v).2
    have hv_eq : v = phpVar n p0 j := by
      obtain ⟨j', rfl⟩ := hv
      have hj : j = j' := by dsimp only [j]; rw [decodePhpVar_phpVar]
      rw [hj]
    let pNext : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hlt : p0.val < pNext.val := by dsimp only [p0, pNext]; omega
    let cl := phpInjectivityClause n p0 pNext j
    let sAx : SymResStep ((n + 1) * n) := .axiomClause cl
    have hsAx : sAx.isValid (phpCNF n) b.clauses = true :=
      decide_eq_true (phpInjectivityClause_mem_phpCNF hlt j)
    let r := b.push sAx hsAx
    have hr := b.push_spec sAx hsAx
    refine ⟨r, hr.1,
      builderSymsOk_push hb sAx hsAx (fun _ _ _ h => by dsimp only [sAx] at h; cases h),
      hr.2.2.1, cl, hr.2.2.2, ?_, ?_⟩
    · dsimp only [cl, phpInjectivityClause]
      rw [hv_eq]; exact List.mem_cons_self
    · intro lt hlt_cl
      dsimp only [cl, phpInjectivityClause] at hlt_cl
      rcases List.mem_cons.mp hlt_cl with rfl | h2
      · left; rw [hv_eq]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · right; exact mem_diagClause_iff.mpr ⟨j, by omega, rfl⟩
        · cases h3
  have hres := resolvePivotsGuard (IsPhpHoleSwap n) P (diagClause n n) hpartner rWk.1 hbWk rWk.2
    pivots hpiv hrWk.2.2.2
  refine ⟨hres.1.1, hres.1.2, ?_, hres.2.2.1, hres.2.2.2.2⟩
  rw [hres.2.1, hrWk.1, hrTot.1]
  have hlen : pivots.length = n := by simp [pivots]
  have h0 : b0.steps.length = 0 := rfl
  omega

/-- Inductive stage of Krishnamurthy's PHP proof: given `diagClause n (r + 1)` at `idxPrev`
(`r < n`), derive `diagClause n r` in `2 * n + 2` steps using `r` injectivity axioms and `n - r`
Symmetry-Rule hole swaps. -/
private theorem buildDiagStep (n r : Nat) (hr : r < n)
    (b : SymResBuilder (phpCNF n)) (hb : BuilderSymsOk (IsPhpHoleSwap n) b)
    (idxPrev : Nat) (hprev : b.clauses[idxPrev]? = some (diagClause n (r + 1))) :
    ∃ (b' : SymResBuilder (phpCNF n)) (idx' : Nat),
      b'.steps.length = b.steps.length + (2 * n + 2) ∧
      BuilderSymsOk (IsPhpHoleSwap n) b' ∧
      b'.clauses[idx']? = some (diagClause n r) := by
  let p : Fin (n + 1) := ⟨n - r, by omega⟩
  let jPiv : Fin n := ⟨n - r - 1, by omega⟩
  let sTot : SymResStep ((n + 1) * n) := .axiomClause (phpTotalityClause n p)
  have hsTot : sTot.isValid (phpCNF n) b.clauses = true :=
    decide_eq_true (phpTotalityClause_mem_phpCNF n p)
  let rTot := b.push sTot hsTot
  have hrTot := b.push_spec sTot hsTot
  let pivots : List (Fin ((n + 1) * n)) := (List.finRange n).map (fun j => phpVar n p j)
  let sWk : SymResStep ((n + 1) * n) :=
    .weaken rTot.2 (pivots.map (fun v => ⟨v, true⟩) ++ diagClause n r)
  have hsWk : sWk.isValid (phpCNF n) rTot.1.clauses = true := by
    dsimp only [sWk, SymResStep.isValid]
    rw [hrTot.2.2.2, List.all_eq_true]
    intro lt hlt
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
    refine decide_eq_true (List.mem_append_left _ ?_)
    exact List.mem_map.mpr ⟨phpVar n p j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
  let rWk := rTot.1.push sWk hsWk
  have hrWk := rTot.1.push_spec sWk hsWk
  have hbWk : BuilderSymsOk (IsPhpHoleSwap n) rWk.1 :=
    builderSymsOk_push
      (builderSymsOk_push hb sTot hsTot (fun _ _ _ h => by dsimp only [sTot] at h; cases h))
      sWk hsWk (fun _ _ _ h => by dsimp only [sWk] at h; cases h)
  have hprevWk : rWk.1.clauses[idxPrev]? = some (diagClause n (r + 1)) :=
    hrWk.2.2.1 idxPrev _ (hrTot.2.2.1 idxPrev _ hprev)
  let P : Fin ((n + 1) * n) → Prop := fun v => ∃ j : Fin n, v = phpVar n p j
  have hpiv : ∀ v ∈ pivots, P v := fun v hv => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨j, rfl⟩
  -- Strengthen `resolvePivotsGuard` by passing a partner generator that preserves `idxPrev`?
  -- Notice `b.clauses[idxPrev]? = some (diagClause n (r + 1))` can be proved directly if we
  -- define a small inline helper or just check `idxPrev` inside the loop!
  -- Actually: `resolvePivotsGuard` gives `b` in the partner callback, so let's keep `hprev_b`
  -- by factoring a 15-line loop that preserves `b.clauses[idxPrev]? = some (diagClause n (r + 1))`!
  let rec loop (bCur : SymResBuilder (phpCNF n)) (hbCur : BuilderSymsOk (IsPhpHoleSwap n) bCur)
      (hprevCur : bCur.clauses[idxPrev]? = some (diagClause n (r + 1)))
      (idxCur : Nat) (rem : List (Fin ((n + 1) * n))) (hrem : ∀ v ∈ rem, P v)
      (hcur : bCur.clauses[idxCur]? = some (rem.map (fun v => ⟨v, true⟩) ++ diagClause n r)) :
      { q : SymResBuilder (phpCNF n) × Nat //
        q.1.steps.length = bCur.steps.length + 2 * rem.length ∧
        BuilderSymsOk (IsPhpHoleSwap n) q.1 ∧
        q.1.clauses[q.2]? = some (diagClause n r) } :=
    match rem with
    | [] => ⟨(bCur, idxCur), by simp, hbCur, by simpa using hcur⟩
    | v :: vs =>
        let j : Fin n := (decodePhpVar n v).2
        have hv_eq : v = phpVar n p j := by
          obtain ⟨j', rfl⟩ := hrem v List.mem_cons_self
          have hj : j = j' := by dsimp only [j]; rw [decodePhpVar_phpVar]
          rw [hj]
        have hstep1 : { q : SymResBuilder (phpCNF n) × Nat //
            q.1.steps.length = bCur.steps.length + 1 ∧
            BuilderSymsOk (IsPhpHoleSwap n) q.1 ∧
            (∀ i c, bCur.clauses[i]? = some c → q.1.clauses[i]? = some c) ∧
            ∃ d, q.1.clauses[q.2]? = some d ∧
              ⟨v, false⟩ ∈ d ∧
              (∀ lt ∈ d, lt = ⟨v, false⟩ ∨ lt ∈ diagClause n r) } := by
          cases hcmp : decide (j.val < n - r) with
          | true =>
              have hjlt : j.val < n - r := of_decide_eq_true hcmp
              let cl : Clause ((n + 1) * n) := ⟨phpVar n p j, false⟩ :: diagClause n r
              let sSym : SymResStep ((n + 1) * n) := .sym idxPrev (phpHoleSwap n j jPiv) cl
              have hsSym : sSym.isValid (phpCNF n) bCur.clauses = true := by
                dsimp only [sSym, SymResStep.isValid]
                rw [hprevCur, Bool.and_eq_true]
                exact ⟨(isCNFAutBool_eq_true_iff _ _).mpr (phpHoleSwap_isAut_phpCNF n j jPiv),
                  (clauseEquivBool_eq_true_iff _ _).mpr (phpHoleSwap_diagClause_equiv hr j hjlt)⟩
              let r1 := bCur.push sSym hsSym
              have hr1 := bCur.push_spec sSym hsSym
              refine ⟨r1, hr1.1,
                builderSymsOk_push hbCur sSym hsSym (fun _ p' _ h => by
                  injection h with _ hp' _; subst hp'; exact ⟨j, jPiv, rfl⟩),
                hr1.2.2.1, cl, hr1.2.2.2, ?_, ?_⟩
              · rw [hv_eq]; exact List.mem_cons_self
              · intro lt hlt_cl
                rcases List.mem_cons.mp hlt_cl with rfl | hrest
                · left; rw [hv_eq]
                · right; exact hrest
          | false =>
              have hjge : n - r ≤ j.val := by
                have := of_decide_eq_false hcmp; omega
              let pNext : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              have hlt : p.val < pNext.val := by dsimp only [p, pNext]; omega
              let cl := phpInjectivityClause n p pNext j
              let sAx : SymResStep ((n + 1) * n) := .axiomClause cl
              have hsAx : sAx.isValid (phpCNF n) bCur.clauses = true :=
                decide_eq_true (phpInjectivityClause_mem_phpCNF hlt j)
              let r1 := bCur.push sAx hsAx
              have hr1 := bCur.push_spec sAx hsAx
              refine ⟨r1, hr1.1,
                builderSymsOk_push hbCur sAx hsAx
                  (fun _ _ _ h => by dsimp only [sAx] at h; cases h),
                hr1.2.2.1, cl, hr1.2.2.2, ?_, ?_⟩
              · dsimp only [cl, phpInjectivityClause]
                rw [hv_eq]; exact List.mem_cons_self
              · intro lt hlt_cl
                dsimp only [cl, phpInjectivityClause] at hlt_cl
                rcases List.mem_cons.mp hlt_cl with rfl | h2
                · left; rw [hv_eq]
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · right; exact mem_diagClause_iff.mpr ⟨j, hjge, rfl⟩
                  · cases h3
        let b1 := hstep1.1.1
        let idxP := hstep1.1.2
        have hcur1 : b1.clauses[idxCur]? =
            some (⟨v, true⟩ :: (vs.map (fun w => ⟨w, true⟩) ++ diagClause n r)) := by
          have := hstep1.2.2.2.1 idxCur _ hcur
          simpa only [List.map_cons, List.cons_append] using this
        let nextC : Clause ((n + 1) * n) := vs.map (fun w => ⟨w, true⟩) ++ diagClause n r
        let sRes : SymResStep ((n + 1) * n) := .resolve v idxCur idxP nextC
        have hsRes : sRes.isValid (phpCNF n) b1.clauses = true := by
          obtain ⟨d, hd, hneg_d, hsub_d⟩ := hstep1.2.2.2.2
          dsimp only [sRes, SymResStep.isValid]
          rw [hcur1, hd]
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨List.mem_cons_self, hneg_d⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr hmem
          · rcases hsub_d lt hlt with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ hmem)
        let r2 := b1.push sRes hsRes
        have hr2 := b1.push_spec sRes hsRes
        have hb2 : BuilderSymsOk (IsPhpHoleSwap n) r2.1 :=
          builderSymsOk_push hstep1.2.2.1 sRes hsRes
            (fun _ _ _ h => by dsimp only [sRes] at h; cases h)
        have hprev2 : r2.1.clauses[idxPrev]? = some (diagClause n (r + 1)) :=
          hr2.2.2.1 idxPrev _ (hstep1.2.2.2.1 idxPrev _ hprevCur)
        have hrec := loop r2.1 hb2 hprev2 r2.2 vs
          (fun w hw => hrem w (List.mem_cons_of_mem _ hw)) hr2.2.2.2
        ⟨hrec.1,
          by
            rw [hrec.2.1, hr2.1, hstep1.2.1]
            simp only [List.length_cons]
            omega,
          hrec.2.2.1,
          hrec.2.2.2⟩
  have hdone := loop rWk.1 hbWk hprevWk rWk.2 pivots hpiv hrWk.2.2.2
  refine ⟨hdone.1.1, hdone.1.2, ?_, hdone.2.2.1, hdone.2.2.2⟩
  rw [hdone.2.1, hrWk.1, hrTot.1]
  have hlen : pivots.length = n := by simp [pivots]
  omega

/-- Downward induction deriving `diagClause n 0 = []` from `diagClause n r` in `r * (2 * n + 2)` steps. -/
private theorem buildDiagDown (n : Nat) :
    ∀ (r : Nat), r ≤ n →
      ∀ (b : SymResBuilder (phpCNF n)), BuilderSymsOk (IsPhpHoleSwap n) b →
      ∀ (idx : Nat), b.clauses[idx]? = some (diagClause n r) →
      ∃ (b' : SymResBuilder (phpCNF n)) (idx' : Nat),
        b'.steps.length = b.steps.length + r * (2 * n + 2) ∧
        BuilderSymsOk (IsPhpHoleSwap n) b' ∧
        b'.clauses[idx']? = some []
  | 0, _, b, hb, idx, hidx =>
      ⟨b, idx, by simp, hb, by rw [diagClause_zero] at hidx; exact hidx⟩
  | r + 1, hr, b, hb, idx, hidx => by
      obtain ⟨b1, idx1, hlen1, hb1, hcl1⟩ := buildDiagStep n r (Nat.lt_of_succ_le hr) b hb idx hidx
      obtain ⟨b2, idx2, hlen2, hb2, hcl2⟩ :=
        buildDiagDown n r (Nat.le_of_succ_le hr) b1 hb1 idx1 hcl1
      refine ⟨b2, idx2, ?_, hb2, hcl2⟩
      have hmul : (r + 1) * (2 * n + 2) = r * (2 * n + 2) + (2 * n + 2) := Nat.succ_mul _ _
      omega

/-- Explicit Krishnamurthy `SymResProof (phpCNF n)` together with exact size and symmetry invariant. -/
private theorem krishnamurthyPhpProof (n : Nat) :
    ∃ π : SymResProof (phpCNF n),
      π.size = (n + 1) * (2 * n + 2) + 1 ∧
      ∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → IsPhpHoleSwap n p := by
  obtain ⟨b1, idx1, hlen1, hb1, hcl1⟩ := buildDiagBase n
  obtain ⟨b2, idx2, hlen2, hb2, hcl2⟩ := buildDiagDown n n (Nat.le_refl n) b1 hb1 idx1 hcl1
  let π := b2.finish idx2 hcl2
  refine ⟨π, ?_, ?_⟩
  · dsimp only [π]
    rw [SymResBuilder.finish_size]
    have hmul : (n + 1) * (2 * n + 2) = n * (2 * n + 2) + (2 * n + 2) := Nat.succ_mul _ _
    omega
  · intro s hs idx p c hseq
    dsimp only [π, SymResBuilder.finish, SymResBuilder.push] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hb2 s h1 idx p c hseq
    · rw [List.mem_singleton.mp h2] at hseq; cases hseq

/-- **Krishnamurthy's (1985) Polynomial-Size `Sym-Res` Refutation of `phpCNF n`
(`krishnamurthy_symRes_php_poly_ub`):**
For every `n : Nat`, `phpCNF n` admits an explicit `SymResProof` of quadratic size
`≤ 4 * (n + 1) ^ 2` (in fact `(n + 1) * (2 * n + 2) + 1`). -/
theorem krishnamurthy_symRes_php_poly_ub (n : Nat) :
    ∃ π : SymResProof (phpCNF n), π.size ≤ 4 * (n + 1) ^ 2 := by
  obtain ⟨π, hsz, _⟩ := krishnamurthyPhpProof n
  refine ⟨π, ?_⟩
  rw [hsz, Nat.pow_two]
  have h1 : (n + 1) * (2 * n + 2) = 2 * ((n + 1) * (n + 1)) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]
    ac_rfl
  have h2 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  omega

/-- **Krishnamurthy `O(n^2)` `Sym-Res` Refutation of `bijectivePHPCNF n`:**
Lifting `krishnamurthyPhpProof n` via `phpCNF n ⊆ bijectivePHPCNF n` and
`phpHoleSwap_isAut_bijectivePHPCNF` gives an `O(n^2)` `SymResProof (bijectivePHPCNF n)`. -/
theorem krishnamurthy_symRes_bijectivePHP_poly_ub (n : Nat) :
    ∃ π : SymResProof (bijectivePHPCNF n), π.size ≤ 4 * (n + 1) ^ 2 := by
  obtain ⟨π, hsz, hsym⟩ := krishnamurthyPhpProof n
  let π' := symResProof_lift_subset (phpCNF_subset_bijectivePHPCNF n) π fun s hs idx p c hseq => by
    obtain ⟨j₁, j₂, rfl⟩ := hsym s hs idx p c hseq
    exact phpHoleSwap_isAut_bijectivePHPCNF n j₁ j₂
  refine ⟨π', ?_⟩
  have hsz' : π'.size = π.size := rfl
  rw [hsz', hsz, Nat.pow_two]
  have h1 : (n + 1) * (2 * n + 2) = 2 * ((n + 1) * (n + 1)) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]
    ac_rfl
  have h2 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  omega

/-! ## Section 3: Unconditional Exponential Separation `DAGRes ⊊_p Sym-Res` -/

/-- `DAGRes` cannot `p`-simulate `Sym-Res` (`dagRes_cannot_p_simulate_symRes`):
witnessed unconditionally on `phpCNF n` by Krishnamurthy's `O(n^2)` `Sym-Res` refutation vs.
the superpolynomial `DAGRes` lower bound (`dagRes_php_superpoly_lower_bound`). -/
theorem dagRes_cannot_p_simulate_symRes : ¬ PSimulates dagResSystem symResSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, hlb⟩ := dagRes_php_superpoly_lower_bound (3 * k) (c * 12 ^ k)
  obtain ⟨π, hπ⟩ := krishnamurthy_symRes_php_poly_ub n
  obtain ⟨δ, hδ⟩ := hsim π
  have hgt : c * 12 ^ k * (n + 2) ^ (3 * k) < δ.size := hlb δ
  have hbase : π.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 12 * (n + 2) ^ 3 := by
    have hcnf := cnfSize_phpCNF_le n
    have hsq1 : (n + 1) ^ 2 ≤ (n + 2) ^ 3 := by
      have h1 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans h1 h2
    have hmul : (n + 1) * n ≤ (n + 2) ^ 3 := by
      have h1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      rw [← Nat.pow_two] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 2 ≤ (n + 2) ^ 3 := by
      have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    omega
  have hpow : (π.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k ≤
      12 ^ k * (n + 2) ^ (3 * k) := by
    calc (π.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k
        ≤ (12 * (n + 2) ^ 3) ^ k := Nat.pow_le_pow_left hbase k
      _ = 12 ^ k * ((n + 2) ^ 3) ^ k := Nat.mul_pow 12 ((n + 2) ^ 3) k
      _ = 12 ^ k * (n + 2) ^ (3 * k) := by rw [← Nat.pow_mul]
  have hle : δ.size ≤ c * 12 ^ k * (n + 2) ^ (3 * k) := by
    calc δ.size ≤ c * (π.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k := hδ
      _ ≤ c * (12 ^ k * (n + 2) ^ (3 * k)) := Nat.mul_le_mul_left c hpow
      _ = c * 12 ^ k * (n + 2) ^ (3 * k) := by rw [Nat.mul_assoc]
  omega

/-- **Unconditional Exponential Separation `DAGRes ⊊_p Sym-Res` (`dagRes_strictly_below_symRes_via_php`):**
`Sym-Res` `p`-simulates `DAGRes`, `DAGRes` cannot `p`-simulate `Sym-Res`, and `phpCNF n` has
`O(n^2)` `Sym-Res` refutations while every `DAGRes` refutation requires exponential size for
`n ≥ 4 ^ 125`. -/
theorem dagRes_strictly_below_symRes_via_php :
    PSimulates symResSystem dagResSystem ∧
    ¬ PSimulates dagResSystem symResSystem ∧
    (∀ n : Nat, ∃ π : SymResProof (phpCNF n), π.size ≤ 4 * (n + 1) ^ 2) ∧
    (∀ (n : Nat), 4 ^ 125 ≤ n → ∀ π : DAGResProof (phpCNF n),
      4 ≤ natRoot 125 n ∧
      2 ^ (natRoot 125 n) ≤ (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) :=
  ⟨dagRes_le_symRes,
   dagRes_cannot_p_simulate_symRes,
   krishnamurthy_symRes_php_poly_ub,
   fun n hn π => dagRes_php_exp_lower_bound n hn π⟩

/-! ## Section 4: Symmetric `Count_2(K_{2m+1})` Odd-Matching `O(m^2)` `Sym-Res` Refutation -/

/-- Unordered edge variable encoding `e_{u, v} = e_{v, u}` inside `Fin ((2 * m + 1) * (2 * m + 1))`
via `(min u v) * (2 * m + 1) + max u v`. -/
def count2Var (m : Nat) (u v : Fin (2 * m + 1)) : Fin ((2 * m + 1) * (2 * m + 1)) :=
  ⟨min u.val v.val * (2 * m + 1) + max u.val v.val, by
    have hmin : min u.val v.val ≤ 2 * m := by omega
    have hmax : max u.val v.val < 2 * m + 1 := by omega
    have hmul : min u.val v.val * (2 * m + 1) ≤ (2 * m) * (2 * m + 1) :=
      Nat.mul_le_mul_right _ hmin
    have hmul2 : (2 * m + 1) * (2 * m + 1) = (2 * m) * (2 * m + 1) + (2 * m + 1) :=
      Nat.succ_mul _ _
    omega⟩

/-- Symmetry of the unordered edge variable `count2Var m u v = count2Var m v u`. -/
theorem count2Var_comm (m : Nat) (u v : Fin (2 * m + 1)) :
    count2Var m u v = count2Var m v u := by
  apply Fin.ext
  dsimp only [count2Var]
  rw [Nat.min_comm, Nat.max_comm]

/-- Encode an ordered pair `(a, b)` into `Fin ((2 * m + 1) * (2 * m + 1))`. -/
def pairIdx (m : Nat) (a b : Fin (2 * m + 1)) : Fin ((2 * m + 1) * (2 * m + 1)) :=
  ⟨a.val * (2 * m + 1) + b.val, by
    have ha : a.val ≤ 2 * m := by omega
    have hb : b.val < 2 * m + 1 := b.isLt
    have hmul : a.val * (2 * m + 1) ≤ (2 * m) * (2 * m + 1) := Nat.mul_le_mul_right _ ha
    have hmul2 : (2 * m + 1) * (2 * m + 1) = (2 * m) * (2 * m + 1) + (2 * m + 1) :=
      Nat.succ_mul _ _
    omega⟩

/-- Decode `Fin ((2 * m + 1) * (2 * m + 1))` back into an ordered pair `(a, b)`. -/
def decodePairIdx (m : Nat) (k : Fin ((2 * m + 1) * (2 * m + 1))) :
    Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨k.val / (2 * m + 1), Nat.div_lt_of_lt_mul k.isLt⟩,
   ⟨k.val % (2 * m + 1), Nat.mod_lt k.val (Nat.succ_pos _)⟩)

private theorem pairIdx_decodePairIdx (m : Nat) (k : Fin ((2 * m + 1) * (2 * m + 1))) :
    pairIdx m (decodePairIdx m k).1 (decodePairIdx m k).2 = k := by
  apply Fin.ext
  dsimp only [pairIdx, decodePairIdx]
  have h := Nat.div_add_mod k.val (2 * m + 1)
  rw [Nat.mul_comm]
  exact h

private theorem decodePairIdx_pairIdx (m : Nat) (a b : Fin (2 * m + 1)) :
    decodePairIdx m (pairIdx m a b) = (a, b) := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [decodePairIdx, pairIdx]
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

/-- Unordered-edge action of a vertex permutation `σ : FinPerm (2 * m + 1)` on pairs `(a, b)`:
upper-triangular pairs (`a < b`) map to sorted `(min, max)`, lower-triangular pairs (`a > b`)
map to reverse-sorted `(max, min)`, and diagonal pairs `(a, a)` map to `(σ a, σ a)`. -/
private def actPairByPerm (m : Nat) (σ : FinPerm (2 * m + 1))
    (k : Fin ((2 * m + 1) * (2 * m + 1))) : Fin ((2 * m + 1) * (2 * m + 1)) :=
  let (a, b) := decodePairIdx m k
  let sa := σ.fwd a
  let sb := σ.fwd b
  if a.val < b.val then
    if sa.val < sb.val then pairIdx m sa sb else pairIdx m sb sa
  else if b.val < a.val then
    if sa.val < sb.val then pairIdx m sb sa else pairIdx m sa sb
  else
    pairIdx m sa sb

private theorem actPairByPerm_inv (m : Nat) (σ : FinPerm (2 * m + 1))
    (k : Fin ((2 * m + 1) * (2 * m + 1))) :
    actPairByPerm m σ.invPerm (actPairByPerm m σ k) = k := by
  let a := (decodePairIdx m k).1
  let b := (decodePairIdx m k).2
  have hk : k = pairIdx m a b := (pairIdx_decodePairIdx m k).symm
  rw [hk]
  dsimp only [actPairByPerm]
  rw [decodePairIdx_pairIdx]
  dsimp only [FinPerm.invPerm]
  cases h1 : decide (a.val < b.val) with
  | true =>
      have hab : a.val < b.val := of_decide_eq_true h1
      have hne : σ.fwd a ≠ σ.fwd b := fun h => by
        have := σ.fwd_injective h; rw [this] at hab; exact Nat.lt_irrefl _ hab
      simp only [hab, ↓reduceIte]
      cases h2 : decide ((σ.fwd a).val < (σ.fwd b).val) with
      | true =>
          have hs : (σ.fwd a).val < (σ.fwd b).val := of_decide_eq_true h2
          simp only [hs, ↓reduceIte, decodePairIdx_pairIdx, σ.left_inv, hab]
      | false =>
          have hs' : ¬ (σ.fwd a).val < (σ.fwd b).val := of_decide_eq_false h2
          have hgt : (σ.fwd b).val < (σ.fwd a).val := by
            have hv : (σ.fwd a).val ≠ (σ.fwd b).val := fun h => hne (Fin.ext h)
            omega
          simp only [hs', ↓reduceIte, decodePairIdx_pairIdx, hgt, σ.left_inv,
            show ¬ b.val < a.val by omega]
  | false =>
      have hnab : ¬ a.val < b.val := of_decide_eq_false h1
      simp only [hnab, ↓reduceIte]
      cases h2 : decide (b.val < a.val) with
      | true =>
          have hba : b.val < a.val := of_decide_eq_true h2
          have hne : σ.fwd a ≠ σ.fwd b := fun h => by
            have := σ.fwd_injective h; rw [this] at hba; exact Nat.lt_irrefl _ hba
          simp only [hba, ↓reduceIte]
          cases h3 : decide ((σ.fwd a).val < (σ.fwd b).val) with
          | true =>
              have hs : (σ.fwd a).val < (σ.fwd b).val := of_decide_eq_true h3
              have hn : ¬ (σ.fwd b).val < (σ.fwd a).val := by omega
              simp only [hs, ↓reduceIte, decodePairIdx_pairIdx, hn, σ.left_inv, hba]
          | false =>
              have hs' : ¬ (σ.fwd a).val < (σ.fwd b).val := of_decide_eq_false h3
              have hgt : (σ.fwd b).val < (σ.fwd a).val := by
                have hv : (σ.fwd a).val ≠ (σ.fwd b).val := fun h => hne (Fin.ext h)
                omega
              simp only [hs', ↓reduceIte, decodePairIdx_pairIdx, hgt,
                show ¬ (σ.fwd a).val < (σ.fwd b).val by omega, σ.left_inv,
                show ¬ a.val < b.val by omega]
      | false =>
          have hnba : ¬ b.val < a.val := of_decide_eq_false h2
          have heq : a = b := Fin.ext (by omega)
          simp only [hnba, ↓reduceIte, heq, decodePairIdx_pairIdx, Nat.lt_irrefl, σ.left_inv]

/-- Signed permutation induced by a vertex permutation `σ ∈ S_{2m+1}` on `count2CNF m` variables. -/
def count2Perm (m : Nat) (σ : FinPerm (2 * m + 1)) :
    SignedPerm ((2 * m + 1) * (2 * m + 1)) :=
  SignedPerm.ofVarPerm
    (actPairByPerm m σ)
    (actPairByPerm m σ.invPerm)
    (actPairByPerm_inv m σ)
    (fun k => by
      have h := actPairByPerm_inv m σ.invPerm k
      have hinv : σ.invPerm.invPerm = σ := FinPerm.ext fun _ => rfl
      rw [hinv] at h
      exact h)

/-- `count2Perm m σ` sends unordered edge `count2Var m u v` (`u ≠ v`) to `count2Var m (σ u) (σ v)`. -/
theorem count2Perm_actLit (m : Nat) (σ : FinPerm (2 * m + 1))
    {u v : Fin (2 * m + 1)} (huv : u ≠ v) (s : Bool) :
    (count2Perm m σ).actLit ⟨count2Var m u v, s⟩ =
      ⟨count2Var m (σ.fwd u) (σ.fwd v), s⟩ := by
  have hvar : (count2Perm m σ).fwd (count2Var m u v) = count2Var m (σ.fwd u) (σ.fwd v) := by
    dsimp only [count2Perm, SignedPerm.ofVarPerm, actPairByPerm]
    cases hcmp : decide (u.val < v.val) with
    | true =>
        have hlt : u.val < v.val := of_decide_eq_true hcmp
        have hcv : count2Var m u v = pairIdx m u v := by
          apply Fin.ext; dsimp only [count2Var, pairIdx]
          rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.max_eq_right (Nat.le_of_lt hlt)]
        rw [hcv, decodePairIdx_pairIdx]
        simp only [hlt, ↓reduceIte]
        cases hs : decide ((σ.fwd u).val < (σ.fwd v).val) with
        | true =>
            have hslt := of_decide_eq_true hs
            simp only [hslt, ↓reduceIte]
            apply Fin.ext; dsimp only [count2Var, pairIdx]
            rw [Nat.min_eq_left (Nat.le_of_lt hslt), Nat.max_eq_right (Nat.le_of_lt hslt)]
        | false =>
            have hsge := of_decide_eq_false hs
            simp only [hsge, ↓reduceIte]
            apply Fin.ext; dsimp only [count2Var, pairIdx]
            rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    | false =>
        have hgt : v.val < u.val := by
          have h1 := of_decide_eq_false hcmp
          have h2 : u.val ≠ v.val := fun h => huv (Fin.ext h)
          omega
        have hcv : count2Var m u v = pairIdx m v u := by
          apply Fin.ext; dsimp only [count2Var, pairIdx]
          rw [Nat.min_eq_right (Nat.le_of_lt hgt), Nat.max_eq_left (Nat.le_of_lt hgt)]
        rw [hcv, decodePairIdx_pairIdx]
        simp only [hgt, ↓reduceIte]
        cases hs : decide ((σ.fwd v).val < (σ.fwd u).val) with
        | true =>
            have hslt := of_decide_eq_true hs
            simp only [hslt, ↓reduceIte]
            apply Fin.ext; dsimp only [count2Var, pairIdx]
            rw [Nat.min_eq_right (Nat.le_of_lt hslt), Nat.max_eq_left (Nat.le_of_lt hslt)]
        | false =>
            have hsge := of_decide_eq_false hs
            simp only [hsge, ↓reduceIte]
            apply Fin.ext; dsimp only [count2Var, pairIdx]
            rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  dsimp only [SignedPerm.actLit]
  have hfl : (count2Perm m σ).flip (count2Var m u v) = false := rfl
  rw [hvar, hfl]
  cases s <;> rfl

/-- Totality clause for vertex `u` in `count2CNF m`: `⋁_{v ≠ u} e_{u, v}`. -/
def count2TotClause (m : Nat) (u : Fin (2 * m + 1)) : Clause ((2 * m + 1) * (2 * m + 1)) :=
  ((List.finRange (2 * m + 1)).filter fun v => decide (v ≠ u)).map fun v =>
    ⟨count2Var m u v, true⟩

/-- Disjointness clause for vertex `u` and distinct neighbors `v₁, v₂ ≠ u`: `¬e_{u, v₁} ∨ ¬e_{u, v₂}`. -/
def count2DisjClause (m : Nat) (u v₁ v₂ : Fin (2 * m + 1)) : Clause ((2 * m + 1) * (2 * m + 1)) :=
  [⟨count2Var m u v₁, false⟩, ⟨count2Var m u v₂, false⟩]

/-- Complete-graph odd-matching (`Count_2(K_{2m+1})`) CNF: every vertex in `K_{2m+1}` has an
incident matched edge and no vertex has two distinct incident matched edges. -/
def count2CNF (m : Nat) : CNF ((2 * m + 1) * (2 * m + 1)) :=
  (List.finRange (2 * m + 1)).map (count2TotClause m) ++
    (List.finRange (2 * m + 1)).flatMap fun u =>
      ((List.finRange (2 * m + 1)).filter fun v₁ => decide (v₁ ≠ u)).flatMap fun v₁ =>
        ((List.finRange (2 * m + 1)).filter fun v₂ =>
          decide (v₂ ≠ u) && decide (v₁.val < v₂.val)).map fun v₂ =>
            count2DisjClause m u v₁ v₂

/-- Every totality clause `count2TotClause m u` belongs to `count2CNF m`. -/
theorem count2TotClause_mem (m : Nat) (u : Fin (2 * m + 1)) :
    count2TotClause m u ∈ count2CNF m :=
  List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

/-- Every disjointness clause `count2DisjClause m u v₁ v₂` (`v₁, v₂ ≠ u`, `v₁ < v₂`) belongs to
`count2CNF m`. -/
theorem count2DisjClause_mem {m : Nat} {u v₁ v₂ : Fin (2 * m + 1)}
    (h1 : v₁ ≠ u) (h2 : v₂ ≠ u) (hlt : v₁.val < v₂.val) :
    count2DisjClause m u v₁ v₂ ∈ count2CNF m := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩)
  refine List.mem_flatMap.mpr ⟨v₁, List.mem_filter.mpr ⟨List.mem_finRange v₁, decide_eq_true h1⟩, ?_⟩
  refine List.mem_map.mpr ⟨v₂, List.mem_filter.mpr ⟨List.mem_finRange v₂, ?_⟩, rfl⟩
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true h2, decide_eq_true hlt⟩

private theorem count2Perm_preserves_fwd (m : Nat) (σ : FinPerm (2 * m + 1)) :
    ∀ c ∈ count2CNF m, ∃ c' ∈ count2CNF m, ClauseEquiv ((count2Perm m σ).actClause c) c' := by
  intro c hc
  dsimp only [count2CNF] at hc
  rcases List.mem_append.mp hc with htot | hdisj
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp htot
    refine ⟨count2TotClause m (σ.fwd u), count2TotClause_mem m (σ.fwd u), fun l => ?_⟩
    constructor
    · intro hl
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl₀
      have hvu : v ≠ u := of_decide_eq_true (List.mem_filter.mp hv).2
      rw [count2Perm_actLit m σ (Ne.symm hvu)]
      have hne' : σ.fwd v ≠ σ.fwd u := fun h => hvu (σ.fwd_injective h)
      exact List.mem_map.mpr ⟨σ.fwd v,
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne'⟩, rfl⟩
    · intro hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      have hwu : w ≠ σ.fwd u := of_decide_eq_true (List.mem_filter.mp hw).2
      have hne : σ.inv w ≠ u := fun h => hwu (by rw [← h, σ.right_inv])
      refine List.mem_map.mpr ⟨⟨count2Var m u (σ.inv w), true⟩,
        List.mem_map.mpr ⟨σ.inv w, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne⟩, rfl⟩,
        ?_⟩
      rw [count2Perm_actLit m σ (Ne.symm hne), σ.right_inv]
  · obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hdisj
    obtain ⟨v₁, hv₁, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp h2
    have h1u : v₁ ≠ u := of_decide_eq_true (List.mem_filter.mp hv₁).2
    have h2b := Bool.and_eq_true_iff.mp (List.mem_filter.mp hv₂).2
    have h2u : v₂ ≠ u := of_decide_eq_true h2b.1
    have h12 : v₁.val < v₂.val := of_decide_eq_true h2b.2
    have h1u' : σ.fwd v₁ ≠ σ.fwd u := fun h => h1u (σ.fwd_injective h)
    have h2u' : σ.fwd v₂ ≠ σ.fwd u := fun h => h2u (σ.fwd_injective h)
    have h12ne : σ.fwd v₁ ≠ σ.fwd v₂ := fun h => by
      have := σ.fwd_injective h; rw [this] at h12; exact Nat.lt_irrefl _ h12
    cases hcmp : decide ((σ.fwd v₁).val < (σ.fwd v₂).val) with
    | true =>
        have hlt' := of_decide_eq_true hcmp
        refine ⟨count2DisjClause m (σ.fwd u) (σ.fwd v₁) (σ.fwd v₂),
          count2DisjClause_mem h1u' h2u' hlt', fun l => ?_⟩
        simp only [count2DisjClause, SignedPerm.actClause, List.map_cons, List.map_nil,
          count2Perm_actLit m σ (Ne.symm h1u), count2Perm_actLit m σ (Ne.symm h2u)]
    | false =>
        have hge := of_decide_eq_false hcmp
        have hlt' : (σ.fwd v₂).val < (σ.fwd v₁).val := by
          have hv : (σ.fwd v₁).val ≠ (σ.fwd v₂).val := fun h => h12ne (Fin.ext h)
          omega
        refine ⟨count2DisjClause m (σ.fwd u) (σ.fwd v₂) (σ.fwd v₁),
          count2DisjClause_mem h2u' h1u' hlt', fun l => ?_⟩
        simp only [count2DisjClause, SignedPerm.actClause, List.map_cons, List.map_nil,
          count2Perm_actLit m σ (Ne.symm h1u), count2Perm_actLit m σ (Ne.symm h2u),
          List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm

/-- Every vertex permutation `σ ∈ S_{2m+1}` acts as a global CNF automorphism of `count2CNF m`. -/
theorem count2Perm_isAut (m : Nat) (σ : FinPerm (2 * m + 1)) :
    IsCNFAutomorphism (count2CNF m) (count2Perm m σ) :=
  ⟨count2Perm_preserves_fwd m σ, by
    have hinv : (count2Perm m σ).invPerm = count2Perm m σ.invPerm :=
      SignedPerm.ext (fun _ => rfl) (fun _ => rfl)
    rw [hinv]
    exact count2Perm_preserves_fwd m σ.invPerm⟩

/-- The `r`-th matching clause for `count2CNF m`:
`matchClause m r = ⋁_{m - r ≤ t < m} ¬e_{2t, 2t + 1}` (`matchClause m 0 = []`). -/
def matchClause (m r : Nat) : Clause ((2 * m + 1) * (2 * m + 1)) :=
  ((List.finRange m).filter fun t => decide (m - r ≤ t.val)).map fun t =>
    ⟨count2Var m ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩, false⟩

/-- `matchClause m 0` is the empty clause `[]`. -/
theorem matchClause_zero (m : Nat) : matchClause m 0 = [] := by
  dsimp only [matchClause]
  have hnil : (List.finRange m).filter (fun t : Fin m => decide (m - 0 ≤ t.val)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t _
    simp only [Nat.sub_zero, decide_eq_true_eq]
    exact Nat.not_le_of_lt t.isLt
  rw [hnil]; rfl

/-- Membership characterization for `matchClause m r`. -/
theorem mem_matchClause_iff {m r : Nat} {l : Lit ((2 * m + 1) * (2 * m + 1))} :
    l ∈ matchClause m r ↔
      ∃ t : Fin m, m - r ≤ t.val ∧
        l = ⟨count2Var m ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩, false⟩ := by
  dsimp only [matchClause]
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, of_decide_eq_true (List.mem_filter.mp ht).2, rfl⟩
  · rintro ⟨t, hge, rfl⟩
    exact ⟨t, List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true hge⟩, rfl⟩

/-- Under a vertex swap `swap w (2 * (m - r - 1) + 1)` where `w` avoids `{2 * (m - r - 1)}` and
all higher matched pairs `{2 * (m - r), ..., 2 * m - 1}`, `matchClause m (r + 1)` maps modulo
`ClauseEquiv` to `⟨count2Var m ⟨2 * (m - r - 1), _⟩ w, false⟩ :: matchClause m r`. -/
private theorem count2Swap_matchClause_equiv {m r : Nat} (hr : r < m)
    (w : Fin (2 * m + 1)) (hw_ne_u : w.val ≠ 2 * (m - r - 1))
    (hw_avoid : w.val < 2 * (m - r) ∨ w.val = 2 * m) :
    let u : Fin (2 * m + 1) := ⟨2 * (m - r - 1), by omega⟩
    let vPiv : Fin (2 * m + 1) := ⟨2 * (m - r - 1) + 1, by omega⟩
    ClauseEquiv ((count2Perm m (FinPerm.swap w vPiv)).actClause (matchClause m (r + 1)))
      (⟨count2Var m u w, false⟩ :: matchClause m r) := by
  intro u vPiv l
  have hu_ne_w : u ≠ w := fun h => hw_ne_u (congrArg Fin.val h).symm
  have hu_ne_piv : u ≠ vPiv := fun h => by
    have := congrArg Fin.val h; dsimp only [u, vPiv] at this; omega
  have hsw_u : (FinPerm.swap w vPiv).fwd u = u := by
    dsimp only [FinPerm.swap, swapFin]
    simp [hu_ne_w, hu_ne_piv]
  have hsw_piv : (FinPerm.swap w vPiv).fwd vPiv = w := by
    dsimp only [FinPerm.swap, swapFin]
    cases h : decide (vPiv = w) with
    | true => have heq := of_decide_eq_true h; simp [heq]
    | false => have hne := of_decide_eq_false h; simp [hne]
  constructor
  · intro hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨t, hge, rfl⟩ := mem_matchClause_iff.mp hl₀
    have hne_pair : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * t.val + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    rw [count2Perm_actLit m (FinPerm.swap w vPiv) hne_pair]
    cases hcmp : decide (t.val = m - r - 1) with
    | true =>
        have ht : t.val = m - r - 1 := of_decide_eq_true hcmp
        have ha : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) = u := Fin.ext (by dsimp only [u]; omega)
        have hb : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) = vPiv :=
          Fin.ext (by dsimp only [vPiv]; omega)
        rw [ha, hb, hsw_u, hsw_piv]
        exact List.mem_cons_self
    | false =>
        have hne_t : t.val ≠ m - r - 1 := of_decide_eq_false hcmp
        have ht_ge : m - r ≤ t.val := by omega
        have ha_ne_w : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ w := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have ha_ne_p : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ vPiv := fun h => by
          have := congrArg Fin.val h; dsimp only [vPiv] at this; omega
        have hb_ne_w : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ w := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hb_ne_p : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ vPiv := fun h => by
          have := congrArg Fin.val h; dsimp only [vPiv] at this; omega
        have hfa : (FinPerm.swap w vPiv).fwd ⟨2 * t.val, by omega⟩ = ⟨2 * t.val, by omega⟩ := by
          dsimp only [FinPerm.swap, swapFin]; simp [ha_ne_w, ha_ne_p]
        have hfb : (FinPerm.swap w vPiv).fwd ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 1, by omega⟩ := by
          dsimp only [FinPerm.swap, swapFin]; simp [hb_ne_w, hb_ne_p]
        rw [hfa, hfb]
        exact List.mem_cons_of_mem _ (mem_matchClause_iff.mpr ⟨t, ht_ge, rfl⟩)
  · intro hl
    rcases List.mem_cons.mp hl with rfl | hrest
    · let tPiv : Fin m := ⟨m - r - 1, by omega⟩
      refine List.mem_map.mpr ⟨⟨count2Var m u vPiv, false⟩,
        mem_matchClause_iff.mpr ⟨tPiv, by dsimp only [tPiv]; omega, rfl⟩, ?_⟩
      rw [count2Perm_actLit m (FinPerm.swap w vPiv) hu_ne_piv, hsw_u, hsw_piv]
    · obtain ⟨t, ht_ge, rfl⟩ := mem_matchClause_iff.mp hrest
      have hne_pair : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * t.val + 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have ha_ne_w : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ w := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have ha_ne_p : (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1)) ≠ vPiv := fun h => by
        have := congrArg Fin.val h; dsimp only [vPiv] at this; omega
      have hb_ne_w : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ w := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hb_ne_p : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ vPiv := fun h => by
        have := congrArg Fin.val h; dsimp only [vPiv] at this; omega
      refine List.mem_map.mpr ⟨⟨count2Var m ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩, false⟩,
        mem_matchClause_iff.mpr ⟨t, by omega, rfl⟩, ?_⟩
      rw [count2Perm_actLit m (FinPerm.swap w vPiv) hne_pair]
      dsimp only [FinPerm.swap, swapFin]
      simp [ha_ne_w, ha_ne_p, hb_ne_w, hb_ne_p]

/-- Helper to emit the disjointness clause `[¬e_{u, v₁}, ¬e_{u, v₂}]` regardless of the order of
`v₁` and `v₂` (using `count2DisjClause_mem` directly in whichever order `v₁ < v₂` or `v₂ < v₁`). -/
private def pushDisjAxiom {m : Nat} (b : SymResBuilder (count2CNF m))
    (u v₁ v₂ : Fin (2 * m + 1)) (h1 : v₁ ≠ u) (h2 : v₂ ≠ u) (h12 : v₁ ≠ v₂) :
    { q : SymResBuilder (count2CNF m) × Nat //
      q.1.steps.length = b.steps.length + 1 ∧
      (∀ (i : Nat) (c : Clause ((2 * m + 1) * (2 * m + 1))),
        b.clauses[i]? = some c → q.1.clauses[i]? = some c) ∧
      ∃ d, q.1.clauses[q.2]? = some d ∧
        ⟨count2Var m u v₁, false⟩ ∈ d ∧
        (∀ lt ∈ d, lt = ⟨count2Var m u v₁, false⟩ ∨ lt = ⟨count2Var m u v₂, false⟩) } := by
  cases hcmp : decide (v₁.val < v₂.val) with
  | true =>
      have hlt := of_decide_eq_true hcmp
      let cl := count2DisjClause m u v₁ v₂
      let s : SymResStep ((2 * m + 1) * (2 * m + 1)) := .axiomClause cl
      have hs : s.isValid (count2CNF m) b.clauses = true :=
        decide_eq_true (count2DisjClause_mem h1 h2 hlt)
      let r := b.push s hs
      have hr := b.push_spec s hs
      refine ⟨r, hr.1, hr.2.2.1, cl, hr.2.2.2, List.mem_cons_self, fun lt hlt_c => ?_⟩
      dsimp only [cl, count2DisjClause] at hlt_c
      rcases List.mem_cons.mp hlt_c with rfl | hrest
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hrest with rfl | hnil
        · exact Or.inr rfl
        · cases hnil
  | false =>
      have hgt : v₂.val < v₁.val := by
        have hge := of_decide_eq_false hcmp
        have hv : v₁.val ≠ v₂.val := fun h => h12 (Fin.ext h)
        omega
      let cl := count2DisjClause m u v₂ v₁
      let s : SymResStep ((2 * m + 1) * (2 * m + 1)) := .axiomClause cl
      have hs : s.isValid (count2CNF m) b.clauses = true :=
        decide_eq_true (count2DisjClause_mem h2 h1 hgt)
      let r := b.push s hs
      have hr := b.push_spec s hs
      refine ⟨r, hr.1, hr.2.2.1, cl, hr.2.2.2,
        List.mem_cons_of_mem _ List.mem_cons_self, fun lt hlt_c => ?_⟩
      dsimp only [cl, count2DisjClause] at hlt_c
      rcases List.mem_cons.mp hlt_c with rfl | hrest
      · exact Or.inr rfl
      · rcases List.mem_cons.mp hrest with rfl | hnil
        · exact Or.inl rfl
        · cases hnil

/-- Base stage for `count2CNF m`: derive `matchClause m m` in `4 * m + 2` steps from vertex `2 * m`'s
totality clause and `2 * m` disjointness axioms. -/
private theorem buildCount2Base (m : Nat) :
    ∃ (b : SymResBuilder (count2CNF m)) (idx : Nat),
      b.steps.length ≤ 4 * m + 2 ∧
      b.clauses[idx]? = some (matchClause m m) := by
  let b0 := SymResBuilder.empty (count2CNF m)
  let uTop : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
  let sTot : SymResStep ((2 * m + 1) * (2 * m + 1)) := .axiomClause (count2TotClause m uTop)
  have hsTot : sTot.isValid (count2CNF m) b0.clauses = true :=
    decide_eq_true (count2TotClause_mem m uTop)
  let rTot := b0.push sTot hsTot
  have hrTot := b0.push_spec sTot hsTot
  let nbrs : List (Fin (2 * m + 1)) := (List.finRange (2 * m + 1)).filter fun v => decide (v ≠ uTop)
  let sWk : SymResStep ((2 * m + 1) * (2 * m + 1)) :=
    .weaken rTot.2 (nbrs.map (fun v => ⟨count2Var m uTop v, true⟩) ++ matchClause m m)
  have hsWk : sWk.isValid (count2CNF m) rTot.1.clauses = true := by
    dsimp only [sWk, SymResStep.isValid]
    rw [hrTot.2.2.2, List.all_eq_true]
    intro lt hlt
    exact decide_eq_true (List.mem_append_left _ hlt)
  let rWk := rTot.1.push sWk hsWk
  have hrWk := rTot.1.push_spec sWk hsWk
  let rec loop (bCur : SymResBuilder (count2CNF m)) (idxCur : Nat)
      (rem : List (Fin (2 * m + 1))) (hrem : ∀ v ∈ rem, v.val < 2 * m)
      (hcur : bCur.clauses[idxCur]? =
        some (rem.map (fun v => ⟨count2Var m uTop v, true⟩) ++ matchClause m m)) :
      { q : SymResBuilder (count2CNF m) × Nat //
        q.1.steps.length = bCur.steps.length + 2 * rem.length ∧
        q.1.clauses[q.2]? = some (matchClause m m) } :=
    match rem with
    | [] => ⟨(bCur, idxCur), by simp, by simpa using hcur⟩
    | v :: vs =>
        have hv_lt : v.val < 2 * m := hrem v List.mem_cons_self
        let t : Fin m := ⟨v.val / 2, by omega⟩
        let mate : Fin (2 * m + 1) :=
          if v.val % 2 = 0 then ⟨2 * t.val + 1, by omega⟩ else ⟨2 * t.val, by omega⟩
        have hmate_ne_v : mate ≠ v := fun h => by
          have hv := congrArg Fin.val h
          dsimp only [mate] at hv
          cases hmod : decide (v.val % 2 = 0) with
          | true =>
              have h0 := of_decide_eq_true hmod
              simp only [h0, ↓reduceIte] at hv; dsimp only [t] at hv; omega
          | false =>
              have h1 := of_decide_eq_false hmod
              simp only [h1, ↓reduceIte] at hv; dsimp only [t] at hv; omega
        have hu_ne_v : uTop ≠ v := fun h => by
          have := congrArg Fin.val h; dsimp only [uTop] at this; omega
        have hu_ne_mate : uTop ≠ mate := fun h => by
          have hv := congrArg Fin.val h
          dsimp only [uTop, mate] at hv
          cases hmod : decide (v.val % 2 = 0) with
          | true =>
              have h0 := of_decide_eq_true hmod
              simp only [h0, ↓reduceIte] at hv; dsimp only [t] at hv; omega
          | false =>
              have h1 := of_decide_eq_false hmod
              simp only [h1, ↓reduceIte] at hv; dsimp only [t] at hv; omega
        have hpair_eq : count2Var m v mate =
            count2Var m ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩ := by
          apply Fin.ext
          dsimp only [count2Var, mate]
          cases hmod : decide (v.val % 2 = 0) with
          | true =>
              have h0 := of_decide_eq_true hmod
              simp only [h0, ↓reduceIte]
              have hv0 : v.val = 2 * t.val := by dsimp only [t]; omega
              rw [hv0]
          | false =>
              have h1 := of_decide_eq_false hmod
              simp only [h1, ↓reduceIte]
              have hv1 : v.val = 2 * t.val + 1 := by dsimp only [t]; omega
              rw [hv1, Nat.min_comm, Nat.max_comm]
        let r1 := pushDisjAxiom bCur v uTop mate hu_ne_v hmate_ne_v hu_ne_mate
        let b1 := r1.1.1
        let idxP := r1.1.2
        have hcur1 : b1.clauses[idxCur]? =
            some (⟨count2Var m uTop v, true⟩ ::
              (vs.map (fun w => ⟨count2Var m uTop w, true⟩) ++ matchClause m m)) := by
          have := r1.2.2.1 idxCur _ hcur
          simpa only [List.map_cons, List.cons_append] using this
        let nextC : Clause ((2 * m + 1) * (2 * m + 1)) :=
          vs.map (fun w => ⟨count2Var m uTop w, true⟩) ++ matchClause m m
        let sRes : SymResStep ((2 * m + 1) * (2 * m + 1)) :=
          .resolve (count2Var m uTop v) idxCur idxP nextC
        have hsRes : sRes.isValid (count2CNF m) b1.clauses = true := by
          obtain ⟨d, hd, hneg_d, hsub_d⟩ := r1.2.2.2
          dsimp only [sRes, SymResStep.isValid]
          rw [hcur1, hd, count2Var_comm m uTop v]
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨List.mem_cons_self, hneg_d⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr hmem
          · rcases hsub_d lt hlt with rfl | rfl
            · exact Or.inl rfl
            · right
              refine List.mem_append_right _ ?_
              rw [hpair_eq]
              exact mem_matchClause_iff.mpr ⟨t, by omega, rfl⟩
        let r2 := b1.push sRes hsRes
        have hr2 := b1.push_spec sRes hsRes
        have hrec := loop r2.1 r2.2 vs (fun w hw => hrem w (List.mem_cons_of_mem _ hw)) hr2.2.2.2
        ⟨hrec.1,
          by rw [hrec.2.1, hr2.1, r1.2.1]; simp only [List.length_cons]; omega,
          hrec.2.2⟩
  have hnbrs_lt : ∀ v ∈ nbrs, v.val < 2 * m := fun v hv => by
    have hne : v ≠ uTop := of_decide_eq_true (List.mem_filter.mp hv).2
    have hval : v.val ≠ 2 * m := fun h => hne (Fin.ext h)
    omega
  have hnbrs_len : nbrs.length ≤ 2 * m := by
    have hsub : nbrs ⊆ (List.finRange (2 * m)).map fun x => ⟨x.val, by omega⟩ := fun v hv => by
      have hlt := hnbrs_lt v hv
      exact List.mem_map.mpr ⟨⟨v.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩
    have hnd : nbrs.Nodup := (List.nodup_finRange _).filter _
    have hle := nodup_length_le_of_subset _ _ hnd hsub
    simpa only [List.length_map, List.length_finRange] using hle
  have hdone := loop rWk.1 rWk.2 nbrs hnbrs_lt hrWk.2.2.2
  refine ⟨hdone.1.1, hdone.1.2, ?_, hdone.2.2⟩
  rw [hdone.2.1, hrWk.1, hrTot.1]
  have h0 : b0.steps.length = 0 := rfl
  omega

/-- Inductive stage for `count2CNF m`: given `matchClause m (r + 1)` at `idxPrev` (`r < m`),
derive `matchClause m r` in at most `4 * m + 2` steps using disjointness axioms and vertex-swap
Symmetry Rule steps. -/
private theorem buildCount2Step (m r : Nat) (hr : r < m)
    (b : SymResBuilder (count2CNF m)) (idxPrev : Nat)
    (hprev : b.clauses[idxPrev]? = some (matchClause m (r + 1))) :
    ∃ (b' : SymResBuilder (count2CNF m)) (idx' : Nat),
      b'.steps.length ≤ b.steps.length + (4 * m + 2) ∧
      b'.clauses[idx']? = some (matchClause m r) := by
  let u : Fin (2 * m + 1) := ⟨2 * (m - r - 1), by omega⟩
  let vPiv : Fin (2 * m + 1) := ⟨2 * (m - r - 1) + 1, by omega⟩
  let sTot : SymResStep ((2 * m + 1) * (2 * m + 1)) := .axiomClause (count2TotClause m u)
  have hsTot : sTot.isValid (count2CNF m) b.clauses = true :=
    decide_eq_true (count2TotClause_mem m u)
  let rTot := b.push sTot hsTot
  have hrTot := b.push_spec sTot hsTot
  let nbrs : List (Fin (2 * m + 1)) := (List.finRange (2 * m + 1)).filter fun w => decide (w ≠ u)
  let sWk : SymResStep ((2 * m + 1) * (2 * m + 1)) :=
    .weaken rTot.2 (nbrs.map (fun w => ⟨count2Var m u w, true⟩) ++ matchClause m r)
  have hsWk : sWk.isValid (count2CNF m) rTot.1.clauses = true := by
    dsimp only [sWk, SymResStep.isValid]
    rw [hrTot.2.2.2, List.all_eq_true]
    intro lt hlt
    exact decide_eq_true (List.mem_append_left _ hlt)
  let rWk := rTot.1.push sWk hsWk
  have hrWk := rTot.1.push_spec sWk hsWk
  have hprevWk : rWk.1.clauses[idxPrev]? = some (matchClause m (r + 1)) :=
    hrWk.2.2.1 idxPrev _ (hrTot.2.2.1 idxPrev _ hprev)
  let rec loop (bCur : SymResBuilder (count2CNF m))
      (hprevCur : bCur.clauses[idxPrev]? = some (matchClause m (r + 1)))
      (idxCur : Nat) (rem : List (Fin (2 * m + 1))) (hrem : ∀ w ∈ rem, w ≠ u)
      (hcur : bCur.clauses[idxCur]? =
        some (rem.map (fun w => ⟨count2Var m u w, true⟩) ++ matchClause m r)) :
      { q : SymResBuilder (count2CNF m) × Nat //
        q.1.steps.length = bCur.steps.length + 2 * rem.length ∧
        q.1.clauses[q.2]? = some (matchClause m r) } :=
    match rem with
    | [] => ⟨(bCur, idxCur), by simp, by simpa using hcur⟩
    | w :: ws =>
        have hw_ne_u : w ≠ u := hrem w List.mem_cons_self
        have hw_val_ne : w.val ≠ 2 * (m - r - 1) := fun h => hw_ne_u (Fin.ext h)
        have hstep1 : { q : SymResBuilder (count2CNF m) × Nat //
            q.1.steps.length = bCur.steps.length + 1 ∧
            (∀ i c, bCur.clauses[i]? = some c → q.1.clauses[i]? = some c) ∧
            ∃ d, q.1.clauses[q.2]? = some d ∧
              ⟨count2Var m u w, false⟩ ∈ d ∧
              (∀ lt ∈ d, lt = ⟨count2Var m u w, false⟩ ∨ lt ∈ matchClause m r) } := by
          cases hcmp : decide (w.val < 2 * (m - r) ∨ w.val = 2 * m) with
          | true =>
              have havoid : w.val < 2 * (m - r) ∨ w.val = 2 * m := of_decide_eq_true hcmp
              let cl : Clause ((2 * m + 1) * (2 * m + 1)) :=
                ⟨count2Var m u w, false⟩ :: matchClause m r
              let sSym : SymResStep ((2 * m + 1) * (2 * m + 1)) :=
                .sym idxPrev (count2Perm m (FinPerm.swap w vPiv)) cl
              have hsSym : sSym.isValid (count2CNF m) bCur.clauses = true := by
                dsimp only [sSym, SymResStep.isValid]
                rw [hprevCur, Bool.and_eq_true]
                exact ⟨(isCNFAutBool_eq_true_iff _ _).mpr (count2Perm_isAut m (FinPerm.swap w vPiv)),
                  (clauseEquivBool_eq_true_iff _ _).mpr
                    (count2Swap_matchClause_equiv hr w hw_val_ne havoid)⟩
              let r1 := bCur.push sSym hsSym
              have hr1 := bCur.push_spec sSym hsSym
              refine ⟨r1, hr1.1, hr1.2.2.1, cl, hr1.2.2.2, List.mem_cons_self, fun lt hlt_c => ?_⟩
              rcases List.mem_cons.mp hlt_c with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr hrest
          | false =>
              have hnot := of_decide_eq_false hcmp
              have hw_ge : 2 * (m - r) ≤ w.val := by omega
              have hw_lt : w.val < 2 * m := by omega
              let t : Fin m := ⟨w.val / 2, by omega⟩
              have ht_ge : m - r ≤ t.val := by dsimp only [t]; omega
              let mate : Fin (2 * m + 1) :=
                if w.val % 2 = 0 then ⟨2 * t.val + 1, by omega⟩ else ⟨2 * t.val, by omega⟩
              have hmate_ne_w : mate ≠ w := fun h => by
                have hv := congrArg Fin.val h
                dsimp only [mate] at hv
                cases hmod : decide (w.val % 2 = 0) with
                | true =>
                    have h0 := of_decide_eq_true hmod
                    simp only [h0, ↓reduceIte] at hv; dsimp only [t] at hv; omega
                | false =>
                    have h1 := of_decide_eq_false hmod
                    simp only [h1, ↓reduceIte] at hv; dsimp only [t] at hv; omega
              have hu_ne_w : u ≠ w := Ne.symm hw_ne_u
              have hu_ne_mate : u ≠ mate := fun h => by
                have hv := congrArg Fin.val h
                dsimp only [u, mate] at hv
                cases hmod : decide (w.val % 2 = 0) with
                | true =>
                    have h0 := of_decide_eq_true hmod
                    simp only [h0, ↓reduceIte] at hv; dsimp only [t] at hv; omega
                | false =>
                    have h1 := of_decide_eq_false hmod
                    simp only [h1, ↓reduceIte] at hv; dsimp only [t] at hv; omega
              have hpair_eq : count2Var m w mate =
                  count2Var m ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩ := by
                apply Fin.ext
                dsimp only [count2Var, mate]
                cases hmod : decide (w.val % 2 = 0) with
                | true =>
                    have h0 := of_decide_eq_true hmod
                    simp only [h0, ↓reduceIte]
                    have hw0 : w.val = 2 * t.val := by dsimp only [t]; omega
                    rw [hw0]
                | false =>
                    have h1 := of_decide_eq_false hmod
                    simp only [h1, ↓reduceIte]
                    have hw1 : w.val = 2 * t.val + 1 := by dsimp only [t]; omega
                    rw [hw1, Nat.min_comm, Nat.max_comm]
              let r1 := pushDisjAxiom bCur w u mate hu_ne_w hmate_ne_w hu_ne_mate
              refine ⟨r1.1, r1.2.1, r1.2.2.1, ?_⟩
              obtain ⟨d, hd, hneg, hsub⟩ := r1.2.2.2
              refine ⟨d, hd, by rwa [count2Var_comm], fun lt hlt_c => ?_⟩
              rcases hsub lt hlt_c with rfl | rfl
              · left; rw [count2Var_comm]
              · right; rw [hpair_eq]; exact mem_matchClause_iff.mpr ⟨t, ht_ge, rfl⟩
        let b1 := hstep1.1.1
        let idxP := hstep1.1.2
        have hcur1 : b1.clauses[idxCur]? =
            some (⟨count2Var m u w, true⟩ ::
              (ws.map (fun w' => ⟨count2Var m u w', true⟩) ++ matchClause m r)) := by
          have := hstep1.2.2.1 idxCur _ hcur
          simpa only [List.map_cons, List.cons_append] using this
        let nextC : Clause ((2 * m + 1) * (2 * m + 1)) :=
          ws.map (fun w' => ⟨count2Var m u w', true⟩) ++ matchClause m r
        let sRes : SymResStep ((2 * m + 1) * (2 * m + 1)) :=
          .resolve (count2Var m u w) idxCur idxP nextC
        have hsRes : sRes.isValid (count2CNF m) b1.clauses = true := by
          obtain ⟨d, hd, hneg_d, hsub_d⟩ := hstep1.2.2.2
          dsimp only [sRes, SymResStep.isValid]
          rw [hcur1, hd]
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨List.mem_cons_self, hneg_d⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr hmem
          · rcases hsub_d lt hlt with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ hmem)
        let r2 := b1.push sRes hsRes
        have hr2 := b1.push_spec sRes hsRes
        have hprev2 : r2.1.clauses[idxPrev]? = some (matchClause m (r + 1)) :=
          hr2.2.2.1 idxPrev _ (hstep1.2.2.1 idxPrev _ hprevCur)
        have hrec := loop r2.1 hprev2 r2.2 ws (fun w' hw' => hrem w' (List.mem_cons_of_mem _ hw'))
          hr2.2.2.2
        ⟨hrec.1,
          by rw [hrec.2.1, hr2.1, hstep1.2.1]; simp only [List.length_cons]; omega,
          hrec.2.2⟩
  have hnbrs_ne : ∀ w ∈ nbrs, w ≠ u := fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2
  have hnbrs_len : nbrs.length ≤ 2 * m := by
    have hlt : nbrs.length < (List.finRange (2 * m + 1)).length := by
      have hnd : (List.finRange (2 * m + 1)).Nodup := List.nodup_finRange _
      have hmem : u ∈ List.finRange (2 * m + 1) := List.mem_finRange u
      have hfilt : (List.finRange (2 * m + 1)).filter (fun w => decide (w ≠ u)) = nbrs := rfl
      have hnot : u ∉ nbrs := fun hu => hnbrs_ne u hu rfl
      have hle : (u :: nbrs).length ≤ (List.finRange (2 * m + 1)).length :=
        nodup_length_le_of_subset _ _ (List.nodup_cons.mpr ⟨hnot, hnd.filter _⟩) fun x hx =>
          List.mem_finRange x
      simp only [List.length_cons] at hle
      omega
    rw [List.length_finRange] at hlt
    omega
  have hdone := loop rWk.1 hprevWk rWk.2 nbrs hnbrs_ne hrWk.2.2.2
  refine ⟨hdone.1.1, hdone.1.2, ?_, hdone.2.2⟩
  rw [hdone.2.1, hrWk.1, hrTot.1]
  omega

/-- Downward induction deriving `matchClause m 0 = []` from `matchClause m r`. -/
private theorem buildCount2Down (m : Nat) :
    ∀ (r : Nat), r ≤ m →
      ∀ (b : SymResBuilder (count2CNF m)) (idx : Nat),
        b.clauses[idx]? = some (matchClause m r) →
        ∃ (b' : SymResBuilder (count2CNF m)) (idx' : Nat),
          b'.steps.length ≤ b.steps.length + r * (4 * m + 2) ∧
          b'.clauses[idx']? = some []
  | 0, _, b, idx, hidx =>
      ⟨b, idx, by simp, by rw [matchClause_zero] at hidx; exact hidx⟩
  | r + 1, hr, b, idx, hidx => by
      obtain ⟨b1, idx1, hlen1, hcl1⟩ := buildCount2Step m r (Nat.lt_of_succ_le hr) b idx hidx
      obtain ⟨b2, idx2, hlen2, hcl2⟩ := buildCount2Down m r (Nat.le_of_succ_le hr) b1 idx1 hcl1
      refine ⟨b2, idx2, ?_, hcl2⟩
      have hmul : (r + 1) * (4 * m + 2) = r * (4 * m + 2) + (4 * m + 2) := Nat.succ_mul _ _
      omega

/-- **Krishnamurthy's `O(m^2)` `Sym-Res` Refutation of `Count_2(K_{2m+1})`
(`krishnamurthy_symRes_count2_poly_ub`):**
For every `m : Nat`, the symmetric odd-matching CNF `count2CNF m` on `K_{2m+1}` admits an explicit
`SymResProof` of size at most `8 * (m + 1) ^ 2`. -/
theorem krishnamurthy_symRes_count2_poly_ub (m : Nat) :
    ∃ π : SymResProof (count2CNF m), π.size ≤ 8 * (m + 1) ^ 2 := by
  obtain ⟨b1, idx1, h1, hcl1⟩ := buildCount2Base m
  obtain ⟨b2, idx2, h2, hcl2⟩ := buildCount2Down m m (Nat.le_refl m) b1 idx1 hcl1
  let π := b2.finish idx2 hcl2
  refine ⟨π, ?_⟩
  dsimp only [π]
  rw [SymResBuilder.finish_size]
  have htot : (m + 1) * (4 * m + 2) + 1 ≤ 8 * (m + 1) ^ 2 := by
    rw [Nat.pow_two]
    have hm1 : 4 * m + 2 ≤ 4 * (m + 1) := by omega
    have hmul : (m + 1) * (4 * m + 2) ≤ (m + 1) * (4 * (m + 1)) := Nat.mul_le_mul_left _ hm1
    have hpos : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    have h4 : (m + 1) * (4 * (m + 1)) = 4 * ((m + 1) * (m + 1)) := by ac_rfl
    omega
  rw [Nat.succ_mul] at htot
  omega

/-- **Unified Krishnamurthy Symmetric `Sym-Res` Upper-Bound Theorem (`krishnamurthy_symRes_symmetric_ub`):**
Collects the canonical group embeddings (`S_{n+1} × S_n ↪ Aut(phpCNF n)` / `Aut(bijectivePHPCNF n)`
and `S_{2m+1} ↪ Aut(count2CNF m)`) together with the `O(n^2)` `Sym-Res` refutations of `phpCNF n`,
`bijectivePHPCNF n`, and `count2CNF m`. -/
theorem krishnamurthy_symRes_symmetric_ub :
    (∀ (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n),
      IsCNFAutomorphism (phpCNF n) (phpPerm n σ τ) ∧
      IsCNFAutomorphism (bijectivePHPCNF n) (phpPerm n σ τ)) ∧
    (∀ (m : Nat) (σ : FinPerm (2 * m + 1)),
      IsCNFAutomorphism (count2CNF m) (count2Perm m σ)) ∧
    (∀ n : Nat, ∃ π : SymResProof (phpCNF n), π.size ≤ 4 * (n + 1) ^ 2) ∧
    (∀ n : Nat, ∃ π : SymResProof (bijectivePHPCNF n), π.size ≤ 4 * (n + 1) ^ 2) ∧
    (∀ m : Nat, ∃ π : SymResProof (count2CNF m), π.size ≤ 8 * (m + 1) ^ 2) :=
  ⟨fun n σ τ => ⟨phpPerm_isAut_phpCNF n σ τ, phpPerm_isAut_bijectivePHPCNF n σ τ⟩,
   count2Perm_isAut,
   krishnamurthy_symRes_php_poly_ub,
   krishnamurthy_symRes_bijectivePHP_poly_ub,
   krishnamurthy_symRes_count2_poly_ub⟩

end PNP.KrishnamurthySymRes
