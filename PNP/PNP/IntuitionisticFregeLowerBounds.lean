/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DisjunctionFreeMonotoneInterpolation
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Exponential Lower Bounds for `NM_→`, `IPC_→`, `IPC-Frege`, and `IPC-EF`

This module formalizes the Clique–Coloring implicational tautologies `Φ_{n, k}` (`cliqueColorImp`)
and establishes unconditional exponential (`2^{n^{Ω(1)}}`) proof-line and symbol-size lower bounds
across DAG-like implicational natural deduction (`NMImpDAG`), tree-like natural deduction
(`NMImpTree`), implicational Hilbert Frege (`IPCImpFrege`), full intuitionistic Frege (`IPCFrege`),
and extended intuitionistic Frege line counts (`IPCEF`).

## Main Results

1. **Purely Implicational Clique–Coloring Tautologies (`cliqueColorImp n k`):**
   - `alphaColoringImp n k`: pure `→`-formula asserting that `(q_{i, l})` fails to properly
     `(k - 1)`-color the edge complement graph of `(p_e)`.
   - `betaCliqueImp n k`: pure `→`-formula asserting that `(r_{a, i})` fails to embed a `k`-clique
     avoiding `(p'_e)`.
   - `cliqueColorImp n k`: `impSplitGoal ccUVar (ccPVar n) (ccP'Var n) (alphaColoringImp n k)
     (betaCliqueImp n k)`.

2. **Constructive `IPC_→` Provability and Kripke Validity (`1 ≤ k`):**
   - `cliqueColorImp_nmImpTree` and `cliqueColorImp_ipcImp_provable`: constructive intuitionistic
     implicational proofs of `cliqueColorImp n k` for every `n` and `1 ≤ k`, yielding
     `cliqueColorImp_kripke_valid` and `cliqueColorImp_classical_valid`.

3. **Unconditional Exponential Lower Bounds & Refutation of Polynomial-Size `NM_→` Claims:**
   - Combining `PNP.IntuitionisticFrege` disjunction-free feasible monotone interpolation with
     `PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound` (`t ≥ 2`,
     `n ≥ 256 * t^8`, `k = t^2 + 1`):
     - `nmImp_exponential_line_lower_bound` (`2^t ≤ 4 * (π.lines + 1)^3 + 4`)
     - `nmImpTree_exponential_lower_bound` (`2^t ≤ 4 * (d.lines + 1)^3 + 4`)
     - `ipcImpFrege_exponential_lower_bound` (`2^t ≤ 4 * (9 * π.lines + 1)^3 + 4`)
     - `ipcFrege_exponential_lower_bound` & `ipcEF_exponential_line_lower_bound`
     - `ipcFrege_emptyCtx_exponential_lower_bound` & `ipcEF_emptyCtx_exponential_lower_bound`
     - `no_polysize_nmImp_proofs_for_ipcImp_tautologies` (and `_ipcImpFrege`): unconditional
       kernel-checked refutation showing that NOT every intuitionistically valid `ImpForm` admits a
       polynomial-size `NMImpDAG` or `IPCImpFrege` derivation.

## Attribution & Scope

- Intuitionistic and minimal Hilbert entailment and Heyting semantics are studied without
  proof-length complexity bounds in `FormalizedFormalLogic/Foundation`; monotone circuit lower
  bounds on Clique–Coloring come from `PNP.MonotoneKWAndRazborovBarrier` (building on
  Razborov 1985 and Alon–Boppana 1987).
- Our quantitative `2^{n^{Ω(1)}}` lower bounds follow Hrubeš (*APAL* 2007 / *IPL* 2007) and
  Jeřábek (*APAL* 2009 / *BSL* 2025, `arXiv:2303.15090`).
-/

namespace PNP.IntuitionisticFrege

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier

/-!
## 1. Variable Allocation and Pure Implicational Clique–Coloring Tautologies (`Φ_{n, k}`)
-/

/-- Designated target atom `u` of the implicational split schema. -/
def ccUVar : Nat := 0

/-- Designated target atom `v` of the coloring refutation subformula `α_{n, k}`. -/
def ccVVar : Nat := 1

/-- Designated target atom `w` of the clique refutation subformula `β_{n, k}`. -/
def ccWVar : Nat := 2

/-- Primary edge variable `p_e` (`e < n * n`), allocated in `[3, 3 + n^2)`. -/
def ccPVar (n : Nat) (e : Fin (n * n)) : Nat := 3 + e.1

/-- Complementary edge variable `p'_e` (`e < n * n`), allocated in `[3 + n^2, 3 + 2 * n^2)`. -/
def ccP'Var (n : Nat) (e : Fin (n * n)) : Nat := 3 + n * n + e.1

/-- Coloring selector atom `q_{i, l}` (`i < n`, `l < k - 1`). -/
def ccQVar (n k : Nat) (i : Fin n) (l : Fin (k - 1)) : Nat :=
  3 + 2 * (n * n) + (i.1 * (k - 1) + l.1)

/-- Clique selector atom `r_{a, i}` (`a < k`, `i < n`). -/
def ccRVar (n k : Nat) (a : Fin k) (i : Fin n) : Nat :=
  3 + 2 * (n * n) + n * (k - 1) + (a.1 * n + i.1)

/-- Injectivity of `ccPVar n`. -/
theorem ccPVar_injective (n : Nat) : Function.Injective (ccPVar n) := by
  intro e₁ e₂ h
  apply Fin.ext
  dsimp only [ccPVar] at h
  omega

/-- Injectivity of `ccP'Var n`. -/
theorem ccP'Var_injective (n : Nat) : Function.Injective (ccP'Var n) := by
  intro e₁ e₂ h
  apply Fin.ext
  dsimp only [ccP'Var] at h
  omega

/-- Injectivity of `ccQVar n k` in `(i, l)`. -/
theorem ccQVar_injective {n k : Nat} {i₁ i₂ : Fin n} {l₁ l₂ : Fin (k - 1)}
    (h : ccQVar n k i₁ l₁ = ccQVar n k i₂ l₂) : i₁ = i₂ ∧ l₁ = l₂ := by
  dsimp only [ccQVar] at h
  have hmul : i₁.1 * (k - 1) + l₁.1 = i₂.1 * (k - 1) + l₂.1 := by omega
  have hi : i₁.1 = i₂.1 := by
    have h1 := congrArg (· / (k - 1)) hmul
    have hl₁ : l₁.1 < k - 1 := l₁.2
    have hl₂ : l₂.1 < k - 1 := l₂.2
    have hpos : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl₁
    rw [Nat.mul_comm i₁.1, Nat.mul_comm i₂.1, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hl₁, Nat.div_eq_of_lt hl₂] at h1
    omega
  have hl : l₁.1 = l₂.1 := by rw [hi] at hmul; omega
  exact ⟨Fin.ext hi, Fin.ext hl⟩

/-- Injectivity of `ccRVar n k` in `(a, i)`. -/
theorem ccRVar_injective {n k : Nat} {a₁ a₂ : Fin k} {i₁ i₂ : Fin n}
    (h : ccRVar n k a₁ i₁ = ccRVar n k a₂ i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  dsimp only [ccRVar] at h
  have hmul : a₁.1 * n + i₁.1 = a₂.1 * n + i₂.1 := by omega
  have ha : a₁.1 = a₂.1 := by
    have h1 := congrArg (· / n) hmul
    have hi₁ : i₁.1 < n := i₁.2
    have hi₂ : i₂.1 < n := i₂.2
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi₁
    rw [Nat.mul_comm a₁.1, Nat.mul_comm a₂.1, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂] at h1
    omega
  have hi : i₁.1 = i₂.1 := by rw [ha] at hmul; omega
  exact ⟨Fin.ext ha, Fin.ext hi⟩

private theorem ccQVar_upper {n k : Nat} (i : Fin n) (l : Fin (k - 1)) :
    i.1 * (k - 1) + l.1 < n * (k - 1) := by
  have hi : i.1 + 1 ≤ n := i.2
  have hl : l.1 < k - 1 := l.2
  calc i.1 * (k - 1) + l.1
      < i.1 * (k - 1) + (k - 1) := by omega
    _ = (i.1 + 1) * (k - 1) := by ring
    _ ≤ n * (k - 1) := Nat.mul_le_mul_right _ hi

/-- Disjointness of `ccPVar n` and `ccP'Var n`. -/
theorem ccPVar_ne_ccP'Var (n : Nat) (e₁ e₂ : Fin (n * n)) : ccPVar n e₁ ≠ ccP'Var n e₂ := by
  dsimp only [ccPVar, ccP'Var]; omega

/-- Disjointness of `ccPVar n` and `ccUVar`, `ccVVar`, `ccWVar`. -/
theorem ccPVar_gt_two (n : Nat) (e : Fin (n * n)) : 2 < ccPVar n e := by
  dsimp only [ccPVar]; omega

/-- Disjointness of `ccP'Var n` and `ccUVar`, `ccVVar`, `ccWVar`. -/
theorem ccP'Var_gt_two (n : Nat) (e : Fin (n * n)) : 2 < ccP'Var n e := by
  dsimp only [ccP'Var]; omega

/-- Every `ccQVar` strictly exceeds every `ccP'Var` and `ccPVar`. -/
theorem ccQVar_gt_p' (n k : Nat) (i : Fin n) (l : Fin (k - 1)) (e : Fin (n * n)) :
    ccP'Var n e < ccQVar n k i l := by
  dsimp only [ccP'Var, ccQVar]; omega

/-- Every `ccRVar` strictly exceeds every `ccQVar`, `ccP'Var`, and `ccPVar`. -/
theorem ccRVar_gt_q (n k : Nat) (a : Fin k) (i : Fin n) (i' : Fin n) (l' : Fin (k - 1)) :
    ccQVar n k i' l' < ccRVar n k a i := by
  have h := ccQVar_upper i' l'
  dsimp only [ccQVar, ccRVar]
  omega

/-- Every `ccRVar` strictly exceeds every `ccP'Var` and `ccPVar`. -/
theorem ccRVar_gt_p' (n k : Nat) (a : Fin k) (i : Fin n) (e : Fin (n * n)) :
    ccP'Var n e < ccRVar n k a i := by
  dsimp only [ccP'Var, ccRVar]; omega

/-- Coloring totality hypotheses `⋀_{i < n} (⋁'_{l < k-1} q_{i, l})`. -/
def colorTotHyps (n k : Nat) : List ImpForm :=
  List.ofFn (fun i : Fin n =>
    impChain (List.ofFn (fun l : Fin (k - 1) =>
      (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar))) (.var ccVVar))

/-- Coloring edge hypotheses `q_{src e, l} → q_{dst e, l} → p_e → v` for `src e ≠ dst e`. -/
def colorEdgeHyps (n k : Nat) : List ImpForm :=
  ((List.finRange (n * n)).filter (fun e => decide (edgeSrc e ≠ edgeDst e))).flatMap (fun e =>
    (List.finRange (k - 1)).map (fun l =>
      (ImpForm.var (ccQVar n k (edgeSrc e) l)).imp
        ((ImpForm.var (ccQVar n k (edgeDst e) l)).imp
          ((ImpForm.var (ccPVar n e)).imp (.var ccVVar)))))

/-- Pure implicational coloring refutation formula `α_{n, k}(p⃗, q⃗, v)`. -/
def alphaColoringImp (n k : Nat) : ImpForm :=
  impChain (colorTotHyps n k ++ colorEdgeHyps n k) (.var ccVVar)

/-- Clique totality hypotheses `⋀_{a < k} (⋁'_{i < n} r_{a, i})`. -/
def cliqueTotHyps (n k : Nat) : List ImpForm :=
  List.ofFn (fun a : Fin k =>
    impChain (List.ofFn (fun i : Fin n =>
      (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar))) (.var ccWVar))

/-- Clique injectivity hypotheses `r_{a, i} → r_{b, i} → w` for `a < b < k`, `i < n`. -/
def cliqueInjHyps (n k : Nat) : List ImpForm :=
  (List.finRange k).flatMap (fun a =>
    (List.finRange k).flatMap (fun b =>
      if a.1 < b.1 then
        (List.finRange n).map (fun i =>
          (ImpForm.var (ccRVar n k a i)).imp
            ((ImpForm.var (ccRVar n k b i)).imp (.var ccWVar)))
      else []))

/-- Clique edge hypotheses `r_{a, src e} → r_{b, dst e} → p'_e → w` for `a ≠ b`. -/
def cliqueEdgeHyps (n k : Nat) : List ImpForm :=
  (List.finRange k).flatMap (fun a =>
    (List.finRange k).flatMap (fun b =>
      if a ≠ b then
        (List.finRange (n * n)).map (fun e =>
          (ImpForm.var (ccRVar n k a (edgeSrc e))).imp
            ((ImpForm.var (ccRVar n k b (edgeDst e))).imp
              ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar))))
      else []))

/-- Pure implicational clique refutation formula `β_{n, k}(p⃗', r⃗, w)`. -/
def betaCliqueImp (n k : Nat) : ImpForm :=
  impChain (cliqueTotHyps n k ++ cliqueInjHyps n k ++ cliqueEdgeHyps n k) (.var ccWVar)

/-- Purely implicational Clique–Coloring tautology `Φ_{n, k}`. -/
def cliqueColorImp (n k : Nat) : ImpForm :=
  impSplitGoal ccUVar (ccPVar n) (ccP'Var n) (alphaColoringImp n k) (betaCliqueImp n k)

/-- Full intuitionistic Clique–Coloring disjunction target `α_{n, k} ∨ β_{n, k}`. -/
def cliqueColorIPC (n k : Nat) : IPCForm :=
  .disj (alphaColoringImp n k).toIPCForm (betaCliqueImp n k).toIPCForm

private theorem impForm_vars_impChain :
    ∀ (Δ : List ImpForm) (γ : ImpForm) (q : Nat),
      q ∈ (impChain Δ γ).vars ↔ (∃ δ ∈ Δ, q ∈ δ.vars) ∨ q ∈ γ.vars
  | [], γ, q => by simp [impChain]
  | δ :: Δ, γ, q => by
      simp only [impChain_cons, ImpForm.vars, List.mem_append, List.mem_cons]
      rw [impForm_vars_impChain Δ γ q]
      constructor
      · rintro (hq | ⟨δ', hmem, hq⟩ | hq)
        · exact Or.inl ⟨δ, Or.inl rfl, hq⟩
        · exact Or.inl ⟨δ', Or.inr hmem, hq⟩
        · exact Or.inr hq
      · rintro (⟨δ', rfl | hmem, hq⟩ | hq)
        · exact Or.inl hq
        · exact Or.inr (Or.inl ⟨δ', hmem, hq⟩)
        · exact Or.inr (Or.inr hq)

/-- Neither `ccUVar` nor any `ccP'Var n e` occurs in `alphaColoringImp n k`. -/
theorem alphaColoringImp_vars_disjoint (n k : Nat) :
    ccUVar ∉ (alphaColoringImp n k).vars ∧
    ∀ e : Fin (n * n), ccP'Var n e ∉ (alphaColoringImp n k).vars := by
  have hmem : ∀ q : Nat, q ∈ (alphaColoringImp n k).vars →
      q = ccVVar ∨ (∃ e, q = ccPVar n e) ∨ (∃ i l, q = ccQVar n k i l) := by
    intro q hq
    rw [alphaColoringImp, impForm_vars_impChain] at hq
    rcases hq with ⟨δ, hδ, hqδ⟩ | hqv
    · rcases List.mem_append.mp hδ with hT | hE
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
        rw [impForm_vars_impChain] at hqδ
        rcases hqδ with ⟨ψ, hψ, hqψ⟩ | hqv
        · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hψ
          simp only [ImpForm.vars, List.mem_append, List.mem_singleton] at hqψ
          rcases hqψ with rfl | rfl
          · exact Or.inr (Or.inr ⟨i, l, rfl⟩)
          · exact Or.inl rfl
        · simp only [ImpForm.vars, List.mem_singleton] at hqv
          exact Or.inl hqv
      · rw [colorEdgeHyps, List.mem_flatMap] at hE
        obtain ⟨e, _, hE2⟩ := hE
        rw [List.mem_map] at hE2
        obtain ⟨l, _, rfl⟩ := hE2
        simp only [ImpForm.vars, List.mem_append, List.mem_singleton] at hqδ
        rcases hqδ with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨edgeSrc e, l, rfl⟩)
        · exact Or.inr (Or.inr ⟨edgeDst e, l, rfl⟩)
        · exact Or.inr (Or.inl ⟨e, rfl⟩)
        · exact Or.inl rfl
    · simp only [ImpForm.vars, List.mem_singleton] at hqv
      exact Or.inl hqv
  refine ⟨fun h => ?_, fun e h => ?_⟩
  · rcases hmem _ h with h1 | ⟨e, h2⟩ | ⟨i, l, h3⟩
    · simp [ccUVar, ccVVar] at h1
    · exact absurd h2 (by dsimp [ccUVar, ccPVar]; omega)
    · exact absurd h3 (by dsimp [ccUVar, ccQVar]; omega)
  · rcases hmem _ h with h1 | ⟨e', h2⟩ | ⟨i, l, h3⟩
    · exact absurd h1 (by dsimp [ccP'Var, ccVVar]; omega)
    · exact ccPVar_ne_ccP'Var n e' e h2.symm
    · exact absurd h3 (by have := ccQVar_gt_p' n k i l e; omega)

/-- Neither `ccUVar` nor any `ccPVar n e` occurs in `betaCliqueImp n k`. -/
theorem betaCliqueImp_vars_disjoint (n k : Nat) :
    ccUVar ∉ (betaCliqueImp n k).vars ∧
    ∀ e : Fin (n * n), ccPVar n e ∉ (betaCliqueImp n k).vars := by
  have hmem : ∀ q : Nat, q ∈ (betaCliqueImp n k).vars →
      q = ccWVar ∨ (∃ e, q = ccP'Var n e) ∨ (∃ a i, q = ccRVar n k a i) := by
    intro q hq
    rw [betaCliqueImp, impForm_vars_impChain] at hq
    rcases hq with ⟨δ, hδ, hqδ⟩ | hqw
    · rcases List.mem_append.mp hδ with hTI | hE
      · rcases List.mem_append.mp hTI with hT | hI
        · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hT
          rw [impForm_vars_impChain] at hqδ
          rcases hqδ with ⟨ψ, hψ, hqψ⟩ | hqw
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
            simp only [ImpForm.vars, List.mem_append, List.mem_singleton] at hqψ
            rcases hqψ with rfl | rfl
            · exact Or.inr (Or.inr ⟨a, i, rfl⟩)
            · exact Or.inl rfl
          · simp only [ImpForm.vars, List.mem_singleton] at hqw
            exact Or.inl hqw
        · rw [cliqueInjHyps, List.mem_flatMap] at hI
          obtain ⟨a, _, hI2⟩ := hI
          rw [List.mem_flatMap] at hI2
          obtain ⟨b, _, hI3⟩ := hI2
          split at hI3
          · rw [List.mem_map] at hI3
            obtain ⟨i, _, rfl⟩ := hI3
            simp only [ImpForm.vars, List.mem_append, List.mem_singleton] at hqδ
            rcases hqδ with rfl | rfl | rfl
            · exact Or.inr (Or.inr ⟨a, i, rfl⟩)
            · exact Or.inr (Or.inr ⟨b, i, rfl⟩)
            · exact Or.inl rfl
          · cases hI3
      · rw [cliqueEdgeHyps, List.mem_flatMap] at hE
        obtain ⟨a, _, hE2⟩ := hE
        rw [List.mem_flatMap] at hE2
        obtain ⟨b, _, hE3⟩ := hE2
        split at hE3
        · rw [List.mem_map] at hE3
          obtain ⟨e, _, rfl⟩ := hE3
          simp only [ImpForm.vars, List.mem_append, List.mem_singleton] at hqδ
          rcases hqδ with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨a, edgeSrc e, rfl⟩)
          · exact Or.inr (Or.inr ⟨b, edgeDst e, rfl⟩)
          · exact Or.inr (Or.inl ⟨e, rfl⟩)
          · exact Or.inl rfl
        · cases hE3
    · simp only [ImpForm.vars, List.mem_singleton] at hqw
      exact Or.inl hqw
  refine ⟨fun h => ?_, fun e h => ?_⟩
  · rcases hmem _ h with h1 | ⟨e, h2⟩ | ⟨a, i, h3⟩
    · simp [ccUVar, ccWVar] at h1
    · exact absurd h2 (by dsimp [ccUVar, ccP'Var]; omega)
    · exact absurd h3 (by dsimp [ccUVar, ccRVar]; omega)
  · rcases hmem _ h with h1 | ⟨e', h2⟩ | ⟨a, i, h3⟩
    · exact absurd h1 (by dsimp [ccPVar, ccWVar]; omega)
    · exact ccPVar_ne_ccP'Var n e e' h2
    · exact absurd h3 (by
        have hlt := ccRVar_gt_p' n k a i e
        dsimp only [ccPVar, ccP'Var] at hlt ⊢
        omega)

/-!
## 2. Constructive `IPC_→` Provability and Kripke Validity of `Φ_{n, k}`
-/

private def nmImpTreeImpChainIntro :
    ∀ (Δ : List ImpForm) {Γ : List ImpForm} {γ : ImpForm},
      NMImpTree (Δ.reverse ++ Γ) γ → NMImpTree Γ (impChain Δ γ)
  | [], _, _, d => d
  | δ :: Δ, Γ, γ, d =>
      .impI δ (nmImpTreeImpChainIntro Δ
        (d.weaken (fun θ hθ => by
          rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hθ
          rcases List.mem_append.mp hθ with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2'))))

private def nmImpTreeImpChainElim :
    ∀ (Δ : List ImpForm) {Γ : List ImpForm} {γ : ImpForm},
      NMImpTree Γ (impChain Δ γ) → (∀ δ ∈ Δ, NMImpTree Γ δ) → NMImpTree Γ γ
  | [], _, _, d, _ => d
  | δ :: Δ, Γ, γ, d, hΔ =>
      nmImpTreeImpChainElim Δ
        (.impE (by simpa [impChain_cons] using d) (hΔ δ List.mem_cons_self))
        (fun θ hθ => hΔ θ (List.mem_cons_of_mem _ hθ))

private def nmImpTreeOrChainIntro {Γ : List ImpForm} {target : ImpForm} :
    ∀ {α : Type} (xs : List α) (f : α → ImpForm),
      NMImpTree Γ (impChain (xs.map (fun x => (f x).imp target)) target) →
      (∀ x ∈ xs, NMImpTree (f x :: Γ) target) →
      NMImpTree Γ target
  | _, [], _, dH, _ => dH
  | _, x :: xs, f, dH, hbr =>
      nmImpTreeOrChainIntro xs f
        (.impE dH (.impI (f x) (hbr x List.mem_cons_self)))
        (fun y hy => (hbr y (List.mem_cons_of_mem _ hy)))

private theorem findSome?_ne_none_of_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) {x : α} {y : β}, x ∈ xs → f x = some y → xs.findSome? f ≠ none
  | [], _, _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | a :: xs, x, y, hmem, hfx => by
      dsimp only [List.findSome?]
      cases ha : f a with
      | some z => intro h; cases h
      | none =>
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [ha] at hfx; cases hfx
          · exact findSome?_ne_none_of_some f xs hmem' hfx

private theorem mem_of_findSome?_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) {y : β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], _, h => by cases h
  | a :: xs, y, h => by
      dsimp only [List.findSome?] at h
      cases ha : f a with
      | some z =>
          rw [ha] at h
          obtain rfl := Option.some.inj h
          exact ⟨a, List.mem_cons_self, ha⟩
      | none =>
          rw [ha] at h
          obtain ⟨x, hx, hfx⟩ := mem_of_findSome?_some f xs h
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private def findDupPair? (xs : List Nat) : Option (Nat × Nat) :=
  (List.range xs.length).findSome? (fun a =>
    (List.range xs.length).findSome? (fun b =>
      if decide (a < b) && decide (xs.getD a 0 = xs.getD b 0) then some (a, b) else none))

private theorem findDupPair?_isSome {m : Nat} (xs : List Nat) (hlen : m < xs.length)
    (hbound : ∀ x ∈ xs, x < m) : (findDupPair? xs).isSome = true := by
  cases hfp : findDupPair? xs with
  | some _ => rfl
  | none =>
      exfalso
      have hinj_nat : ∀ a b : Nat, a < xs.length → b < xs.length →
          xs.getD a 0 = xs.getD b 0 → a = b := by
        intro a b ha hb heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hab | hba
        · have hinner :
              ((List.range xs.length).findSome? (fun b =>
                if decide (a < b) && decide (xs.getD a 0 = xs.getD b 0) then some (a, b)
                else none)) ≠ none :=
            findSome?_ne_none_of_some _ (List.range xs.length) (List.mem_range.mpr hb)
              (y := (a, b))
              (by simp only [decide_eq_true hab, decide_eq_true heq, Bool.and_self, ↓reduceIte])
          cases hs : (List.range xs.length).findSome? (fun b =>
              if decide (a < b) && decide (xs.getD a 0 = xs.getD b 0) then some (a, b)
              else none) with
          | none => exact hinner hs
          | some p =>
              exact findSome?_ne_none_of_some _ (List.range xs.length)
                (List.mem_range.mpr ha) (y := p) hs hfp
        · have hinner :
              ((List.range xs.length).findSome? (fun a =>
                if decide (b < a) && decide (xs.getD b 0 = xs.getD a 0) then some (b, a)
                else none)) ≠ none :=
            findSome?_ne_none_of_some _ (List.range xs.length) (List.mem_range.mpr ha)
              (y := (b, a))
              (by simp only [decide_eq_true hba, decide_eq_true heq.symm, Bool.and_self, ↓reduceIte])
          cases hs : (List.range xs.length).findSome? (fun a =>
              if decide (b < a) && decide (xs.getD b 0 = xs.getD a 0) then some (b, a)
              else none) with
          | none => exact hinner hs
          | some p =>
              exact findSome?_ne_none_of_some _ (List.range xs.length)
                (List.mem_range.mpr hb) (y := p) hs hfp
      let f : Fin xs.length → Fin m := fun i =>
        ⟨xs[i.1], hbound _ (List.getElem_mem i.2)⟩
      have hinj : Function.Injective f := by
        intro i j hij
        have heqv : xs[i.1] = xs[j.1] := congrArg Fin.val hij
        have hget : xs.getD i.1 0 = xs.getD j.1 0 := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem j.2] using heqv
        exact Fin.ext (hinj_nat i.1 j.1 i.2 j.2 hget)
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard
      omega

private theorem findDupPair?_spec {xs : List Nat} {a b : Nat}
    (h : findDupPair? xs = some (a, b)) :
    a < b ∧ a < xs.length ∧ b < xs.length ∧ xs.getD a 0 = xs.getD b 0 := by
  dsimp only [findDupPair?] at h
  obtain ⟨x, hx, hfx⟩ := mem_of_findSome?_some _ (List.range xs.length) h
  obtain ⟨y, hy, hfy⟩ := mem_of_findSome?_some _ (List.range xs.length) hfx
  rw [List.mem_range] at hx hy
  split at hfy
  next hcond =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hfy
    rcases hfy with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1, hx, hy, hcond.2⟩
  next => cases hfy

private def findColorConflict? (n k : Nat) (g : List Bool) (col : List (Fin (k - 1))) :
    Option (Fin (n * n) × Fin (k - 1)) :=
  (List.finRange (n * n)).findSome? (fun e =>
    if decide (edgeSrc e ≠ edgeDst e) &&
       decide ((edgeSrc e).1 < col.length) &&
       decide ((edgeDst e).1 < col.length) &&
       g.getD e.1 false then
      match col[(edgeSrc e).1]?, col[(edgeDst e).1]? with
      | some l₁, some l₂ => if l₁ = l₂ then some (e, l₁) else none
      | _, _ => none
    else none)

private theorem findColorConflict?_some {n k : Nat} {g : List Bool} {col : List (Fin (k - 1))}
    {e : Fin (n * n)} {l : Fin (k - 1)}
    (h : findColorConflict? n k g col = some (e, l)) :
    edgeSrc e ≠ edgeDst e ∧
    ∃ h1 : (edgeSrc e).1 < col.length, ∃ h2 : (edgeDst e).1 < col.length,
      g.getD e.1 false = true ∧ col[(edgeSrc e).1]'h1 = l ∧ col[(edgeDst e).1]'h2 = l := by
  dsimp only [findColorConflict?] at h
  obtain ⟨e', _, he'⟩ := mem_of_findSome?_some _ (List.finRange (n * n)) h
  split at he'
  next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hne, hs1⟩, hs2⟩, hg⟩
    rw [List.getElem?_eq_getElem hs1, List.getElem?_eq_getElem hs2] at he'
    dsimp only at he'
    by_cases hl : col[(edgeSrc e').1] = col[(edgeDst e').1]
    · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he'
      rcases he' with ⟨rfl, rfl⟩
      exact ⟨hne, hs1, hs2, hg, hl, rfl⟩
    · simp [hl] at he'
  next => cases he'

private theorem findColorConflict?_none {n k : Nat} {g : List Bool} {col : List (Fin (k - 1))}
    (hnone : findColorConflict? n k g col = none) (hlen : col.length = n)
    (e : Fin (n * n)) (hne : edgeSrc e ≠ edgeDst e)
    (hl : col[(edgeSrc e).1]'(by omega) = col[(edgeDst e).1]'(by omega)) :
    g.getD e.1 false = false := by
  by_contra hg_ne
  have hg : g.getD e.1 false = true := by
    cases hb : g.getD e.1 false <;> simp_all
  have hs1 : (edgeSrc e).1 < col.length := by rw [hlen]; exact (edgeSrc e).2
  have hs2 : (edgeDst e).1 < col.length := by rw [hlen]; exact (edgeDst e).2
  have hval :
      (if decide (edgeSrc e ≠ edgeDst e) &&
          decide ((edgeSrc e).1 < col.length) &&
          decide ((edgeDst e).1 < col.length) &&
          g.getD e.1 false then
        match col[(edgeSrc e).1]?, col[(edgeDst e).1]? with
        | some l₁, some l₂ => if l₁ = l₂ then some (e, l₁) else none
        | _, _ => none
      else none) = some (e, col[(edgeSrc e).1]'hs1) := by
    simp only [decide_eq_true hne, decide_eq_true hs1, decide_eq_true hs2, hg, Bool.and_self,
      ↓reduceIte, List.getElem?_eq_getElem hs1, List.getElem?_eq_getElem hs2]
    rw [ite_eq_left_iff.mpr (fun h => absurd hl h)]
  exact findSome?_ne_none_of_some _ (List.finRange (n * n)) (List.mem_finRange e) hval hnone

private def clqBacktrackTree (n k : Nat) (hk : 1 ≤ k) (g : List Bool)
    (col : List (Fin (k - 1))) (hcol_len : col.length = n)
    (hcol_none : findColorConflict? n k g col = none)
    (Γ : List ImpForm)
    (hP' : ∀ e : Fin (n * n), g.getD e.1 false = false → ImpForm.var (ccP'Var n e) ∈ Γ)
    (hTot : ∀ a : Fin k,
      impChain (List.ofFn (fun i : Fin n => (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar)))
        (.var ccWVar) ∈ Γ)
    (hInj : ∀ a b : Fin k, a.1 < b.1 → ∀ i : Fin n,
      (ImpForm.var (ccRVar n k a i)).imp ((ImpForm.var (ccRVar n k b i)).imp (.var ccWVar)) ∈ Γ)
    (hEdge : ∀ a b : Fin k, a ≠ b → ∀ e : Fin (n * n),
      (ImpForm.var (ccRVar n k a (edgeSrc e))).imp
        ((ImpForm.var (ccRVar n k b (edgeDst e))).imp
          ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar))) ∈ Γ) :
    ∀ (rem : Nat) (f : List (Fin n)), f.length + rem = k →
      (∀ (a : Fin k) (ha : a.1 < f.length), ImpForm.var (ccRVar n k a (f[a.1]'ha)) ∈ Γ) →
      NMImpTree Γ (.var ccWVar)
  | 0, f, hf_eq, hf_mem => by
      have hfl : f.length = k := by omega
      let xs : List Nat := f.map (fun i => (col[i.1]'(by omega)).1)
      have hxs_len : k - 1 < xs.length := by
        simp only [xs, List.length_map]; omega
      have hxs_bound : ∀ x ∈ xs, x < k - 1 := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact (col[i.1]'(by omega)).2
      have hdup_some := findDupPair?_isSome xs hxs_len hxs_bound
      match hab_eq : findDupPair? xs with
      | none =>
          exact False.elim (by rw [hab_eq] at hdup_some; cases hdup_some)
      | some ab =>
          have hab : ab.1 < ab.2 := (findDupPair?_spec hab_eq).1
          have ha_len : ab.1 < xs.length := (findDupPair?_spec hab_eq).2.1
          have hb_len : ab.2 < xs.length := (findDupPair?_spec hab_eq).2.2.1
          have hxs_eq : xs.getD ab.1 0 = xs.getD ab.2 0 := (findDupPair?_spec hab_eq).2.2.2
          have ha_f : ab.1 < f.length := by simpa only [xs, List.length_map] using ha_len
          have hb_f : ab.2 < f.length := by simpa only [xs, List.length_map] using hb_len
          have ha_k : ab.1 < k := hfl ▸ ha_f
          have hb_k : ab.2 < k := hfl ▸ hb_f
          let a : Fin k := ⟨ab.1, ha_k⟩
          let b : Fin k := ⟨ab.2, hb_k⟩
          let ia := f[a.1]'ha_f
          let ib := f[b.1]'hb_f
          have hda : NMImpTree Γ (.var (ccRVar n k a ia)) := .hyp Γ _ (hf_mem a ha_f)
          have hdb : NMImpTree Γ (.var (ccRVar n k b ib)) := .hyp Γ _ (hf_mem b hb_f)
          by_cases hiab : ia = ib
          · have hdb' : NMImpTree Γ (.var (ccRVar n k b ia)) := hiab ▸ hdb
            have hrule := NMImpTree.hyp Γ _ (hInj a b hab ia)
            exact .impE (.impE hrule hda) hdb'
          · let e := edgeVar n ia ib
            have hsrc : edgeSrc e = ia := edgeSrc_edgeVar ia ib
            have hdst : edgeDst e = ib := edgeDst_edgeVar ia ib
            have hne_e : edgeSrc e ≠ edgeDst e := by rw [hsrc, hdst]; exact hiab
            have hcol_ab : col[(edgeSrc e).1]'(by omega) = col[(edgeDst e).1]'(by omega) := by
              apply Fin.ext
              have h1 : xs.getD a.1 0 = (col[ia.1]'(by omega)).1 := by
                dsimp only [a, ia]
                simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem ha_f, Option.map_some, Option.getD_some]
              have h2 : xs.getD b.1 0 = (col[ib.1]'(by omega)).1 := by
                dsimp only [b, ib]
                simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hb_f, Option.map_some, Option.getD_some]
              have hcongr : (col[ia.1]'(by omega)).1 = (col[ib.1]'(by omega)).1 := by
                rw [← h1, ← h2]; exact hxs_eq
              simp only [hsrc, hdst, hcongr]
            have hg_false : g.getD e.1 false = false :=
              findColorConflict?_none hcol_none hcol_len e hne_e hcol_ab
            have hdp' : NMImpTree Γ (.var (ccP'Var n e)) := .hyp Γ _ (hP' e hg_false)
            have hne_fin : a ≠ b := fun h => by
              have : ab.1 = ab.2 := congrArg Fin.val h
              omega
            have hrule := NMImpTree.hyp Γ _ (hEdge a b hne_fin e)
            rw [hsrc, hdst] at hrule
            exact .impE (.impE (.impE hrule hda) hdb) hdp'
  | r + 1, f, hf_eq, hf_mem =>
      let a : Fin k := ⟨f.length, by omega⟩
      have htot_a : NMImpTree Γ
          (impChain ((List.finRange n).map (fun i => (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar)))
            (.var ccWVar)) := by
        simpa only [List.ofFn_eq_map] using NMImpTree.hyp Γ _ (hTot a)
      nmImpTreeOrChainIntro (List.finRange n) (fun i => ImpForm.var (ccRVar n k a i)) htot_a
        (fun i _ =>
          clqBacktrackTree n k hk g col hcol_len hcol_none (.var (ccRVar n k a i) :: Γ)
            (fun e he => List.mem_cons_of_mem _ (hP' e he))
            (fun x => List.mem_cons_of_mem _ (hTot x))
            (fun x y hxy j => List.mem_cons_of_mem _ (hInj x y hxy j))
            (fun x y hxy e => List.mem_cons_of_mem _ (hEdge x y hxy e))
            r (f ++ [i]) (by rw [List.length_append, List.length_singleton]; omega)
            (fun x hx => by
              let f' := f ++ [i]
              have hx' : x.1 < f'.length := hx
              change ImpForm.var (ccRVar n k x (f'[x.1]'hx')) ∈ _
              rw [List.length_append, List.length_singleton] at hx
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heqx
              · have heq : f'[x.1]'hx' = f[x.1]'hlt := List.getElem_append_left hlt
                rw [heq]
                exact List.mem_cons_of_mem _ (hf_mem x hlt)
              · have hxa : x = a := Fin.ext heqx
                have heq : f'[x.1]'hx' = i := by
                  simp [f', heqx]
                rw [heq, hxa]
                exact List.mem_cons_self))

private def searchValidCol (n k : Nat) (g : List Bool) :
    Nat → List (Fin (k - 1)) → Option (List (Fin (k - 1)))
  | 0, col =>
      match findColorConflict? n k g col with
      | none => some col
      | some _ => none
  | r + 1, col =>
      (List.finRange (k - 1)).findSome? (fun l => searchValidCol n k g r (col ++ [l]))

private theorem searchValidCol_some {n k : Nat} {g : List Bool} :
    ∀ (rem : Nat) (col res : List (Fin (k - 1))),
      searchValidCol n k g rem col = some res →
      res.length = col.length + rem ∧ findColorConflict? n k g res = none
  | 0, col, res, h => by
      dsimp only [searchValidCol] at h
      cases hc : findColorConflict? n k g col with
      | none =>
          rw [hc] at h
          obtain rfl := Option.some.inj h
          exact ⟨rfl, hc⟩
      | some _ => rw [hc] at h; cases h
  | r + 1, col, res, h => by
      dsimp only [searchValidCol] at h
      obtain ⟨l, _, hl⟩ := mem_of_findSome?_some _ (List.finRange (k - 1)) h
      obtain ⟨hlen, hnone⟩ := searchValidCol_some r (col ++ [l]) res hl
      rw [List.length_append, List.length_singleton] at hlen
      exact ⟨by omega, hnone⟩

private theorem searchValidCol_none_succ {n k : Nat} {g : List Bool} {r : Nat}
    {col : List (Fin (k - 1))} (h : searchValidCol n k g (r + 1) col = none) :
    ∀ l : Fin (k - 1), searchValidCol n k g r (col ++ [l]) = none := by
  intro l
  cases hs : searchValidCol n k g r (col ++ [l]) with
  | none => rfl
  | some res =>
      exfalso
      exact findSome?_ne_none_of_some _ (List.finRange (k - 1)) (List.mem_finRange l) hs h

private def colRefuteTree (n k : Nat) (g : List Bool)
    (Γbase : List ImpForm)
    (hPg : ∀ e : Fin (n * n), g.getD e.1 false = true → ImpForm.var (ccPVar n e) ∈ Γbase) :
    ∀ (rem : Nat) (col : List (Fin (k - 1))), col.length + rem = n →
      searchValidCol n k g rem col = none →
      ∀ (Γ : List ImpForm),
        (∀ θ ∈ Γbase, θ ∈ Γ) →
        (∀ i : Fin n,
          impChain (List.ofFn (fun l : Fin (k - 1) =>
            (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar))) (.var ccVVar) ∈ Γ) →
        (∀ e : Fin (n * n), edgeSrc e ≠ edgeDst e → ∀ l : Fin (k - 1),
          (ImpForm.var (ccQVar n k (edgeSrc e) l)).imp
            ((ImpForm.var (ccQVar n k (edgeDst e) l)).imp
              ((ImpForm.var (ccPVar n e)).imp (.var ccVVar))) ∈ Γ) →
        (∀ (i : Fin n) (hi : i.1 < col.length),
          ImpForm.var (ccQVar n k i (col[i.1]'hi)) ∈ Γ) →
        NMImpTree Γ (.var ccVVar)
  | 0, col, hlen, hnone, Γ, hsub, _, hce, hqmem =>
      match hc : findColorConflict? n k g col with
      | some (e, l) =>
          have hne : edgeSrc e ≠ edgeDst e := (findColorConflict?_some hc).1
          have hq1_mem : ImpForm.var (ccQVar n k (edgeSrc e) l) ∈ Γ := by
            obtain ⟨_, hs1, _, _, hl1, _⟩ := findColorConflict?_some hc
            have := hqmem (edgeSrc e) hs1
            rwa [hl1] at this
          have hq2_mem : ImpForm.var (ccQVar n k (edgeDst e) l) ∈ Γ := by
            obtain ⟨_, _, hs2, _, _, hl2⟩ := findColorConflict?_some hc
            have := hqmem (edgeDst e) hs2
            rwa [hl2] at this
          have hp_mem : ImpForm.var (ccPVar n e) ∈ Γ := by
            obtain ⟨_, _, _, hg_t, _, _⟩ := findColorConflict?_some hc
            exact hsub _ (hPg e hg_t)
          .impE (.impE (.impE (.hyp Γ _ (hce e hne l)) (.hyp Γ _ hq1_mem))
            (.hyp Γ _ hq2_mem)) (.hyp Γ _ hp_mem)
      | none => False.elim (by
          dsimp only [searchValidCol] at hnone
          rw [hc] at hnone
          cases hnone)
  | r + 1, col, hlen, hnone, Γ, hsub, hct, hce, hqmem =>
      let i : Fin n := ⟨col.length, by omega⟩
      have htot_i : NMImpTree Γ
          (impChain ((List.finRange (k - 1)).map (fun l =>
            (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar))) (.var ccVVar)) := by
        simpa only [List.ofFn_eq_map] using NMImpTree.hyp Γ _ (hct i)
      nmImpTreeOrChainIntro (List.finRange (k - 1))
        (fun l => ImpForm.var (ccQVar n k i l)) htot_i
        (fun l _ =>
          colRefuteTree n k g Γbase hPg r (col ++ [l])
            (by rw [List.length_append, List.length_singleton]; omega)
            (searchValidCol_none_succ hnone l)
            (.var (ccQVar n k i l) :: Γ)
            (fun θ hθ => List.mem_cons_of_mem _ (hsub θ hθ))
            (fun j => List.mem_cons_of_mem _ (hct j))
            (fun e hne l' => List.mem_cons_of_mem _ (hce e hne l'))
            (fun j hj => by
              let col' := col ++ [l]
              have hj' : j.1 < col'.length := hj
              change ImpForm.var (ccQVar n k j (col'[j.1]'hj')) ∈ _
              rw [List.length_append, List.length_singleton] at hj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heqj
              · have heq : col'[j.1]'hj' = col[j.1]'hlt := List.getElem_append_left hlt
                rw [heq]; exact List.mem_cons_of_mem _ (hqmem j hlt)
              · have hji : j = i := Fin.ext heqj
                have heq : col'[j.1]'hj' = l := by simp [col', heqj]
                rw [heq, hji]; exact List.mem_cons_self))

private def leafGraphTree (n k : Nat) (hk : 1 ≤ k) (g : List Bool)
    (Γ : List ImpForm)
    (hVtoU : ImpForm.imp (alphaColoringImp n k) (.var ccUVar) ∈ Γ)
    (hWtoU : ImpForm.imp (betaCliqueImp n k) (.var ccUVar) ∈ Γ)
    (hP : ∀ e : Fin (n * n), g.getD e.1 false = true → ImpForm.var (ccPVar n e) ∈ Γ)
    (hP' : ∀ e : Fin (n * n), g.getD e.1 false = false → ImpForm.var (ccP'Var n e) ∈ Γ) :
    NMImpTree Γ (.var ccUVar) :=
  match hcol : searchValidCol n k g n [] with
  | some col => by
      obtain ⟨hlen, hnone⟩ := searchValidCol_some n [] col hcol
      rw [List.length_nil, Nat.zero_add] at hlen
      let Γw := (cliqueTotHyps n k ++ cliqueInjHyps n k ++ cliqueEdgeHyps n k).reverse ++ Γ
      have hbeta : NMImpTree Γ (betaCliqueImp n k) := by
        apply nmImpTreeImpChainIntro
        refine clqBacktrackTree n k hk g col hlen hnone Γw ?_ ?_ ?_ ?_ k [] (by simp)
          (fun _ ha => False.elim (Nat.not_lt_zero _ ha))
        · intro e he; exact List.mem_append_right _ (hP' e he)
        · intro a
          apply List.mem_append_left; rw [List.mem_reverse]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩))
        · intro a b hab i
          apply List.mem_append_left; rw [List.mem_reverse]
          apply List.mem_append_left; apply List.mem_append_right
          rw [cliqueInjHyps, List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
          simp only [hab, ↓reduceIte, List.mem_map]
          exact ⟨i, List.mem_finRange i, rfl⟩
        · intro a b hab e
          apply List.mem_append_left; rw [List.mem_reverse]
          apply List.mem_append_right
          rw [cliqueEdgeHyps, List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
          simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_map]
          exact ⟨e, List.mem_finRange e, rfl⟩
      exact .impE (.hyp Γ _ hWtoU) hbeta
  | none => by
      let Γv := (colorTotHyps n k ++ colorEdgeHyps n k).reverse ++ Γ
      have halpha : NMImpTree Γ (alphaColoringImp n k) := by
        apply nmImpTreeImpChainIntro
        refine colRefuteTree n k g Γ hP n [] (by simp) hcol Γv
          (fun _ hθ => List.mem_append_right _ hθ) ?_ ?_
          (fun _ ha => False.elim (Nat.not_lt_zero _ ha))
        · intro i
          apply List.mem_append_left; rw [List.mem_reverse]
          exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
        · intro e hne l
          apply List.mem_append_left; rw [List.mem_reverse]
          apply List.mem_append_right
          rw [colorEdgeHyps, List.mem_flatMap]
          refine ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true hne⟩,
            List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
      exact .impE (.hyp Γ _ hVtoU) halpha

private def splitEdgesTree (n k : Nat) (hk : 1 ≤ k) :
    ∀ (rem : Nat) (g : List Bool), g.length + rem = n * n →
      ∀ (Γ : List ImpForm),
        (∀ e : Fin (n * n),
          ((ImpForm.var (ccPVar n e)).imp (.var ccUVar)).imp
            (((ImpForm.var (ccP'Var n e)).imp (.var ccUVar)).imp (.var ccUVar)) ∈ Γ) →
        (ImpForm.imp (alphaColoringImp n k) (.var ccUVar) ∈ Γ) →
        (ImpForm.imp (betaCliqueImp n k) (.var ccUVar) ∈ Γ) →
        (∀ e : Fin (n * n), e.1 < g.length →
          (if g.getD e.1 false then ImpForm.var (ccPVar n e) else ImpForm.var (ccP'Var n e)) ∈ Γ) →
        NMImpTree Γ (.var ccUVar)
  | 0, g, hg_len, Γ, _, hVtoU, hWtoU, hEdge =>
      leafGraphTree n k hk g Γ hVtoU hWtoU
        (fun e he => by
          have hmem := hEdge e (by omega)
          rw [he] at hmem
          exact hmem)
        (fun e he => by
          have hmem := hEdge e (by omega)
          rw [he] at hmem
          exact hmem)
  | r + 1, g, hg_len, Γ, hSplit, hVtoU, hWtoU, hEdge =>
      let eCur : Fin (n * n) := ⟨g.length, by omega⟩
      have hsp : NMImpTree Γ
          (((ImpForm.var (ccPVar n eCur)).imp (.var ccUVar)).imp
            (((ImpForm.var (ccP'Var n eCur)).imp (.var ccUVar)).imp (.var ccUVar))) :=
        .hyp Γ _ (hSplit eCur)
      have hBranch : ∀ b : Bool,
          NMImpTree ((if b then ImpForm.var (ccPVar n eCur)
              else ImpForm.var (ccP'Var n eCur)) :: Γ) (.var ccUVar) := fun b =>
        splitEdgesTree n k hk r (g ++ [b])
          (by rw [List.length_append, List.length_singleton]; omega)
          ((if b then ImpForm.var (ccPVar n eCur) else ImpForm.var (ccP'Var n eCur)) :: Γ)
          (fun e => List.mem_cons_of_mem _ (hSplit e))
          (List.mem_cons_of_mem _ hVtoU)
          (List.mem_cons_of_mem _ hWtoU)
          (fun e he => by
            rw [List.length_append, List.length_singleton] at he
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hlt | heq
            · have hg_e : (g ++ [b]).getD e.1 false = g.getD e.1 false := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              rw [hg_e]
              exact List.mem_cons_of_mem _ (hEdge e hlt)
            · have hg_e : (g ++ [b]).getD e.1 false = b := by
                have he1 : e.1 = g.length := heq
                simp only [he1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have he_eq : e = eCur := Fin.ext heq
              rw [hg_e, he_eq]
              exact List.mem_cons_self)
      .impE (.impE hsp (.impI (.var (ccPVar n eCur)) (hBranch true)))
        (.impI (.var (ccP'Var n eCur)) (hBranch false))

private theorem foldr_imp_eq_impChain :
    ∀ (Δ : List ImpForm) (γ : ImpForm), Δ.foldr ImpForm.imp γ = impChain Δ γ
  | [], _ => rfl
  | δ :: Δ, γ => by rw [List.foldr_cons, impChain_cons, foldr_imp_eq_impChain Δ γ]

/-- Constructive tree-like `NM_→` derivation of `cliqueColorImp n k` for every `n` and `1 ≤ k`. -/
def cliqueColorImp_nmImpTree (n k : Nat) (hk : 1 ≤ k) :
    NMImpTree [] (cliqueColorImp n k) := by
  let splitHyps : List ImpForm :=
    List.ofFn (fun e : Fin (n * n) =>
      ((ImpForm.var (ccPVar n e)).imp (.var ccUVar)).imp
        (((ImpForm.var (ccP'Var n e)).imp (.var ccUVar)).imp (.var ccUVar)))
  let allHyps : List ImpForm :=
    splitHyps ++ [(alphaColoringImp n k).imp (.var ccUVar), (betaCliqueImp n k).imp (.var ccUVar)]
  have heq : cliqueColorImp n k = impChain allHyps (.var ccUVar) := by
    dsimp only [cliqueColorImp, impSplitGoal, allHyps, splitHyps]
    rw [foldr_imp_eq_impChain, impChain_append, impChain_cons, impChain_cons, impChain_nil]
  rw [heq]
  apply nmImpTreeImpChainIntro allHyps
  let Γ0 := allHyps.reverse ++ []
  refine splitEdgesTree n k hk (n * n) [] (by simp) Γ0 ?_ ?_ ?_ (fun _ h => False.elim (Nat.not_lt_zero _ h))
  · intro e
    dsimp only [Γ0]; rw [List.append_nil, List.mem_reverse]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨e, rfl⟩)
  · dsimp only [Γ0]; rw [List.append_nil, List.mem_reverse]
    exact List.mem_append_right _ List.mem_cons_self
  · dsimp only [Γ0]; rw [List.append_nil, List.mem_reverse]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **Constructive `IPC_→` Provability of `Φ_{n, k}`:**
every Clique–Coloring implicational tautology `cliqueColorImp n k` (`1 ≤ k`) is provable in `IPC_→`. -/
theorem cliqueColorImp_ipcImp_provable (n k : Nat) (hk : 1 ≤ k) :
    Nonempty (IPCImpFrege [] (cliqueColorImp n k)) :=
  ⟨nmImpDAG_to_ipcImpFrege (nmImpTree_to_DAG (cliqueColorImp_nmImpTree n k hk))⟩

/-- **Intuitionistic Kripke Validity of `Φ_{n, k}`:**
`cliqueColorImp n k` (`1 ≤ k`) is valid across all intuitionistic Kripke models. -/
theorem cliqueColorImp_kripke_valid (n k : Nat) (hk : 1 ≤ k) :
    kripkeValidImp (cliqueColorImp n k) := by
  obtain ⟨π⟩ := cliqueColorImp_ipcImp_provable n k hk
  exact fun M w => ipcImpFrege_sound π M w (fun _ h => False.elim (List.not_mem_nil h))

/-- **Classical Tautology Validity of `Φ_{n, k}`:**
`cliqueColorImp n k` (`1 ≤ k`) evaluates to `true` under every Boolean assignment. -/
theorem cliqueColorImp_classical_valid (n k : Nat) (hk : 1 ≤ k) (ρ : Nat → Bool) :
    (cliqueColorImp n k).eval ρ = true :=
  classical_valid_of_kripkeValidImp (cliqueColorImp_kripke_valid n k hk) ρ

/-!
## 3. Classical Promise Evaluation and Monotone Circuit Separation
-/

private theorem impForm_eval_impChain_true_of_false_hyp {ρ : Nat → Bool} {γ : ImpForm} :
    ∀ {Δ : List ImpForm}, (∃ δ ∈ Δ, δ.eval ρ = false) → (impChain Δ γ).eval ρ = true
  | [], ⟨_, h, _⟩ => by cases h
  | d :: ds, ⟨δ, hmem, hf⟩ => by
      rw [impChain_cons, ImpForm.eval]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [hf]; simp
      · rw [impForm_eval_impChain_true_of_false_hyp ⟨δ, hrest, hf⟩]; simp

private theorem impForm_eval_impChain_false_of_hyps_true {ρ : Nat → Bool} {γ : ImpForm}
    (hγ : γ.eval ρ = false) :
    ∀ {Δ : List ImpForm}, (∀ δ ∈ Δ, δ.eval ρ = true) → (impChain Δ γ).eval ρ = false
  | [], _ => hγ
  | d :: ds, hΔ => by
      rw [impChain_cons, ImpForm.eval, hΔ d List.mem_cons_self,
        impForm_eval_impChain_false_of_hyps_true hγ (fun θ hθ => hΔ θ (List.mem_cons_of_mem _ hθ))]
      rfl

private def coloringVal (n k : Nat) (col : Fin n → Fin (k - 1)) : Nat → Bool := fun q =>
  if _ : q < 3 then false
  else if _ : q < 3 + n * n then coloringAssign col ⟨q - 3, by omega⟩
  else if _ : q < 3 + 2 * (n * n) then false
  else if _ : q < 3 + 2 * (n * n) + n * (k - 1) then
    let idx := q - (3 + 2 * (n * n))
    if hk1 : 0 < k - 1 then
      if hi : idx / (k - 1) < n then
        decide (col ⟨idx / (k - 1), hi⟩ = ⟨idx % (k - 1), Nat.mod_lt idx hk1⟩)
      else false
    else false
  else false

private theorem coloringVal_p {n k : Nat} (col : Fin n → Fin (k - 1)) (e : Fin (n * n)) :
    coloringVal n k col (ccPVar n e) = coloringAssign col e := by
  have he := e.2
  dsimp only [coloringVal, ccPVar]
  split
  · omega
  · split
    · simp only [Nat.add_sub_cancel_left, Fin.eta]
    · omega

private theorem coloringVal_v (n k : Nat) (col : Fin n → Fin (k - 1)) :
    coloringVal n k col ccVVar = false := by
  dsimp only [coloringVal, ccVVar]
  split
  · rfl
  · omega

private theorem coloringVal_q {n k : Nat} (col : Fin n → Fin (k - 1))
    (i : Fin n) (l : Fin (k - 1)) :
    coloringVal n k col (ccQVar n k i l) = decide (col i = l) := by
  have hk1 : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) l.2
  have hup := ccQVar_upper i l
  dsimp only [coloringVal, ccQVar]
  split_ifs with h1 h2 h3 h4 hi
  · omega
  · omega
  · omega
  · have hsub : 3 + 2 * (n * n) + (i.1 * (k - 1) + l.1) - (3 + 2 * (n * n)) =
        i.1 * (k - 1) + l.1 := by omega
    have hdiv : (i.1 * (k - 1) + l.1) / (k - 1) = i.1 := by
      rw [Nat.mul_comm i.1 (k - 1), Nat.mul_add_div hk1, Nat.div_eq_of_lt l.2]; omega
    have hmod : (i.1 * (k - 1) + l.1) % (k - 1) = l.1 := by
      rw [Nat.mul_comm i.1 (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
    have hi_fin :
        (⟨(3 + 2 * (n * n) + (i.1 * (k - 1) + l.1) - (3 + 2 * (n * n))) / (k - 1),
          hi⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; rw [hsub, hdiv])
    have hl_fin :
        (⟨(3 + 2 * (n * n) + (i.1 * (k - 1) + l.1) - (3 + 2 * (n * n))) % (k - 1),
          Nat.mod_lt _ hk1⟩ : Fin (k - 1)) = l :=
      Fin.ext (by dsimp only; rw [hsub, hmod])
    rw [hi_fin, hl_fin]
  · have hsub : 3 + 2 * (n * n) + (i.1 * (k - 1) + l.1) - (3 + 2 * (n * n)) =
        i.1 * (k - 1) + l.1 := by omega
    have hdiv : (i.1 * (k - 1) + l.1) / (k - 1) = i.1 := by
      rw [Nat.mul_comm i.1 (k - 1), Nat.mul_add_div hk1, Nat.div_eq_of_lt l.2]; omega
    exfalso; apply hi; rw [hsub, hdiv]; exact i.2
  · omega

/-- For every `(k - 1)`-coloring `col`, `alphaColoringImp n k` evaluates to `false` under `coloringVal`. -/
theorem alphaColoringImp_coloringAssign_false (n k : Nat) (_hk : 1 ≤ k)
    (col : Fin n → Fin (k - 1)) :
    (alphaColoringImp n k).eval (coloringVal n k col) = false := by
  apply impForm_eval_impChain_false_of_hyps_true
    (show (ImpForm.var ccVVar).eval (coloringVal n k col) = false from coloringVal_v n k col)
  intro δ hδ
  rcases List.mem_append.mp hδ with hT | hE
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    apply impForm_eval_impChain_true_of_false_hyp
    refine ⟨(ImpForm.var (ccQVar n k i (col i))).imp (.var ccVVar),
      List.mem_ofFn.mpr ⟨col i, rfl⟩, ?_⟩
    simp [ImpForm.eval, coloringVal_q, coloringVal_v]
  · rw [colorEdgeHyps, List.mem_flatMap] at hE
    obtain ⟨e, _, hE2⟩ := hE
    rw [List.mem_map] at hE2
    obtain ⟨l, _, rfl⟩ := hE2
    simp only [ImpForm.eval, coloringVal_q, coloringVal_p, coloringVal_v]
    by_cases h1 : col (edgeSrc e) = l
    · by_cases h2 : col (edgeDst e) = l
      · have hcol_eq : col (edgeSrc e) = col (edgeDst e) := h1.trans h2.symm
        have hfalse : coloringAssign col e = false := by
          simp [coloringAssign, hcol_eq]
        simp [h1, h2, hfalse]
      · simp [h1, h2]
    · simp [h1]

private noncomputable def cliqueVal {n k : Nat} (S : Finset (Fin n)) (hS : S.card = k) :
    Nat → Bool :=
  let enumS := (S.equivFinOfCardEq hS).symm
  fun q =>
    if _ : q < 3 + n * n then false
    else if _ : q < 3 + 2 * (n * n) then !(cliqueAssign S ⟨q - (3 + n * n), by omega⟩)
    else if _ : q < 3 + 2 * (n * n) + n * (k - 1) then false
    else if _ : q < 3 + 2 * (n * n) + n * (k - 1) + k * n then
      let idx := q - (3 + 2 * (n * n) + n * (k - 1))
      if hn : 0 < n then
        if ha : idx / n < k then
          decide ((enumS ⟨idx / n, ha⟩).1 = ⟨idx % n, Nat.mod_lt idx hn⟩)
        else false
      else false
    else false

private theorem cliqueVal_p' {n k : Nat} (S : Finset (Fin n)) (hS : S.card = k)
    (e : Fin (n * n)) :
    cliqueVal S hS (ccP'Var n e) = !(cliqueAssign S e) := by
  have he := e.2
  dsimp only [cliqueVal, ccP'Var]
  split
  · omega
  · split
    · simp only [Nat.add_sub_cancel_left, Fin.eta]
    · omega

private theorem cliqueVal_w {n k : Nat} (S : Finset (Fin n)) (hS : S.card = k) :
    cliqueVal S hS ccWVar = false := by
  dsimp only [cliqueVal, ccWVar]
  split
  · rfl
  · omega

private theorem cliqueVal_r {n k : Nat} (S : Finset (Fin n)) (hS : S.card = k)
    (a : Fin k) (i : Fin n) :
    cliqueVal S hS (ccRVar n k a i) = decide (((S.equivFinOfCardEq hS).symm a).1 = i) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hup : a.1 * n + i.1 < k * n := by
    calc a.1 * n + i.1 < a.1 * n + n := by omega
      _ = (a.1 + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right _ a.2
  dsimp only [cliqueVal, ccRVar]
  split_ifs with h1 h2 h3 h4 ha
  · omega
  · omega
  · omega
  · have hsub : 3 + 2 * (n * n) + n * (k - 1) + (a.1 * n + i.1) -
        (3 + 2 * (n * n) + n * (k - 1)) = a.1 * n + i.1 := by omega
    have hdiv : (a.1 * n + i.1) / n = a.1 := by
      rw [Nat.mul_comm a.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2]; omega
    have hmod : (a.1 * n + i.1) % n = i.1 := by
      rw [Nat.mul_comm a.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have ha_fin :
        (⟨(3 + 2 * (n * n) + n * (k - 1) + (a.1 * n + i.1) -
            (3 + 2 * (n * n) + n * (k - 1))) / n, ha⟩ : Fin k) = a :=
      Fin.ext (by dsimp only; rw [hsub, hdiv])
    have hi_fin :
        (⟨(3 + 2 * (n * n) + n * (k - 1) + (a.1 * n + i.1) -
            (3 + 2 * (n * n) + n * (k - 1))) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; rw [hsub, hmod])
    rw [ha_fin, hi_fin]
  · have hsub : 3 + 2 * (n * n) + n * (k - 1) + (a.1 * n + i.1) -
        (3 + 2 * (n * n) + n * (k - 1)) = a.1 * n + i.1 := by omega
    have hdiv : (a.1 * n + i.1) / n = a.1 := by
      rw [Nat.mul_comm a.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2]; omega
    exfalso; apply ha; rw [hsub, hdiv]; exact a.2
  · omega

/-- For every `k`-subset `S`, `betaCliqueImp n k` evaluates to `false` under `cliqueVal S hS`. -/
theorem betaCliqueImp_cliqueAssign_false (n k : Nat) (S : Finset (Fin n)) (hS : S.card = k) :
    (betaCliqueImp n k).eval (cliqueVal S hS) = false := by
  let enumS := (S.equivFinOfCardEq hS).symm
  have hr : ∀ a i, cliqueVal S hS (ccRVar n k a i) = decide ((enumS a).1 = i) :=
    cliqueVal_r S hS
  apply impForm_eval_impChain_false_of_hyps_true
    (show (ImpForm.var ccWVar).eval (cliqueVal S hS) = false from cliqueVal_w S hS)
  intro δ hδ
  rcases List.mem_append.mp hδ with hTI | hE
  · rcases List.mem_append.mp hTI with hT | hI
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hT
      apply impForm_eval_impChain_true_of_false_hyp
      refine ⟨(ImpForm.var (ccRVar n k a (enumS a).1)).imp (.var ccWVar),
        List.mem_ofFn.mpr ⟨(enumS a).1, rfl⟩, ?_⟩
      simp [ImpForm.eval, hr, cliqueVal_w]
    · rw [cliqueInjHyps, List.mem_flatMap] at hI
      obtain ⟨a, _, hI2⟩ := hI
      rw [List.mem_flatMap] at hI2
      obtain ⟨b, _, hI3⟩ := hI2
      split at hI3
      · rename_i hab
        rw [List.mem_map] at hI3
        obtain ⟨i, _, rfl⟩ := hI3
        simp only [ImpForm.eval, hr, cliqueVal_w]
        by_cases ha : (enumS a).1 = i
        · have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hne_vals : (enumS a).1 ≠ (enumS b).1 := fun h =>
            hne_ab (enumS.injective (Subtype.ext h))
          have hb : (enumS b).1 ≠ i := fun h => hne_vals (ha.trans h.symm)
          simp [ha, hb]
        · simp [ha]
      · cases hI3
  · rw [cliqueEdgeHyps, List.mem_flatMap] at hE
    obtain ⟨a, _, hE2⟩ := hE
    rw [List.mem_flatMap] at hE2
    obtain ⟨b, _, hE3⟩ := hE2
    split at hE3
    · rename_i hab
      rw [List.mem_map] at hE3
      obtain ⟨e, _, rfl⟩ := hE3
      simp only [ImpForm.eval, hr, cliqueVal_p', cliqueVal_w]
      by_cases h1 : (enumS a).1 = edgeSrc e
      · by_cases h2 : (enumS b).1 = edgeDst e
        · have hs1 : edgeSrc e ∈ S := by rw [← h1]; exact (enumS a).2
          have hs2 : edgeDst e ∈ S := by rw [← h2]; exact (enumS b).2
          have hne_sd : edgeSrc e ≠ edgeDst e := by
            rw [← h1, ← h2]
            intro h
            exact hab (enumS.injective (Subtype.ext h))
          have hclq : cliqueAssign S e = true := by
            simp [cliqueAssign, hs1, hs2, hne_sd]
          simp [h1, h2, hclq]
        · simp [h1, h2]
      · simp [h1]
    · cases hE3

/-- Any `MonotoneCircuit (n * n)` interpolating `(alphaColoringImp n k)` vs `(betaCliqueImp n k)`
separates `k`-cliques from `(k - 1)`-colorings. -/
theorem separatesCliqueColoring_of_interpolator {n k : Nat} (hk : 1 ≤ k)
    (C : MonotoneCircuit (n * n))
    (h0 : ∀ (a : Assignment (n * n)) (v : Nat → Bool),
      (∀ e : Fin (n * n), v (ccPVar n e) = a e) →
      (alphaColoringImp n k).eval v = false → C.eval a = false)
    (h1 : ∀ (a : Assignment (n * n)) (v : Nat → Bool),
      (∀ e : Fin (n * n), v (ccP'Var n e) = !(a e)) →
      (betaCliqueImp n k).eval v = false → C.eval a = true) :
    SeparatesCliqueColoring n k C :=
  ⟨fun S hS => h1 (cliqueAssign S) (cliqueVal S hS) (cliqueVal_p' S hS)
      (betaCliqueImp_cliqueAssign_false n k S hS),
   fun col => h0 (coloringAssign col) (coloringVal n k col) (coloringVal_p col)
      (alphaColoringImp_coloringAssign_false n k hk col)⟩

/-!
## 4. Unconditional `2^{n^{Ω(1)}}` Lower Bounds (`NM_→`, `NM_→*`, `IPC_→`, `IPC-Frege`, `IPC-EF`)
-/

private theorem ccUVar_ne_p (n : Nat) (e : Fin (n * n)) : ccPVar n e ≠ ccUVar := by
  dsimp only [ccPVar, ccUVar]; omega

private theorem ccUVar_ne_p' (n : Nat) (e : Fin (n * n)) : ccP'Var n e ≠ ccUVar := by
  dsimp only [ccP'Var, ccUVar]; omega

/-- **Unconditional Exponential Line Lower Bound for `NM_→` (`NMImpDAG`):**
for `t ≥ 2`, `n ≥ 256 * t^8`, and `k = t^2 + 1`, every `NMImpDAG [] (cliqueColorImp n k)` proof
satisfies `2^t ≤ 4 * (π.lines + 1)^3 + 4`. -/
theorem nmImp_exponential_line_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : NMImpDAG [] (cliqueColorImp n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (π.lines + 1) ^ 3 + 4 := by
  have hk : 1 ≤ t ^ 2 + 1 := by omega
  have ha := alphaColoringImp_vars_disjoint n (t ^ 2 + 1)
  have hb := betaCliqueImp_vars_disjoint n (t ^ 2 + 1)
  obtain ⟨C, _, hsz, h0, h1⟩ := nmImp_monotone_interpolation ccUVar (ccPVar n) (ccP'Var n)
    (ccPVar_injective n) (ccPVar_ne_ccP'Var n) (ccUVar_ne_p n) (ccUVar_ne_p' n)
    (alphaColoringImp n (t ^ 2 + 1)) (betaCliqueImp n (t ^ 2 + 1))
    ha.1 hb.1 ha.2 hb.2 π
  exact Nat.le_trans (razborov_alon_boppana_exp_bound ht hn
    (separatesCliqueColoring_of_interpolator hk C h0 h1)) hsz

/-- **Unconditional Exponential Lower Bound for `NM_→` Symbol Size.** -/
theorem nmImp_exponential_symbolSize_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : NMImpDAG [] (cliqueColorImp n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (π.symbolSize + 1) ^ 3 + 4 := by
  have h1 := nmImp_exponential_line_lower_bound ht hn π
  have h2 := π.lines_le_symbolSize
  exact Nat.le_trans h1 (by gcongr)

/-- **Unconditional Exponential Lower Bound for Tree-Like `NM_→*` (`NMImpTree`).** -/
theorem nmImpTree_exponential_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (d : NMImpTree [] (cliqueColorImp n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (d.lines + 1) ^ 3 + 4 := by
  have h := nmImp_exponential_line_lower_bound ht hn (nmImpTree_to_DAG d)
  have hle := nmImpTree_to_DAG_lines_le d
  exact Nat.le_trans h (by gcongr)

/-- **Unconditional Exponential Lower Bound for `IPC_→` (`IPCImpFrege`):**
for `t ≥ 2`, `n ≥ 256 * t^8`, and `k = t^2 + 1`, every `IPCImpFrege [] (cliqueColorImp n k)` proof
satisfies `2^t ≤ 4 * (9 * π.lines + 1)^3 + 4`. -/
theorem ipcImpFrege_exponential_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IPCImpFrege [] (cliqueColorImp n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (9 * π.lines + 1) ^ 3 + 4 :=
  Nat.le_trans (nmImp_exponential_line_lower_bound ht hn (ipcImpFrege_to_nmImpDAG π)) (by
    have hle := ipcImpFrege_to_nmImpDAG_lines_le π; gcongr)

private theorem imp_toIPC_vars :
    ∀ φ : ImpForm, ∀ q : Nat, q ∈ φ.toIPCForm.vars ↔ q ∈ φ.vars
  | .var _, _ => Iff.rfl
  | .imp α β, q => by
      simp only [ImpForm.toIPCForm, IPCForm.vars, ImpForm.vars, List.mem_append]
      exact or_congr (imp_toIPC_vars α q) (imp_toIPC_vars β q)

/-- **Unconditional Exponential Lower Bound for `IPC-Frege` on Clique–Coloring Split Sequents:**
every `IPCFrege (ipcSplitHyps (ccPVar n) (ccP'Var n)) (cliqueColorIPC n (t^2 + 1))` proof
satisfies `2^t ≤ 4 * (11 * π.lines + 1)^3 + 4`. -/
theorem ipcFrege_exponential_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IPCFrege (ipcSplitHyps (ccPVar n) (ccP'Var n)) (cliqueColorIPC n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (11 * π.lines + 1) ^ 3 + 4 := by
  have hk : 1 ≤ t ^ 2 + 1 := by omega
  have ha := alphaColoringImp_vars_disjoint n (t ^ 2 + 1)
  have hb := betaCliqueImp_vars_disjoint n (t ^ 2 + 1)
  have ha_ipc : ∀ e, ccP'Var n e ∉ (alphaColoringImp n (t ^ 2 + 1)).toIPCForm.vars := fun e hm =>
    ha.2 e ((imp_toIPC_vars _ _).mp hm)
  have hb_ipc : ∀ e, ccPVar n e ∉ (betaCliqueImp n (t ^ 2 + 1)).toIPCForm.vars := fun e hm =>
    hb.2 e ((imp_toIPC_vars _ _).mp hm)
  obtain ⟨C, _, hsz, h0, h1⟩ := ipcFrege_monotone_interpolation (ccPVar n) (ccP'Var n)
    (ccPVar_injective n) (ccPVar_ne_ccP'Var n)
    (alphaColoringImp n (t ^ 2 + 1)).toIPCForm (betaCliqueImp n (t ^ 2 + 1)).toIPCForm
    ha_ipc hb_ipc π
  refine Nat.le_trans (razborov_alon_boppana_exp_bound ht hn
    (separatesCliqueColoring_of_interpolator hk C
      (fun a v hv hev => h0 a v hv ((ImpForm.eval_toIPCForm _ _).symm ▸ hev))
      (fun a v hv hev => h1 a v hv ((ImpForm.eval_toIPCForm _ _).symm ▸ hev)))) hsz

/-- **Unconditional Exponential Line Lower Bound for `IPC-EF` (`IPCEF`):**
every `IPCEF (ipcSplitHyps (ccPVar n) (ccP'Var n)) (cliqueColorIPC n (t^2 + 1))` proof
satisfies `2^t ≤ 4 * (55 * π.lines + 1)^3 + 4`. -/
theorem ipcEF_exponential_line_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IPCEF (ipcSplitHyps (ccPVar n) (ccP'Var n)) (cliqueColorIPC n (t ^ 2 + 1))) :
    2 ^ t ≤ 4 * (55 * π.lines + 1) ^ 3 + 4 := by
  have h1 := ipcFrege_exponential_lower_bound ht hn (ipcEF_to_ipcFrege π)
  have h2 := ipcEF_to_ipcFrege_lines_le π
  have h3 : 11 * (ipcEF_to_ipcFrege π).lines ≤ 55 * π.lines := by omega
  exact Nat.le_trans h1 (by gcongr)

private theorem nmIPCStepsValid_cons_eq (prev : List NMIPCNode) (s : NMIPCStep)
    (ss : List NMIPCStep) :
    nmIPCStepsValid prev (s :: ss) = (s.isValid prev && nmIPCStepsValid (prev ++ [s.node prev]) ss) :=
  rfl

private def disjSplitSteps (p p' : Nat) (D : IPCForm) (base : Nat) : List NMIPCStep :=
  [ .leaf (.disj (.var p) (.var p')),
    .leaf (.imp (.var p) D),
    .leaf (.var p),
    .impE (base + 1) (base + 2),
    .leaf (.imp (.var p') D),
    .leaf (.var p'),
    .impE (base + 4) (base + 5),
    .disjE base (base + 3) (.var p) (base + 6) (.var p'),
    .impI (base + 7) (.imp (.var p') D),
    .impI (base + 8) (.imp (.var p) D) ]

private theorem disjSplitSteps_spec {p p' : Nat} (hne : p ≠ p') (D : IPCForm)
    (p0 : List NMIPCNode) :
    nmIPCStepsValid p0 (disjSplitSteps p p' D p0.length) = true ∧
    (nmIPCRun p0 (disjSplitSteps p p' D p0.length)).length = p0.length + 10 ∧
    (nmIPCRun p0 (disjSplitSteps p p' D p0.length)).getD (p0.length + 9) (.bot, []) =
      (.imp (.imp (.var p) D) (.imp (.imp (.var p') D) D), [.disj (.var p) (.var p')]) := by
  let b := p0.length
  let sp := IPCForm.disj (.var p) (.var p')
  let pD := IPCForm.imp (.var p) D
  let p'D := IPCForm.imp (.var p') D
  let n0 : NMIPCNode := (sp, [sp])
  let n1 : NMIPCNode := (pD, [pD])
  let n2 : NMIPCNode := (.var p, [.var p])
  let n3 : NMIPCNode := (D, [pD, .var p])
  let n4 : NMIPCNode := (p'D, [p'D])
  let n5 : NMIPCNode := (.var p', [.var p'])
  let n6 : NMIPCNode := (D, [p'D, .var p'])
  let n7 : NMIPCNode := (D, [sp, pD, p'D])
  let n8 : NMIPCNode := (.imp p'D D, [sp, pD])
  let n9 : NMIPCNode := (.imp pD (.imp p'D D), [sp])
  let p1 := p0 ++ [n0]
  let p2 := p1 ++ [n1]
  let p3 := p2 ++ [n2]
  let p4 := p3 ++ [n3]
  let p5 := p4 ++ [n4]
  let p6 := p5 ++ [n5]
  let p7 := p6 ++ [n6]
  let p8 := p7 ++ [n7]
  let p9 := p8 ++ [n8]
  let p10 := p9 ++ [n9]
  have hp1 : p1.length = b + 1 := by simp [p1, b]
  have hp2 : p2.length = b + 2 := by simp [p2, hp1]
  have hp3 : p3.length = b + 3 := by simp [p3, hp2]
  have hp4 : p4.length = b + 4 := by simp [p4, hp3]
  have hp5 : p5.length = b + 5 := by simp [p5, hp4]
  have hp6 : p6.length = b + 6 := by simp [p6, hp5]
  have hp7 : p7.length = b + 7 := by simp [p7, hp6]
  have hp8 : p8.length = b + 8 := by simp [p8, hp7]
  have hp9 : p9.length = b + 9 := by simp [p9, hp8]
  have hg1 : p3.getD (b + 1) (.bot, []) = n1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp2 ▸ Nat.lt_succ_self _),
      List.getElem?_append_right (hp1 ▸ Nat.le_refl _)]
    simp [hp1, n1, pD]
  have hg2 : p3.getD (b + 2) (.bot, []) = n2 := by
    simp [p3, List.getD_eq_getElem?_getD, hp2, n2]
  have hv3 : (NMIPCStep.impE (b + 1) (b + 2)).isValid p3 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hp3, hg1, hg2]; simp [n1, n2, pD]
  have hnd3 : NMIPCStep.node p3 (.impE (b + 1) (b + 2)) = n3 := by
    dsimp only [NMIPCStep.node]; rw [hg1, hg2]; rfl
  have hg4 : p6.getD (b + 4) (.bot, []) = n4 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp5 ▸ Nat.lt_succ_self _),
      List.getElem?_append_right (hp4 ▸ Nat.le_refl _)]
    simp [hp4, n4, p'D]
  have hg5 : p6.getD (b + 5) (.bot, []) = n5 := by
    simp [p6, List.getD_eq_getElem?_getD, hp5, n5]
  have hv6 : (NMIPCStep.impE (b + 4) (b + 5)).isValid p6 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hp6, hg4, hg5]; simp [n4, n5, p'D]
  have hnd6 : NMIPCStep.node p6 (.impE (b + 4) (b + 5)) = n6 := by
    dsimp only [NMIPCStep.node]; rw [hg4, hg5]; rfl
  have hg7_0 : p7.getD b (.bot, []) = n0 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hp6 ▸ by omega),
      List.getElem?_append_left (hp5 ▸ by omega),
      List.getElem?_append_left (hp4 ▸ by omega),
      List.getElem?_append_left (hp3 ▸ by omega),
      List.getElem?_append_left (hp2 ▸ by omega),
      List.getElem?_append_left (hp1 ▸ by omega),
      List.getElem?_append_right (Nat.le_refl b)]
    simp [b, n0, sp]
  have hg7_3 : p7.getD (b + 3) (.bot, []) = n3 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hp6 ▸ by omega),
      List.getElem?_append_left (hp5 ▸ by omega),
      List.getElem?_append_left (hp4 ▸ by omega),
      List.getElem?_append_right (hp3 ▸ Nat.le_refl _)]
    simp [hp3, n3]
  have hg7_6 : p7.getD (b + 6) (.bot, []) = n6 := by
    simp [p7, List.getD_eq_getElem?_getD, hp6, n6]
  have hv7 : (NMIPCStep.disjE b (b + 3) (.var p) (b + 6) (.var p')).isValid p7 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hp7, hg7_0, hg7_3, hg7_6]; simp [n0, n3, n6, sp]
  have hnd7 : NMIPCStep.node p7 (.disjE b (b + 3) (.var p) (b + 6) (.var p')) = n7 := by
    dsimp only [NMIPCStep.node]; rw [hg7_0, hg7_3, hg7_6]
    dsimp only [n0, n3, n6, n7]
    have hne1 : (.imp (.var p) D : IPCForm) ≠ .var p := by intro h; cases h
    have hne2 : (.imp (.var p') D : IPCForm) ≠ .var p' := by intro h; cases h
    simp [sp, pD, p'D, hne1, hne2]
  have hv8 : (NMIPCStep.impI (b + 7) p'D).isValid p8 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hp8]; simp
  have hne1 : sp ≠ p'D := by intro h; dsimp only [sp, p'D] at h; cases h
  have hne2 : pD ≠ p'D := by
    intro h
    dsimp only [pD, p'D] at h
    have : IPCForm.var p = IPCForm.var p' := (IPCForm.imp.inj h).1
    exact hne (IPCForm.var.inj this)
  have hnd8 : NMIPCStep.node p8 (.impI (b + 7) p'D) = n8 := by
    have hg : p8.getD (b + 7) (.bot, []) = n7 := by
      simp [p8, List.getD_eq_getElem?_getD, hp7, n7]
    dsimp only [NMIPCStep.node]; rw [hg]
    simp [n7, n8, hne1, hne2]
  have hv9 : (NMIPCStep.impI (b + 8) pD).isValid p9 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hp9]; simp
  have hne3 : sp ≠ pD := by intro h; dsimp only [sp, pD] at h; cases h
  have hnd9 : NMIPCStep.node p9 (.impI (b + 8) pD) = n9 := by
    have hg : p9.getD (b + 8) (.bot, []) = n8 := by
      simp [p9, List.getD_eq_getElem?_getD, hp8, n8]
    dsimp only [NMIPCStep.node]; rw [hg]
    simp [n8, n9, hne3]
  have hnd0 : NMIPCStep.node p0 (.leaf sp) = n0 := rfl
  have hnd1 : NMIPCStep.node p1 (.leaf pD) = n1 := rfl
  have hnd2 : NMIPCStep.node p2 (.leaf (.var p)) = n2 := rfl
  have hnd4 : NMIPCStep.node p4 (.leaf p'D) = n4 := rfl
  have hnd5 : NMIPCStep.node p5 (.leaf (.var p')) = n5 := rfl
  have hrun : nmIPCRun p0 (disjSplitSteps p p' D b) = p10 := by
    dsimp only [disjSplitSteps]
    rw [nmIPCRun, hnd0, nmIPCRun, hnd1, nmIPCRun, hnd2, nmIPCRun, hnd3,
      nmIPCRun, hnd4, nmIPCRun, hnd5, nmIPCRun, hnd6,
      nmIPCRun, hnd7, nmIPCRun, hnd8, nmIPCRun, hnd9, nmIPCRun]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [disjSplitSteps]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf sp).isValid p0 = true from rfl,
      Bool.true_and, hnd0]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf pD).isValid p1 = true from rfl,
      Bool.true_and, hnd1]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf (.var p)).isValid p2 = true from rfl,
      Bool.true_and, hnd2]
    rw [nmIPCStepsValid_cons_eq, hv3, Bool.true_and, hnd3]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf p'D).isValid p4 = true from rfl,
      Bool.true_and, hnd4]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf (.var p')).isValid p5 = true from rfl,
      Bool.true_and, hnd5]
    rw [nmIPCStepsValid_cons_eq, hv6, Bool.true_and, hnd6]
    rw [nmIPCStepsValid_cons_eq, hv7, Bool.true_and, hnd7]
    rw [nmIPCStepsValid_cons_eq, hv8, Bool.true_and, hnd8]
    rw [nmIPCStepsValid_cons_eq, hv9, Bool.true_and]
    rfl
  · rw [hrun]; simp [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1]
  · rw [hrun]
    dsimp only [p10]
    rw [List.getD_eq_getElem?_getD, show p0.length + 9 = p9.length from hp9.symm,
      List.getElem?_concat_length, Option.getD_some]

private def applyDisjSplits (D : IPCForm) :
    Nat → Nat → List (Nat × Nat) → List NMIPCStep
  | _, _, [] => []
  | curLen, curIdx, (p, p') :: rest =>
      let sp := disjSplitSteps p p' D curLen
      let step := NMIPCStep.impE curIdx (curLen + 9)
      sp ++ [step] ++ applyDisjSplits D (curLen + 11) (curLen + 10) rest

private theorem applyDisjSplits_hyps_spec (D target : IPCForm) (hyps : List IPCForm) :
    ∀ (xs : List (Nat × Nat)) (acc : List NMIPCStep) (curIdx : Nat),
      nmIPCStepsValid [] acc = true →
      curIdx < acc.length →
      ((nmIPCRun [] acc).getD curIdx (.bot, [])).1 =
        (xs.map (fun pr =>
          IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
          IPCForm.imp target →
      (∀ θ ∈ ((nmIPCRun [] acc).getD curIdx (.bot, [])).2, θ ∈ hyps) →
      (∀ pr ∈ xs, pr.1 ≠ pr.2 ∧ IPCForm.disj (.var pr.1) (.var pr.2) ∈ hyps) →
      let ext := applyDisjSplits D acc.length curIdx xs
      nmIPCStepsValid [] (acc ++ ext) = true ∧
      ext.length = 11 * xs.length ∧
      (∃ lastIdx < (acc ++ ext).length,
        ((nmIPCRun [] (acc ++ ext)).getD lastIdx (.bot, [])).1 = target ∧
        ∀ θ ∈ ((nmIPCRun [] (acc ++ ext)).getD lastIdx (.bot, [])).2, θ ∈ hyps)
  | [], acc, curIdx, hacc, hlt, hform, hcur_hyps, _ =>
      ⟨by simpa [applyDisjSplits] using hacc, rfl,
        curIdx, by simpa [applyDisjSplits] using hlt,
        by simpa [applyDisjSplits] using hform,
        by simpa [applyDisjSplits] using hcur_hyps⟩
  | (p, p') :: rest, acc, curIdx, hacc, hlt, hform, hcur_hyps, hxs => by
      obtain ⟨hne, hsp_mem⟩ := hxs (p, p') List.mem_cons_self
      let p0 := nmIPCRun [] acc
      have hp0_len : p0.length = acc.length := by simp [p0, nmIPCRun_length]
      obtain ⟨hsv, hslen, hsget⟩ := disjSplitSteps_spec hne D p0
      let ds := disjSplitSteps p p' D acc.length
      have hds_eq : ds = disjSplitSteps p p' D p0.length := by rw [hp0_len]
      rw [← hds_eq] at hsv hslen hsget
      let p1 := nmIPCRun p0 ds
      have hp1_len : p1.length = acc.length + 10 := by rw [hslen, hp0_len]
      have hcur1 : p1.getD curIdx (.bot, []) = p0.getD curIdx (.bot, []) :=
        nmIPCRun_getD_prefix p0 ds (by omega : curIdx < p0.length)
      have harg1 : p1.getD (acc.length + 9) (.bot, []) =
          (.imp (.imp (.var p) D) (.imp (.imp (.var p') D) D), [.disj (.var p) (.var p')]) := by
        simpa [p0, hp0_len] using hsget
      let step := NMIPCStep.impE curIdx (acc.length + 9)
      have hval_step : step.isValid p1 = true := by
        dsimp only [step, NMIPCStep.isValid]
        rw [hp1_len, hcur1, harg1]
        have h1f : (p0.getD curIdx (.bot, [])).1 =
            .imp (.imp (.imp (.var p) D) (.imp (.imp (.var p') D) D))
              ((rest.map (fun pr =>
                IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
                IPCForm.imp target) := hform
        rw [h1f]
        simp [show curIdx < acc.length + 10 from by omega]
      let acc1 := acc ++ ds ++ [step]
      have hacc1_len : acc1.length = acc.length + 11 := by
        simp [acc1, ds, disjSplitSteps, List.length_append]
      have hacc1_val : nmIPCStepsValid [] acc1 = true := by
        simp only [acc1]
        rw [nmIPCStepsValid_append, nmIPCStepsValid_append, hacc, Bool.true_and,
          show nmIPCRun [] acc = p0 from rfl, hsv, Bool.true_and,
          nmIPCStepsValid_cons_eq,
          show nmIPCRun [] (acc ++ ds) = nmIPCRun p0 ds from nmIPCRun_append [] acc ds,
          show nmIPCRun p0 ds = p1 from rfl, hval_step]
        rfl
      have hacc1_run : nmIPCRun [] acc1 = p1 ++ [step.node p1] := by
        simp only [acc1, nmIPCRun_append, nmIPCRun]; rfl
      have hnew_lt : acc.length + 10 < acc1.length := by rw [hacc1_len]; omega
      have hnew_nd : (nmIPCRun [] acc1).getD (acc.length + 10) (.bot, []) =
          ((rest.map (fun pr =>
            IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
            IPCForm.imp target,
           (p0.getD curIdx (.bot, [])).2 ++ [.disj (.var p) (.var p')]) := by
        rw [hacc1_run, List.getD_eq_getElem?_getD,
          show acc.length + 10 = p1.length from hp1_len.symm,
          List.getElem?_concat_length, Option.getD_some]
        dsimp only [step, NMIPCStep.node]; rw [hcur1, harg1, show (p0.getD curIdx (.bot, [])).1 = _ from hform]
        rfl
      have hnew_form : ((nmIPCRun [] acc1).getD (acc.length + 10) (.bot, [])).1 =
          (rest.map (fun pr =>
            IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
            IPCForm.imp target := by
        rw [hnew_nd]
      have hnew_hyps : ∀ θ ∈ ((nmIPCRun [] acc1).getD (acc.length + 10) (.bot, [])).2,
          θ ∈ hyps := by
        rw [hnew_nd]
        intro θ hθ
        rcases List.mem_append.mp hθ with h1 | h2
        · exact hcur_hyps θ h1
        · obtain rfl := List.mem_singleton.mp h2; exact hsp_mem
      have ih := applyDisjSplits_hyps_spec D target hyps rest acc1 (acc.length + 10)
        hacc1_val hnew_lt hnew_form hnew_hyps (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      obtain ⟨ih_val, ih_len, lastIdx, hlast_lt, hlast_f, hlast_h⟩ := ih
      have hext_eq : applyDisjSplits D acc.length curIdx ((p, p') :: rest) =
          ds ++ [step] ++ applyDisjSplits D (acc.length + 11) (acc.length + 10) rest := rfl
      have hext_rw : applyDisjSplits D (acc.length + 11) (acc.length + 10) rest =
          applyDisjSplits D acc1.length (acc.length + 10) rest := by rw [hacc1_len]
      have hcat : acc ++ (ds ++ [step] ++ applyDisjSplits D acc1.length (acc.length + 10) rest) =
          acc1 ++ applyDisjSplits D acc1.length (acc.length + 10) rest := by
        simp [acc1, List.append_assoc]
      refine ⟨?_, ?_, lastIdx, ?_, ?_, ?_⟩
      · rw [hext_eq, hext_rw, hcat]; exact ih_val
      · rw [hext_eq, hext_rw, List.length_append, List.length_append, List.length_singleton, ih_len]
        simp [ds, disjSplitSteps]; omega
      · rw [hext_eq, hext_rw, hcat]; exact hlast_lt
      · rw [hext_eq, hext_rw, hcat]; exact hlast_f
      · rw [hext_eq, hext_rw, hcat]; exact hlast_h

private theorem foldr_toIPCForm_imp :
    ∀ (fs : List ImpForm) (γ : ImpForm),
      (fs.foldr ImpForm.imp γ).toIPCForm = (fs.map ImpForm.toIPCForm).foldr IPCForm.imp γ.toIPCForm
  | [], _ => rfl
  | f :: fs, γ => by
      simp only [List.foldr_cons, List.map_cons, ImpForm.toIPCForm, foldr_toIPCForm_imp fs γ]

private theorem ipcFrege_disjTarget_of_impSplit {m : Nat} (u : Nat) (p p' : Fin m → Nat)
    (hp_p' : ∀ i : Fin m, p i ≠ p' i)
    (hu_p : ∀ i : Fin m, p i ≠ u) (hu_p' : ∀ i : Fin m, p' i ≠ u)
    (α₀ α₁ : ImpForm) (hu₀ : u ∉ α₀.vars) (hu₁ : u ∉ α₁.vars)
    (π : IPCFrege [] (impSplitGoal u p p' α₀ α₁).toIPCForm) :
    ∃ π' : NMIPCDAG (ipcSplitHyps p p') (.disj α₀.toIPCForm α₁.toIPCForm),
      π'.lines ≤ 11 * π.lines + 11 * m + 8 := by
  let D : IPCForm := .disj α₀.toIPCForm α₁.toIPCForm
  let σ : Nat → IPCForm := fun q => if q = u then D else .var q
  have hσ₀ : α₀.toIPCForm.subst σ = α₀.toIPCForm := by
    apply IPCForm.subst_eq_of_vars; intro q hq
    have hq' := (imp_toIPC_vars α₀ q).mp hq
    have hne : q ≠ u := fun h => hu₀ (h ▸ hq')
    simp [σ, hne]
  have hσ₁ : α₁.toIPCForm.subst σ = α₁.toIPCForm := by
    apply IPCForm.subst_eq_of_vars; intro q hq
    have hq' := (imp_toIPC_vars α₁ q).mp hq
    have hne : q ≠ u := fun h => hu₁ (h ▸ hq')
    simp [σ, hne]
  let πσ : IPCFrege [] ((impSplitGoal u p p' α₀ α₁).toIPCForm.subst σ) := π.subst σ
  have hπσ_lines : πσ.lines = π.lines := by
    dsimp only [πσ, IPCFrege.subst, IPCFrege.lines]; simp
  let πdag := ipcFrege_to_nmIPCDAG πσ
  have hπdag_le : πdag.lines ≤ 11 * π.lines := by
    rw [← hπσ_lines]; exact ipcFrege_to_nmIPCDAG_lines_le πσ
  let xs : List (Nat × Nat) := (List.finRange m).map (fun i => (p i, p' i))
  let target : IPCForm := .imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D)
  have hfold_eq : (impSplitGoal u p p' α₀ α₁).toIPCForm.subst σ =
      (xs.map (fun pr =>
        IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
        IPCForm.imp target := by
    have hbase : ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u))).toIPCForm.subst σ =
        target := by
      simp [target, ImpForm.toIPCForm, IPCForm.subst, σ, hσ₀, hσ₁]
    have hfold : ∀ fs : List (Fin m),
        ((fs.map (fun i =>
          (ImpForm.var (p i) |>.imp (.var u)).imp
            ((ImpForm.var (p' i) |>.imp (.var u)).imp (.var u)))).foldr
          ImpForm.imp ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u)))).toIPCForm.subst σ =
          ((fs.map (fun i => (p i, p' i))).map (fun pr =>
            IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
            IPCForm.imp target := by
      intro fs
      induction fs with
      | nil => exact hbase
      | cons i rest ih =>
          simp only [List.map_cons, List.foldr_cons, ImpForm.toIPCForm, IPCForm.subst] at ih ⊢
          have hpi : σ (p i) = .var (p i) := by simp [σ, hu_p i]
          have hp'i : σ (p' i) = .var (p' i) := by simp [σ, hu_p' i]
          have hσu : σ u = D := by simp [σ]
          rw [hpi, hp'i, hσu, ih]
    simpa only [impSplitGoal, xs, List.ofFn_eq_map] using hfold (List.finRange m)
  have hpos : 0 < πdag.steps.length := List.length_pos_of_ne_nil πdag.nonempty
  have hcur_lt : πdag.steps.length - 1 < πdag.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hcur_form : ((nmIPCRun [] πdag.steps).getD (πdag.steps.length - 1) (.bot, [])).1 =
      (xs.map (fun pr =>
        IPCForm.imp (.imp (.var pr.1) D) (.imp (.imp (.var pr.2) D) D))).foldr
        IPCForm.imp target := by
    rw [πdag.last_form, hfold_eq]
  have hcur_hyps : ∀ θ ∈ ((nmIPCRun [] πdag.steps).getD (πdag.steps.length - 1) (.bot, [])).2,
      θ ∈ ipcSplitHyps p p' := by
    intro θ hθ; exfalso
    have hmem := πdag.last_hyps θ hθ
    cases hmem
  have hxs_prop : ∀ pr ∈ xs, pr.1 ≠ pr.2 ∧ IPCForm.disj (.var pr.1) (.var pr.2) ∈ ipcSplitHyps p p' := by
    intro pr hpr
    rw [List.mem_map] at hpr
    obtain ⟨i, _, rfl⟩ := hpr
    exact ⟨hp_p' i, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  obtain ⟨hsv1, hext_len, lastIdx, hlast_lt, hlast_form, hlast_hyps⟩ :=
    applyDisjSplits_hyps_spec D target (ipcSplitHyps p p') xs
      πdag.steps (πdag.steps.length - 1) πdag.valid hcur_lt hcur_form hcur_hyps hxs_prop
  let acc1 := πdag.steps ++ applyDisjSplits D πdag.steps.length (πdag.steps.length - 1) xs
  let b := acc1.length
  let q0 := nmIPCRun [] acc1
  have hq0_len : q0.length = b := by simp [q0, b, nmIPCRun_length]
  have hlast_lt_b : lastIdx < b := hlast_lt
  let tailSteps : List NMIPCStep :=
    [ .leaf α₀.toIPCForm,
      .disjIL b α₁.toIPCForm,
      .impI (b + 1) α₀.toIPCForm,
      .impE lastIdx (b + 2),
      .leaf α₁.toIPCForm,
      .disjIR α₀.toIPCForm (b + 4),
      .impI (b + 5) α₁.toIPCForm,
      .impE (b + 3) (b + 6) ]
  let q1 := q0 ++ [(α₀.toIPCForm, [α₀.toIPCForm])]
  let q2 := q1 ++ [(D, [α₀.toIPCForm])]
  let q3 := q2 ++ [(.imp α₀.toIPCForm D, [])]
  let q4 := q3 ++ [(.imp (.imp α₁.toIPCForm D) D,
      (q0.getD lastIdx (.bot, [])).2)]
  let q5 := q4 ++ [(α₁.toIPCForm, [α₁.toIPCForm])]
  let q6 := q5 ++ [(D, [α₁.toIPCForm])]
  let q7 := q6 ++ [(.imp α₁.toIPCForm D, [])]
  let q8 := q7 ++ [(D, (q0.getD lastIdx (.bot, [])).2)]
  have hq1_len : q1.length = b + 1 := by simp [q1, hq0_len]
  have hq2_len : q2.length = b + 2 := by simp [q2, hq1_len]
  have hq3_len : q3.length = b + 3 := by simp [q3, hq2_len]
  have hq4_len : q4.length = b + 4 := by simp [q4, hq3_len]
  have hq5_len : q5.length = b + 5 := by simp [q5, hq4_len]
  have hq6_len : q6.length = b + 6 := by simp [q6, hq5_len]
  have hq7_len : q7.length = b + 7 := by simp [q7, hq6_len]
  have hq1_b : q1.getD b (.bot, []) = (α₀.toIPCForm, [α₀.toIPCForm]) := by
    simp [q1, List.getD_eq_getElem?_getD, hq0_len]
  have hnd1 : NMIPCStep.node q1 (.disjIL b α₁.toIPCForm) = (D, [α₀.toIPCForm]) := by
    dsimp only [NMIPCStep.node]; rw [hq1_b]
  have hq2_b1 : q2.getD (b + 1) (.bot, []) = (D, [α₀.toIPCForm]) := by
    simp [q2, List.getD_eq_getElem?_getD, hq1_len]
  have hnd2 : NMIPCStep.node q2 (.impI (b + 1) α₀.toIPCForm) = (.imp α₀.toIPCForm D, []) := by
    dsimp only [NMIPCStep.node]; rw [hq2_b1]; simp
  have hq3_last : q3.getD lastIdx (.bot, []) = q0.getD lastIdx (.bot, []) := by
    have hlt0 : lastIdx < q0.length := hq0_len.symm ▸ hlast_lt_b
    have hlt1 : lastIdx < q1.length := by rw [hq1_len]; omega
    have hlt2 : lastIdx < q2.length := by rw [hq2_len]; omega
    simp only [q3, q2, q1, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1,
      List.getElem?_append_left hlt0]
  have hq3_b2 : q3.getD (b + 2) (.bot, []) = (.imp α₀.toIPCForm D, []) := by
    simp [q3, List.getD_eq_getElem?_getD, hq2_len]
  have hval3 : (NMIPCStep.impE lastIdx (b + 2)).isValid q3 = true := by
    dsimp only [NMIPCStep.isValid]
    rw [hq3_len, hq3_last, hq3_b2, hlast_form]
    simp [target, show lastIdx < b + 3 from by omega]
  have hnd3 : NMIPCStep.node q3 (.impE lastIdx (b + 2)) =
      (.imp (.imp α₁.toIPCForm D) D, (q0.getD lastIdx (.bot, [])).2) := by
    dsimp only [NMIPCStep.node]; rw [hq3_last, hq3_b2, hlast_form]; simp [target]
  have hq5_b4 : q5.getD (b + 4) (.bot, []) = (α₁.toIPCForm, [α₁.toIPCForm]) := by
    simp [q5, List.getD_eq_getElem?_getD, hq4_len]
  have hnd5 : NMIPCStep.node q5 (.disjIR α₀.toIPCForm (b + 4)) = (D, [α₁.toIPCForm]) := by
    dsimp only [NMIPCStep.node]; rw [hq5_b4]
  have hq6_b5 : q6.getD (b + 5) (.bot, []) = (D, [α₁.toIPCForm]) := by
    simp [q6, List.getD_eq_getElem?_getD, hq5_len]
  have hnd6 : NMIPCStep.node q6 (.impI (b + 5) α₁.toIPCForm) = (.imp α₁.toIPCForm D, []) := by
    dsimp only [NMIPCStep.node]; rw [hq6_b5]; simp
  have hq7_b3 : q7.getD (b + 3) (.bot, []) =
      (.imp (.imp α₁.toIPCForm D) D, (q0.getD lastIdx (.bot, [])).2) := by
    have hlt3 : b + 3 < q4.length := by rw [hq4_len]; omega
    have hlt4 : b + 3 < q5.length := by rw [hq5_len]; omega
    have hlt5 : b + 3 < q6.length := by rw [hq6_len]; omega
    rw [List.getD_eq_getElem?_getD,
      show q7 = q6 ++ [(.imp α₁.toIPCForm D, [])] from rfl,
      List.getElem?_append_left hlt5,
      show q6 = q5 ++ [(D, [α₁.toIPCForm])] from rfl,
      List.getElem?_append_left hlt4,
      show q5 = q4 ++ [(α₁.toIPCForm, [α₁.toIPCForm])] from rfl,
      List.getElem?_append_left hlt3,
      show q4 = q3 ++ [(.imp (.imp α₁.toIPCForm D) D, (q0.getD lastIdx (.bot, [])).2)] from rfl,
      List.getElem?_append_right (hq3_len ▸ Nat.le_refl _),
      hq3_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hq7_b6 : q7.getD (b + 6) (.bot, []) = (.imp α₁.toIPCForm D, []) := by
    simp [q7, List.getD_eq_getElem?_getD, hq6_len]
  have hval7 : (NMIPCStep.impE (b + 3) (b + 6)).isValid q7 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hq7_len, hq7_b3, hq7_b6]; simp
  have hnd7 : NMIPCStep.node q7 (.impE (b + 3) (b + 6)) =
      (D, (q0.getD lastIdx (.bot, [])).2) := by
    dsimp only [NMIPCStep.node]; rw [hq7_b3, hq7_b6]; simp
  have hnd0 : NMIPCStep.node q0 (.leaf α₀.toIPCForm) = (α₀.toIPCForm, [α₀.toIPCForm]) := rfl
  have hnd4 : NMIPCStep.node q4 (.leaf α₁.toIPCForm) = (α₁.toIPCForm, [α₁.toIPCForm]) := rfl
  have htail_valid : nmIPCStepsValid q0 tailSteps = true := by
    dsimp only [tailSteps]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α₀.toIPCForm).isValid q0 = true from rfl,
      Bool.true_and, hnd0]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.disjIL b α₁.toIPCForm).isValid q1 = true from by
      simp [NMIPCStep.isValid, hq1_len], Bool.true_and, hnd1]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.impI (b + 1) α₀.toIPCForm).isValid q2 = true from by
      simp [NMIPCStep.isValid, hq2_len], Bool.true_and, hnd2]
    rw [nmIPCStepsValid_cons_eq, hval3, Bool.true_and, hnd3]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α₁.toIPCForm).isValid q4 = true from rfl,
      Bool.true_and, hnd4]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.disjIR α₀.toIPCForm (b + 4)).isValid q5 = true from by
      simp [NMIPCStep.isValid, hq5_len], Bool.true_and, hnd5]
    rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.impI (b + 5) α₁.toIPCForm).isValid q6 = true from by
      simp [NMIPCStep.isValid, hq6_len], Bool.true_and, hnd6]
    rw [nmIPCStepsValid_cons_eq, hval7, Bool.true_and]; rfl
  have htail_run : nmIPCRun q0 tailSteps = q8 := by
    dsimp only [tailSteps]
    rw [nmIPCRun, hnd0, nmIPCRun, hnd1, nmIPCRun, hnd2, nmIPCRun, hnd3,
      nmIPCRun, hnd4, nmIPCRun, hnd5, nmIPCRun, hnd6, nmIPCRun, hnd7, nmIPCRun]
  let allSteps := acc1 ++ tailSteps
  have hall_len : allSteps.length = b + 8 := by simp [allSteps, b, tailSteps]
  have hne_all : allSteps ≠ [] := by intro h; rw [h] at hall_len; simp at hall_len
  refine ⟨⟨allSteps, ?_, hne_all, ?_, ?_⟩, ?_⟩
  · rw [nmIPCStepsValid_append]; simp only [Bool.and_eq_true]; exact ⟨hsv1, htail_valid⟩
  · rw [nmIPCRun_append, htail_run, hall_len, List.getD_eq_getElem?_getD,
      show b + 8 - 1 = q7.length from by rw [hq7_len]; omega]
    dsimp only [q8]
    rw [List.getElem?_concat_length, Option.getD_some]
  · intro θ hθ
    rw [nmIPCRun_append, htail_run, hall_len, List.getD_eq_getElem?_getD,
      show b + 8 - 1 = q7.length from by rw [hq7_len]; omega] at hθ
    simp only [q8, List.getElem?_concat_length, Option.getD_some] at hθ
    exact hlast_hyps θ hθ
  · dsimp only [NMIPCDAG.lines]
    rw [hall_len]
    have hxs_len : xs.length = m := by simp [xs]
    have hb_eq : b = πdag.steps.length + 11 * m := by
      dsimp only [b, acc1]; rw [List.length_append, hext_len, hxs_len]
    dsimp only [NMIPCDAG.lines] at hπdag_le
    omega

/-- **Unconditional Exponential Lower Bound for Empty-Context `IPC-Frege` on `Φ_{n, k}`:**
every empty-context `IPCFrege [] (cliqueColorImp n (t^2 + 1)).toIPCForm` proof satisfies
`2^t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9)^3 + 4`. -/
theorem ipcFrege_emptyCtx_exponential_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IPCFrege [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm) :
    2 ^ t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4 := by
  have hk : 1 ≤ t ^ 2 + 1 := by omega
  have ha := alphaColoringImp_vars_disjoint n (t ^ 2 + 1)
  have hb := betaCliqueImp_vars_disjoint n (t ^ 2 + 1)
  obtain ⟨π', hlines⟩ := ipcFrege_disjTarget_of_impSplit ccUVar (ccPVar n) (ccP'Var n)
    (fun e => ccPVar_ne_ccP'Var n e e) (ccUVar_ne_p n) (ccUVar_ne_p' n)
    (alphaColoringImp n (t ^ 2 + 1)) (betaCliqueImp n (t ^ 2 + 1)) ha.1 hb.1 π
  have ha_ipc : ∀ e, ccP'Var n e ∉ (alphaColoringImp n (t ^ 2 + 1)).toIPCForm.vars := fun e hm =>
    ha.2 e ((imp_toIPC_vars _ _).mp hm)
  have hb_ipc : ∀ e, ccPVar n e ∉ (betaCliqueImp n (t ^ 2 + 1)).toIPCForm.vars := fun e hm =>
    hb.2 e ((imp_toIPC_vars _ _).mp hm)
  obtain ⟨C, _, hsz, h0, h1⟩ := nmIPC_monotone_interpolation (ccPVar n) (ccP'Var n)
    (ccPVar_injective n) (ccPVar_ne_ccP'Var n)
    (alphaColoringImp n (t ^ 2 + 1)).toIPCForm (betaCliqueImp n (t ^ 2 + 1)).toIPCForm
    ha_ipc hb_ipc π'
  refine Nat.le_trans (razborov_alon_boppana_exp_bound ht hn
    (separatesCliqueColoring_of_interpolator hk C
      (fun a v hv hev => h0 a v hv ((ImpForm.eval_toIPCForm _ _).symm ▸ hev))
      (fun a v hv hev => h1 a v hv ((ImpForm.eval_toIPCForm _ _).symm ▸ hev)))) ?_
  have hlines' : π'.lines ≤ 11 * π.lines + 11 * (n * n) + 8 := hlines
  have hlines1 : π'.lines + 1 ≤ 11 * π.lines + 11 * (n * n) + 9 := Nat.succ_le_succ hlines'
  exact Nat.le_trans hsz (by gcongr)

/-- **Unconditional Exponential Lower Bound for Empty-Context `IPC-EF` Line Count on `Φ_{n, k}`:**
every empty-context `IPCEF [] (cliqueColorImp n (t^2 + 1)).toIPCForm` proof satisfies
`2^t ≤ 4 * (55 * π.lines + 11 * (n * n) + 9)^3 + 4`. -/
theorem ipcEF_emptyCtx_exponential_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IPCEF [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm) :
    2 ^ t ≤ 4 * (55 * π.lines + 11 * (n * n) + 9) ^ 3 + 4 := by
  have h1 := ipcFrege_emptyCtx_exponential_lower_bound ht hn (ipcEF_to_ipcFrege π)
  have h2 := ipcEF_to_ipcFrege_lines_le π
  have h3 : 11 * (ipcEF_to_ipcFrege π).lines ≤ 55 * π.lines := by omega
  exact Nat.le_trans h1 (by gcongr)

/-!
## 5. Formula Size Bounds & Unconditional Refutation of Polynomial-Size `NM_→` / `IPC_→` Claims
-/

private theorem impForm_size_impChain :
    ∀ (Δ : List ImpForm) (γ : ImpForm),
      (impChain Δ γ).size = (Δ.map (fun δ => 1 + δ.size)).sum + γ.size
  | [], γ => by simp [impChain]
  | δ :: Δ, γ => by
      simp only [impChain_cons, ImpForm.size, List.map_cons, List.sum_cons,
        impForm_size_impChain Δ γ]
      omega

private theorem list_sum_map_le_mul_bound {α : Type} (xs : List α) (f : α → Nat) (K M : Nat)
    (hK : xs.length ≤ K) (hM : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ K * M := by
  induction xs generalizing K with
  | nil => simp
  | cons x xs ih =>
      cases K with
      | zero => simp at hK
      | succ K =>
          simp only [List.map_cons, List.sum_cons]
          have hx := hM x List.mem_cons_self
          have hxs := ih K (by simp at hK; exact hK) (fun y hy => hM y (List.mem_cons_of_mem _ hy))
          rw [Nat.succ_mul]
          omega

/-- Polynomial upper bound on the syntactic size of `alphaColoringImp n k`. -/
theorem alphaColoringImp_size_le (n k : Nat) :
    (alphaColoringImp n k).size ≤ 8 * n * n * k + 4 * n * k + 2 * n + 1 := by
  rw [alphaColoringImp, impForm_size_impChain, ImpForm.size, List.map_append, List.sum_append]
  have hT : ((colorTotHyps n k).map (fun δ => 1 + δ.size)).sum ≤ n * (4 * k + 2) := by
    refine list_sum_map_le_mul_bound _ _ n (4 * k + 2) (by simp [colorTotHyps]) (fun δ hδ => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hδ
    rw [impForm_size_impChain, ImpForm.size]
    have hs : ((List.ofFn (fun l : Fin (k - 1) =>
        (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar))).map
        (fun ψ => 1 + ψ.size)).sum ≤ (k - 1) * 4 := by
      refine list_sum_map_le_mul_bound _ _ (k - 1) 4 (by simp) (fun ψ hψ => ?_)
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hψ
      simp [ImpForm.size]
    omega
  have hE_len : (colorEdgeHyps n k).length ≤ n * n * (k - 1) := by
    rw [colorEdgeHyps, List.length_flatMap]
    have hf : ((List.finRange (n * n)).filter (fun e => decide (edgeSrc e ≠ edgeDst e))).length ≤
        n * n := by
      calc _ ≤ (List.finRange (n * n)).length := List.length_filter_le _ _
        _ = n * n := List.length_finRange
    exact list_sum_map_le_mul_bound _ _ (n * n) (k - 1) hf (fun e _ => by simp)
  have hE : ((colorEdgeHyps n k).map (fun δ => 1 + δ.size)).sum ≤ (n * n * k) * 8 := by
    have hK : (colorEdgeHyps n k).length ≤ n * n * k :=
      Nat.le_trans hE_len (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
    refine list_sum_map_le_mul_bound _ _ (n * n * k) 8 hK (fun δ hδ => ?_)
    rw [colorEdgeHyps, List.mem_flatMap] at hδ
    obtain ⟨e, _, hδ'⟩ := hδ
    rw [List.mem_map] at hδ'
    obtain ⟨l, _, rfl⟩ := hδ'
    simp [ImpForm.size]
  nlinarith

/-- Polynomial upper bound on the syntactic size of `betaCliqueImp n k`. -/
theorem betaCliqueImp_size_le (n k : Nat) :
    (betaCliqueImp n k).size ≤ 8 * k * k * n * n + 6 * k * k * n + 4 * k * n + 2 * k + 1 := by
  rw [betaCliqueImp, impForm_size_impChain, ImpForm.size, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  have hT : ((cliqueTotHyps n k).map (fun δ => 1 + δ.size)).sum ≤ k * (4 * n + 2) := by
    refine list_sum_map_le_mul_bound _ _ k (4 * n + 2) (by simp [cliqueTotHyps]) (fun δ hδ => ?_)
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hδ
    rw [impForm_size_impChain, ImpForm.size]
    have hs : ((List.ofFn (fun i : Fin n =>
        (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar))).map
        (fun ψ => 1 + ψ.size)).sum ≤ n * 4 := by
      refine list_sum_map_le_mul_bound _ _ n 4 (by simp) (fun ψ hψ => ?_)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
      simp [ImpForm.size]
    omega
  have hI_len : (cliqueInjHyps n k).length ≤ k * k * n := by
    rw [cliqueInjHyps, List.length_flatMap, Nat.mul_assoc]
    refine list_sum_map_le_mul_bound (List.finRange k) _ k (k * n) (by simp) (fun a _ => ?_)
    rw [List.length_flatMap]
    exact list_sum_map_le_mul_bound (List.finRange k) _ k n (by simp) (fun b _ => by split <;> simp)
  have hI : ((cliqueInjHyps n k).map (fun δ => 1 + δ.size)).sum ≤ (k * k * n) * 6 := by
    refine list_sum_map_le_mul_bound _ _ (k * k * n) 6 hI_len (fun δ hδ => ?_)
    rw [cliqueInjHyps, List.mem_flatMap] at hδ
    obtain ⟨a, _, hδ1⟩ := hδ
    rw [List.mem_flatMap] at hδ1
    obtain ⟨b, _, hδ2⟩ := hδ1
    split at hδ2
    · rw [List.mem_map] at hδ2; obtain ⟨i, _, rfl⟩ := hδ2; simp [ImpForm.size]
    · cases hδ2
  have hE_len : (cliqueEdgeHyps n k).length ≤ k * k * (n * n) := by
    rw [cliqueEdgeHyps, List.length_flatMap, Nat.mul_assoc]
    refine list_sum_map_le_mul_bound (List.finRange k) _ k (k * (n * n)) (by simp) (fun a _ => ?_)
    rw [List.length_flatMap]
    exact list_sum_map_le_mul_bound (List.finRange k) _ k (n * n) (by simp) (fun b _ => by split <;> simp)
  have hE : ((cliqueEdgeHyps n k).map (fun δ => 1 + δ.size)).sum ≤ (k * k * (n * n)) * 8 := by
    refine list_sum_map_le_mul_bound _ _ (k * k * (n * n)) 8 hE_len (fun δ hδ => ?_)
    rw [cliqueEdgeHyps, List.mem_flatMap] at hδ
    obtain ⟨a, _, hδ1⟩ := hδ
    rw [List.mem_flatMap] at hδ1
    obtain ⟨b, _, hδ2⟩ := hδ1
    split at hδ2
    · rw [List.mem_map] at hδ2; obtain ⟨e, _, rfl⟩ := hδ2; simp [ImpForm.size]
    · cases hδ2
  nlinarith

/-- Clean polynomial `O((n + k)^4)` bound on the syntactic size of `cliqueColorImp n k`. -/
theorem cliqueColorImp_size_le (n k : Nat) :
    (cliqueColorImp n k).size ≤ 30 * (n + k + 2) ^ 4 := by
  dsimp only [cliqueColorImp, impSplitGoal]
  rw [foldr_imp_eq_impChain, impForm_size_impChain]
  have hsp : (((List.ofFn (fun i : Fin (n * n) =>
      (ImpForm.var (ccPVar n i) |>.imp (.var ccUVar)).imp
        ((ImpForm.var (ccP'Var n i) |>.imp (.var ccUVar)).imp (.var ccUVar))))).map
      (fun δ => 1 + δ.size)).sum ≤ n * n * 10 := by
    refine list_sum_map_le_mul_bound _ _ (n * n) 10 (by simp) (fun δ hδ => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hδ
    simp [ImpForm.size]
  have htail : ((alphaColoringImp n k |>.imp (.var ccUVar)).imp
      ((betaCliqueImp n k |>.imp (.var ccUVar)).imp (.var ccUVar))).size =
      7 + (alphaColoringImp n k).size + (betaCliqueImp n k).size := by
    simp only [ImpForm.size]; omega
  let M := n + k + 2
  have hnM : n ≤ M := by omega
  have hkM : k ≤ M := by omega
  have h2M : 2 ≤ M := by omega
  have hnn : n * n ≤ M ^ 2 := by
    calc n * n ≤ M * M := Nat.mul_le_mul hnM hnM
      _ = M ^ 2 := by ring
  have hnk : n * k ≤ M ^ 2 := by
    calc n * k ≤ M * M := Nat.mul_le_mul hnM hkM
      _ = M ^ 2 := by ring
  have hkn : k * n ≤ M ^ 2 := by
    calc k * n ≤ M * M := Nat.mul_le_mul hkM hnM
      _ = M ^ 2 := by ring
  have hn2k : 8 * n * n * k ≤ 8 * M ^ 3 := by
    calc 8 * n * n * k = 8 * (n * n * k) := by ring
      _ ≤ 8 * (M ^ 2 * M) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul hnn hkM)
      _ = 8 * M ^ 3 := by ring
  have hk2n : 6 * k * k * n ≤ 6 * M ^ 3 := by
    calc 6 * k * k * n = 6 * ((k * k) * n) := by ring
      _ ≤ 6 * ((M * M) * M) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul (Nat.mul_le_mul hkM hkM) hnM)
      _ = 6 * M ^ 3 := by ring
  have hk2n2 : 8 * k * k * n * n ≤ 8 * M ^ 4 := by
    calc 8 * k * k * n * n = 8 * ((k * k) * (n * n)) := by ring
      _ ≤ 8 * ((M * M) * M ^ 2) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.mul_le_mul hkM hkM) hnn)
      _ = 8 * M ^ 4 := by ring
  have h4nk : 4 * n * k ≤ 4 * M ^ 2 := by
    calc 4 * n * k = 4 * (n * k) := by ring
      _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hnk
  have h4kn : 4 * k * n ≤ 4 * M ^ 2 := by
    calc 4 * k * n = 4 * (k * n) := by ring
      _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hkn
  have ha := alphaColoringImp_size_le n k
  have hb := betaCliqueImp_size_le n k
  have ha' : (alphaColoringImp n k).size ≤ 8 * M ^ 3 + 4 * M ^ 2 + 2 * M + 1 := by omega
  have hb' : (betaCliqueImp n k).size ≤ 8 * M ^ 4 + 6 * M ^ 3 + 4 * M ^ 2 + 2 * M + 1 := by omega
  have hsp' : (((List.ofFn (fun i : Fin (n * n) =>
      (ImpForm.var (ccPVar n i) |>.imp (.var ccUVar)).imp
        ((ImpForm.var (ccP'Var n i) |>.imp (.var ccUVar)).imp (.var ccUVar))))).map
      (fun δ => 1 + δ.size)).sum ≤ 10 * M ^ 2 := by
    calc _ ≤ n * n * 10 := hsp
      _ = 10 * (n * n) := by ring
      _ ≤ 10 * M ^ 2 := Nat.mul_le_mul_left 10 hnn
  have h4M2 : 4 ≤ M ^ 2 := by
    calc 4 = 2 * 2 := rfl
      _ ≤ M * M := Nat.mul_le_mul h2M h2M
      _ = M ^ 2 := by ring
  have h16M4 : 16 ≤ M ^ 4 := by
    calc 16 = 4 * 4 := rfl
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul h4M2 h4M2
      _ = M ^ 4 := by ring
  have h2M3 : 2 * M ^ 3 ≤ M ^ 4 := by
    calc 2 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right (M ^ 3) h2M
      _ = M ^ 4 := by ring
  have h4M4 : 4 * M ^ 2 ≤ M ^ 4 := by
    calc 4 * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) h4M2
      _ = M ^ 4 := by ring
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    calc M ^ 3 = 1 * M ^ 3 := by ring
      _ ≤ 2 * M ^ 3 := by omega
      _ ≤ M ^ 4 := h2M3
  have h4M_le : 4 * M ≤ M ^ 3 := by
    calc 4 * M ≤ M ^ 2 * M := Nat.mul_le_mul_right M h4M2
      _ = M ^ 3 := by ring
  calc _ ≤ 8 * M ^ 4 + 14 * M ^ 3 + 18 * M ^ 2 + 4 * M + 9 := by omega
    _ ≤ 8 * M ^ 4 + 7 * (2 * M ^ 3) + 5 * (4 * M ^ 2) + M ^ 3 + M ^ 4 := by omega
    _ ≤ 8 * M ^ 4 + 7 * M ^ 4 + 5 * M ^ 4 + M ^ 4 + M ^ 4 := by omega
    _ = 22 * M ^ 4 := by ring
    _ ≤ 30 * M ^ 4 := by omega

private theorem nat_sq_lt_pow2 {S : Nat} (hS : 5 ≤ S) : S * S < 2 ^ S := by
  induction S, hS using Nat.le_induction with
  | base => decide
  | succ S hS ih =>
      have h2S : 2 * S + 1 ≤ S * S := by nlinarith
      calc (S + 1) * (S + 1) = S * S + (2 * S + 1) := by ring
        _ ≤ S * S + S * S := Nat.add_le_add_left h2S _
        _ = 2 * (S * S) := by ring
        _ < 2 * 2 ^ S := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (S + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Exponential beats every polynomial: for all constants `A E`, there exists `t ≥ 2` such that
`A * t^E < 2^t`. -/
theorem exists_pow2_gt_mul_pow (A E : Nat) :
    ∃ t : Nat, 2 ≤ t ∧ A * t ^ E < 2 ^ t := by
  let S := max (E + A + 5) 5
  have hS : 5 ≤ S := le_max_right _ _
  let t := 2 ^ S
  have ht2 : 2 ≤ t := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : A < 2 ^ S := by
    have hS1 : S < 2 ^ S := Nat.lt_of_le_of_lt (by nlinarith) (nat_sq_lt_pow2 hS)
    have hAS : A < S := by omega
    omega
  have hSE : S * (E + 1) < 2 ^ S := by
    have h1 : S * (E + 1) ≤ S * S := Nat.mul_le_mul_left S (by omega)
    exact Nat.lt_of_le_of_lt h1 (nat_sq_lt_pow2 hS)
  refine ⟨t, ht2, ?_⟩
  have hpow : t ^ E = 2 ^ (S * E) := by
    dsimp only [t]; rw [← Nat.pow_mul]
  calc A * t ^ E
      < 2 ^ S * 2 ^ (S * E) := by
          rw [hpow]
          exact Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by omega))
    _ = 2 ^ (S + S * E) := by rw [← Nat.pow_add]
    _ = 2 ^ (S * (E + 1)) := by ring_nf
    _ < 2 ^ (2 ^ S) := Nat.pow_lt_pow_right (by omega) hSE
    _ = 2 ^ t := rfl

/-- **Refutation of Polynomial-Size `NM_→` Claims:**
there do NOT exist constants `C d` such that every Kripke-valid (intuitionistically valid)
`ImpForm` admits an `NMImpDAG []` proof of line count at most `C * φ.size^d`. -/
theorem no_polysize_nmImp_proofs_for_ipcImp_tautologies :
    ¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : NMImpDAG [] φ, π.lines ≤ C * φ.size ^ d := by
  rintro ⟨C, d, hpoly⟩
  let A := 4 * (C * (30 * (260 ^ 4)) ^ d + 1) ^ 3 + 4
  let E := 3 * (32 * d)
  obtain ⟨t, ht, hgap⟩ := exists_pow2_gt_mul_pow A E
  let n := 256 * t ^ 8
  let k := t ^ 2 + 1
  have hk : 1 ≤ k := by omega
  have hval : kripkeValidImp (cliqueColorImp n k) := cliqueColorImp_kripke_valid n k hk
  obtain ⟨π, hlines⟩ := hpoly (cliqueColorImp n k) hval
  have hlb := nmImp_exponential_line_lower_bound ht (Nat.le_refl n) π
  have hnk : n + k + 2 ≤ 260 * t ^ 8 := by
    have ht1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht8 : 1 ≤ t ^ 8 := Nat.one_le_pow 8 t (by omega)
    dsimp only [n, k]
    omega
  have hpow_d : (cliqueColorImp n k).size ^ d ≤ (30 * (260 ^ 4)) ^ d * t ^ (32 * d) := by
    calc (cliqueColorImp n k).size ^ d
        ≤ (30 * (260 ^ 4) * t ^ 32) ^ d := by
          apply Nat.pow_le_pow_left
          have h0 := cliqueColorImp_size_le n k
          have hpow4 : (n + k + 2) ^ 4 ≤ (260 * t ^ 8) ^ 4 := Nat.pow_le_pow_left hnk 4
          have hmul : (260 * t ^ 8) ^ 4 = 260 ^ 4 * t ^ 32 := by ring
          calc (cliqueColorImp n k).size
              ≤ 30 * (n + k + 2) ^ 4 := h0
            _ ≤ 30 * (260 * t ^ 8) ^ 4 := Nat.mul_le_mul_left 30 hpow4
            _ = 30 * (260 ^ 4) * t ^ 32 := by rw [hmul]; ring
      _ = (30 * (260 ^ 4)) ^ d * t ^ (32 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have h1t : 1 ≤ t ^ (32 * d) := Nat.one_le_pow _ _ (by omega)
  have hlines_pow : π.lines + 1 ≤ (C * (30 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d) := by
    calc π.lines + 1
        ≤ C * (cliqueColorImp n k).size ^ d + 1 := Nat.add_le_add_right hlines 1
      _ ≤ C * ((30 * (260 ^ 4)) ^ d * t ^ (32 * d)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C hpow_d) 1
      _ ≤ C * (30 * (260 ^ 4)) ^ d * t ^ (32 * d) + 1 * t ^ (32 * d) := by
          rw [Nat.mul_assoc, Nat.one_mul]; exact Nat.add_le_add_left h1t _
      _ = (C * (30 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d) := by ring
  have hcube : 4 * (π.lines + 1) ^ 3 + 4 ≤ A * t ^ E := by
    have hp3 := Nat.pow_le_pow_left hlines_pow 3
    have hmul3 : ((C * (30 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d)) ^ 3 =
        (C * (30 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [E]; rw [Nat.mul_comm (32 * d) 3]
    have h1E : 1 ≤ t ^ E := Nat.one_le_pow _ _ (by omega)
    calc 4 * (π.lines + 1) ^ 3 + 4
        ≤ 4 * ((C * (30 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E) + 4 := by
          rw [← hmul3]; gcongr
      _ ≤ 4 * (C * (30 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E + 4 * t ^ E := by
          rw [Nat.mul_assoc]; exact Nat.add_le_add_left (by omega) _
      _ = A * t ^ E := by dsimp only [A]; ring
  omega

/-- **Refutation of Polynomial-Size `IPC_→` Claims:**
there do NOT exist constants `C d` such that every Kripke-valid `ImpForm` admits an
`IPCImpFrege []` proof of line count at most `C * φ.size^d`. -/
theorem no_polysize_ipcImpFrege_proofs_for_ipcImp_tautologies :
    ¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCImpFrege [] φ, π.lines ≤ C * φ.size ^ d := by
  rintro ⟨C, d, hpoly⟩
  apply no_polysize_nmImp_proofs_for_ipcImp_tautologies
  refine ⟨9 * C, d, fun φ hval => ?_⟩
  obtain ⟨π, hlines⟩ := hpoly φ hval
  refine ⟨ipcImpFrege_to_nmImpDAG π, Nat.le_trans (ipcImpFrege_to_nmImpDAG_lines_le π) ?_⟩
  calc 9 * π.lines ≤ 9 * (C * φ.size ^ d) := Nat.mul_le_mul_left 9 hlines
    _ = (9 * C) * φ.size ^ d := by ring

end PNP.IntuitionisticFrege



