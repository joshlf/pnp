/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HrubesModalFregeLowerBounds
import PNP.BonetPitassiRazFregeBarrier

/-!
# Unified Non-Classical vs. Classical Frege Frontier Atlas

This module synthesizes the non-classical proof-complexity lower bounds and classical separation
theorems across intuitionistic, modal, and unrestricted classical Frege calculi:

1. **Modal & Intuitionistic Calculi, Kripke Soundness, & Embeddings:**
   - Full Hilbert modal Frege calculi `K-Frege`, `K4-Frege`, `S4-Frege`, and `GL-Frege` with
     `1`-line classical propositional tautologies, Modus Ponens, Necessitation, De Jongh–Sambin
     derivability of `4` in `18` pure `K + GL` lines (`glPure_derives_four`), embeddings
     `K ≤ K4 ≤ GL` and `K4 ≤ S4`, and exact classical box-erasure soundness (`dropBox_sound`)
     contrasted with `gl_dropBox_unsound`.
   - Intuitionistic chain `IPC_→ ≤_p IPC-Frege ≤_p Classical-Frege`
     (`ipcFrege_strictly_p_dominated_by_classicalFrege`).

2. **Monotone Feasible Interpolation & Disjunction Extraction:**
   - Hrubeš's *J. Symbolic Logic* 72(3):941–958 (2007) `32 * (t + 1)^3 + 4` monotone circuit
     interpolation and `6 * t^2 + 4 * t + 2` effective disjunction property for `K-Frege`,
     `K4-Frege`, and `GL-Frege`, alongside *Ann. Pure Appl. Logic* 146(1):72–90 (2007)
     `4 * (t + 1)^3 + 4` disjunction-free monotone interpolation for `NM_IPC` and `NM_→`.

3. **Unconditional Exponential Lower Bounds (`2^{Ω(n^{1/8})}`) Across 8 Non-Classical Systems:**
   - Simultaneous `2^t` (`n ≥ 256 * t^8`, `k = t^2 + 1`) line-count lower bounds across
     `NM_→`, `NM_→*`, `IPC_→`, `IPC-Frege`, `IPC-EF`, `K-Frege`, `K4-Frege`, and `GL-Frege`,
     together with refutations of polynomial-size proof claims across `IPC_→`, `IPC-Frege`,
     `IPC-EF` (lines), `K-Frege`, `K4-Frege`, and `GL-Frege`.

4. **Classical Collapse Speedup & Bonet–Pitassi–Raz Interpolation Horizon:**
   - Unconditional exponential speedup of `Classical-Frege` over both intuitionistic (`cliqueColorImp`)
     and normal modal (`modalCliqueColor.dropBox`) calculi via Excluded Middle and box erasure,
     paired with the Bonet–Pitassi–Raz (2000) Diffie–Hellman cryptographic non-interpolation
     barrier for `NC¹-Frege`, `TreeFrege`, and `DAGFrege` (`feasible_interpolation_horizon_grand_synthesis`).

5. **Master Synthesis Theorem:** `hrubes_nonclassical_frege_frontier_grand_atlas`.

## Main References

* Pavel Hrubeš (2007), "Lower bounds for modal logics", *J. Symbolic Logic* 72(3):941–958,
  `doi:10.2178/jsl/1191333849`.
* Pavel Hrubeš (2007), "A lower bound for intuitionistic logic", *Ann. Pure Appl. Logic*
  146(1):72–90, `doi:10.1016/j.apal.2007.01.001`.
* Maria Luisa Bonet, Toniann Pitassi & Ran Raz (2000), "On interpolation and automatization for
  Frege systems", *SIAM J. Comput.* 29(6):1939–1967.
-/

namespace PNP.Modal

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.IntuitionisticFrege
open PNP.BonetPitassiRazFregeBarrier
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

/-! ## Section 1: Non-Classical Calculi Soundness, Embeddings, & Box Erasure -/

/-- **Pillar 1 — Soundness, Embeddings, De Jongh–Sambin `4`, & `dropBox` Collapse:**
collects general Kripke soundness for `K-Frege`, `K4-Frege`, `S4-Frege`, and `GL-Frege`, line-preserving
embeddings `K ≤ K4 ≤ GL` and `K4 ≤ S4`, the `18`-line pure `K + GL` derivation of `4`, `dropBox`
soundness for `{K, K4, S4}` contrasted with `gl_dropBox_unsound`, and `IPC_→ ≤_p IPC-Frege ≤_p Classical`. -/
theorem nonclassical_proof_calculus_hierarchy_and_semantics :
    (∀ {Γ : List ModalForm} {goal : ModalForm}, KFrege Γ goal → ∀ (M : KripkeModel)
      (w : M.frame.World), (∀ α ∈ Γ, forces M w α) → forces M w goal) ∧
    (∀ {Γ : List ModalForm} {goal : ModalForm}, K4Frege Γ goal → ∀ (M : KripkeModel),
      M.frame.IsTransitive → ∀ (w : M.frame.World), (∀ α ∈ Γ, forces M w α) → forces M w goal) ∧
    (∀ {Γ : List ModalForm} {goal : ModalForm}, S4Frege Γ goal → ∀ (M : KripkeModel),
      M.frame.IsReflexive → M.frame.IsTransitive → ∀ (w : M.frame.World),
      (∀ α ∈ Γ, forces M w α) → forces M w goal) ∧
    (∀ {Γ : List ModalForm} {goal : ModalForm}, GLFrege Γ goal → ∀ (M : KripkeModel),
      M.frame.IsConverseWF → M.frame.IsTransitive → ∀ (w : M.frame.World),
      (∀ α ∈ Γ, forces M w α) → forces M w goal) ∧
    (∀ {Γ : List ModalForm} {goal : ModalForm} (π : KFrege Γ goal),
      (kFrege_to_k4Frege π).lines = π.lines ∧ (kFrege_to_glFrege π).lines = π.lines) ∧
    (∀ {Γ : List ModalForm} {goal : ModalForm} (π : K4Frege Γ goal),
      (k4Frege_to_glFrege π).lines = π.lines ∧ (k4Frege_to_s4Frege π).lines = π.lines) ∧
    (∀ φ : ModalForm, ∃ π : GLFrege [] (.imp (.box φ) (.box (.box φ))),
      π.lines = 18 ∧ ∀ s ∈ π.steps, s.isPureGL = true) ∧
    (∀ {L : ModalLogic}, L ≠ .GL → ∀ {Γ : List ModalForm} {goal : ModalForm},
      ModalFrege L Γ goal → ∀ (ρ : Nat → Bool),
      (∀ α ∈ Γ, α.dropBox.eval ρ = true) → goal.dropBox.eval ρ = true) ∧
    (let φ : ModalForm := .imp (.box (.imp (.box .bot) .bot)) (.box .bot);
      (∃ π : GLFrege [] φ, π.lines = 1) ∧ (∀ ρ : Nat → Bool, φ.dropBox.eval ρ = false)) ∧
    ((∀ {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal),
      ∃ π' : IPCFrege (Γ.map ImpForm.toIPCForm) goal.toIPCForm, π'.lines = π.lines) ∧
    (∀ {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal),
      ∃ π' : ClassicalFrege Γ goal, π'.lines = π.lines ∧ π'.symbolSize = π.symbolSize)) :=
  ⟨fun π M w hΓ => kFrege_sound π M w hΓ,
   fun π M htr w hΓ => k4Frege_sound π M htr w hΓ,
   fun π M href htr w hΓ => s4Frege_sound π M href htr w hΓ,
   fun π M hcwf htr w hΓ => glFrege_sound π M hcwf htr w hΓ,
   fun π => ⟨kFrege_to_k4Frege_lines π, kFrege_to_glFrege_lines π⟩,
   fun π => ⟨k4Frege_to_glFrege_lines π, k4Frege_to_s4Frege_lines π⟩,
   fun φ => ⟨(glPure_derives_four φ).1, (glPure_derives_four φ).2⟩,
   fun {_} hL {_} {_} π ρ hΓ => dropBox_sound hL π ρ hΓ,
   gl_dropBox_unsound,
   ⟨ipcFrege_strictly_p_dominated_by_classicalFrege.1,
    ipcFrege_strictly_p_dominated_by_classicalFrege.2.1⟩⟩

/-! ## Section 2: Monotone Feasible Interpolation & Modal Disjunction Property -/

/-- **Pillar 2 — Monotone Feasible Interpolation & Effective Disjunction Property:**
unifies Hrubeš's `O(t^3)` monotone circuit extraction and `6 * t^2 + 4 * t + 2` effective
disjunction property for `K`, `K4`, and `GL` with disjunction-free monotone feasible interpolation
for `NM_IPC` and `NM_→`. -/
theorem nonclassical_monotone_feasible_interpolation_bridge :
    (∀ {m : Nat} (p q : Fin m → Nat), Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
      (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
      ∀ (π : GLFrege [] (modalSplitGoal p q A B)),
        ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true)) ∧
    (∀ {m : Nat} (p q : Fin m → Nat), Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
      (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
      ∀ (π : K4Frege [] (modalSplitGoal p q A B)),
        ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true)) ∧
    (∀ {m : Nat} (p q : Fin m → Nat), Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
      (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
      ∀ (π : KFrege [] (modalSplitGoal p q A B)),
        ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true)) ∧
    (∀ {A B : ModalForm} (π : GLFrege [] (.or (.box A) (.box B))),
      (∃ σ : GLFrege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ M : FinKripkeModel, M.frame.IsIrreflexive → M.frame.IsTransitive →
          ∀ w, evalModalBool M w (.box A) = true)) ∨
      (∃ σ : GLFrege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ M : FinKripkeModel, M.frame.IsIrreflexive → M.frame.IsTransitive →
          ∀ w, evalModalBool M w (.box B) = true))) ∧
    (∀ {A B : ModalForm} (π : K4Frege [] (.or (.box A) (.box B))),
      (∃ σ : K4Frege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ M : FinKripkeModel, M.frame.IsTransitive → ∀ w, evalModalBool M w (.box A) = true)) ∨
      (∃ σ : K4Frege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ M : FinKripkeModel, M.frame.IsTransitive → ∀ w, evalModalBool M w (.box B) = true))) ∧
    (∀ {A B : ModalForm} (π : KFrege [] (.or (.box A) (.box B))),
      (∃ σ : KFrege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ (M : FinKripkeModel) (w : Fin M.frame.numWorlds),
          evalModalBool M w (.box A) = true)) ∨
      (∃ σ : KFrege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
        (∀ (M : FinKripkeModel) (w : Fin M.frame.numWorlds),
          evalModalBool M w (.box B) = true))) ∧
    (∀ {m : Nat} (p p' : Fin m → Nat), Function.Injective p → (∀ i j : Fin m, p i ≠ p' j) →
      ∀ (α₀ α₁ : IPCForm), (∀ j : Fin m, p' j ∉ α₀.vars) → (∀ i : Fin m, p i ∉ α₁.vars) →
      ∀ (π : NMIPCDAG (ipcSplitHyps p p') (.disj α₀ α₁)),
        ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 4 * (π.lines + 1) ^ 3 + 4 ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true)) ∧
    (∀ {m : Nat} (u : Nat) (p p' : Fin m → Nat),
      Function.Injective p → (∀ i j : Fin m, p i ≠ p' j) →
      (∀ i : Fin m, p i ≠ u) → (∀ j : Fin m, p' j ≠ u) →
      ∀ (α₀ α₁ : ImpForm), u ∉ α₀.vars → u ∉ α₁.vars →
      (∀ j : Fin m, p' j ∉ α₀.vars) → (∀ i : Fin m, p i ∉ α₁.vars) →
      ∀ (π : NMImpDAG [] (impSplitGoal u p p' α₀ α₁)),
        ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 4 * (π.lines + 1) ^ 3 + 4 ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
          (∀ (a : Assignment m) (v : Nat → Bool),
            (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true)) :=
  ⟨fun p q hp hpq A B hA hB hqA hpB π =>
      glFrege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π,
   fun p q hp hpq A B hA hB hqA hpB π =>
      k4Frege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π,
   fun p q hp hpq A B hA hB hqA hpB π =>
      kFrege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π,
   fun π => glFrege_feasible_disjunction π,
   fun π => k4Frege_feasible_disjunction π,
   fun π => kFrege_feasible_disjunction π,
   fun p p' hp hpp' α₀ α₁ hα₀ hα₁ π =>
      nmIPC_monotone_interpolation p p' hp hpp' α₀ α₁ hα₀ hα₁ π,
   fun u p p' hp hpp' hup hup' α₀ α₁ hu₀ hu₁ hα₀ hα₁ π =>
      nmImp_monotone_interpolation u p p' hp hpp' hup hup' α₀ α₁ hu₀ hu₁ hα₀ hα₁ π⟩

/-! ## Section 3: Unconditional Exponential Lower Bounds Across 8 Non-Classical Systems -/

/-- **Pillar 3 — Unified Exponential Lower Bounds (`2^{Ω(n^{1/8})}` Across 8 Calculi):**
establishes simultaneous `2^t` (`t ≥ 2`, `n ≥ 256 * t^8`, `k = t^2 + 1`) lower bounds on
Clique–Coloring proof line counts across `NM_→`, `NM_→*`, `IPC_→`, `IPC-Frege`, `IPC-EF`,
`K-Frege`, `K4-Frege`, and `GL-Frege`, together with polynomial-size refutations across `IPC_→`,
`IPC-Frege`, `IPC-EF`, `K-Frege`, `K4-Frege`, and `GL-Frege`. -/
theorem nonclassical_exponential_lower_bounds_unified :
    (∀ n k : Nat, 1 ≤ k →
      kripkeValidImp (cliqueColorImp n k) ∧
      (cliqueColorImp n k).size ≤ 30 * (n + k + 2) ^ 4 ∧
      Nonempty (KFrege [] (modalCliqueColor n k)) ∧
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w (modalCliqueColor n k)) ∧
      (modalCliqueColor n k).size ≤ 32 * (n + k + 2) ^ 4) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      (∀ π : NMImpDAG [] (cliqueColorImp n (t ^ 2 + 1)),
        2 ^ t ≤ 4 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ d : NMImpTree [] (cliqueColorImp n (t ^ 2 + 1)),
        2 ^ t ≤ 4 * (d.lines + 1) ^ 3 + 4) ∧
      (∀ π : IPCImpFrege [] (cliqueColorImp n (t ^ 2 + 1)),
        2 ^ t ≤ 4 * (9 * π.lines + 1) ^ 3 + 4) ∧
      (∀ π : IPCFrege [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
        2 ^ t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
      (∀ π : IPCEF [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
        2 ^ t ≤ 4 * (55 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
      (∀ π : KFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : K4Frege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : GLFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4)) ∧
    ((¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCImpFrege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCFrege [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCEF [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : KFrege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : K4Frege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : GLFrege [] φ, π.lines ≤ C * φ.size ^ d)) := by
  have himp := excluded_middle_exponential_speedup_atlas
  have hmod := modal_vs_classical_frege_separation
  have hdom := ipcFrege_strictly_p_dominated_by_classicalFrege
  refine ⟨fun n k hk => ?_, fun ht hn => ?_, ?_⟩
  · have hi := himp.2.1 n k hk
    have hm := hmod.1 n k hk
    exact ⟨hi.1, hi.2, hm.1, hm.2.1, hm.2.2⟩
  · have hi := himp.2.2.2 ht hn
    have hm := hmod.2.1 ht hn
    exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, hm.1, hm.2.1, hm.2.2⟩
  · exact ⟨hdom.2.2.2.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2,
      hmod.2.2.2.1, hmod.2.2.2.2.1, hmod.2.2.2.2.2⟩

/-! ## Section 4: Classical Collapse Speedup & Bonet–Pitassi–Raz Interpolation Horizon -/

/-- **Pillar 4 — Classical Collapse Speedup & Bonet–Pitassi–Raz Interpolation Horizon:**
juxtaposes the polynomial-size `ClassicalFrege` proofs of both `cliqueColorImp n k` and
`(modalCliqueColor n k).dropBox` against the positive interpolation systems (`DAGRes`, `Cutting Planes`)
and the cryptographic `DiffieHellmanBitHardness` barrier ruling out feasible interpolation for
`NC¹`-Frege, `TreeFrege`, and unrestricted `DAGFrege`. -/
theorem classical_collapse_and_bpr_interpolation_horizon :
    (∀ n k : Nat, 1 ≤ k →
      ∃ π : ClassicalFrege [] (cliqueColorImp n k).toIPCForm,
        π.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 ∧
        π.symbolSize ≤ 2 ^ 260 * (n + k + 2) ^ 80) ∧
    (∀ n k : Nat, 1 ≤ k →
      ∃ π : ClassicalFrege [] (modalCliqueColor n k).dropBox,
        π.lines ≤ 2 ^ 265 * (n + k + 2) ^ 85 ∧
        π.symbolSize ≤ 2 ^ 535 * (n + k + 2) ^ 172) ∧
    AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA → ∀ π : CPProof S.toCNF,
      let I := PudlakRealMonotoneCore.extractCPRealInterpolant S π
      I.WellFormed ∧ I.size ≤ max 1 (PudlakRealMonotoneCore.maxZLiterals S.clausesA) * π.size + 1 ∧
      PudlakRealMonotoneCore.SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (∃ C₁ C₂ : Nat,
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) := by
  have hbpr := feasible_interpolation_horizon_grand_synthesis
  exact ⟨excluded_middle_exponential_speedup_atlas.2.2.1,
   modal_vs_classical_frege_separation.2.2.1,
   hbpr.1,
   hbpr.2.1,
   hbpr.2.2.2.1⟩

/-! ## Section 5: Grand Frontier Synthesis Theorem -/

/-- **Hrubeš Non-Classical Frege Frontier Grand Atlas:**
unified theorem bundling:
1. Modal (`K`, `K4`, `S4`, `GL`) & intuitionistic calculi semantics, embeddings, De Jongh–Sambin `4`,
   and `dropBox` classical collapse (`nonclassical_proof_calculus_hierarchy_and_semantics`);
2. Monotone feasible interpolation & effective disjunction property across modal and disjunction-free
   intuitionistic calculi (`nonclassical_monotone_feasible_interpolation_bridge`);
3. Unconditional `2^{Ω(n^{1/8})}` lower bounds across 8 non-classical proof systems and refutations of
   polynomial-size claims (`nonclassical_exponential_lower_bounds_unified`);
4. Classical polynomial speedup on both `cliqueColorImp` and `(modalCliqueColor).dropBox` alongside the
   Bonet–Pitassi–Raz Diffie–Hellman interpolation barrier (`classical_collapse_and_bpr_interpolation_horizon`). -/
theorem hrubes_nonclassical_frege_frontier_grand_atlas :
    (∀ {Γ : List ModalForm} {goal : ModalForm}, GLFrege Γ goal → ∀ (M : KripkeModel),
      M.frame.IsConverseWF → M.frame.IsTransitive → ∀ (w : M.frame.World),
      (∀ α ∈ Γ, forces M w α) → forces M w goal) ∧
    (∀ φ : ModalForm, ∃ π : GLFrege [] (.imp (.box φ) (.box (.box φ))),
      π.lines = 18 ∧ ∀ s ∈ π.steps, s.isPureGL = true) ∧
    (∀ {L : ModalLogic}, L ≠ .GL → ∀ {Γ : List ModalForm} {goal : ModalForm},
      ModalFrege L Γ goal → ∀ (ρ : Nat → Bool),
      (∀ α ∈ Γ, α.dropBox.eval ρ = true) → goal.dropBox.eval ρ = true) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      (∀ π : NMImpDAG [] (cliqueColorImp n (t ^ 2 + 1)),
        2 ^ t ≤ 4 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : IPCFrege [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
        2 ^ t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
      (∀ π : IPCEF [] (cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
        2 ^ t ≤ 4 * (55 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
      (∀ π : KFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : K4Frege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : GLFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4)) ∧
    ((¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : KFrege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : K4Frege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : GLFrege [] φ, π.lines ≤ C * φ.size ^ d)) ∧
    (∀ n k : Nat, 1 ≤ k →
      (∃ π : ClassicalFrege [] (cliqueColorImp n k).toIPCForm,
        π.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 ∧
        π.symbolSize ≤ 2 ^ 260 * (n + k + 2) ^ 80) ∧
      (∃ π : ClassicalFrege [] (modalCliqueColor n k).dropBox,
        π.lines ≤ 2 ^ 265 * (n + k + 2) ^ 85 ∧
        π.symbolSize ≤ 2 ^ 535 * (n + k + 2) ^ 172)) ∧
    (∃ C₁ C₂ : Nat,
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) := by
  have hp1 := nonclassical_proof_calculus_hierarchy_and_semantics
  have hp3 := nonclassical_exponential_lower_bounds_unified
  have hp4 := classical_collapse_and_bpr_interpolation_horizon
  refine ⟨hp1.2.2.2.1, hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.1, fun ht hn => ?_, ?_, fun n k hk => ?_, hp4.2.2.2.2⟩
  · have h8 := hp3.2.1 ht hn
    exact ⟨h8.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2⟩
  · exact ⟨hp3.2.2.2.2.2.1, hp3.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2⟩
  · exact ⟨hp4.1 n k hk, hp4.2.1 n k hk⟩

end PNP.Modal
