/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClassicalFregeAndBussTranslation
import PNP.IntuitionisticFregeLowerBounds
import PNP.BussFregePHPPolyProof

/-!
# Strict Separation of Intuitionistic and Classical Frege (`IPC_→ ≤_p IPC-Frege ⊊_p Classical-Frege`)

This module combines the unconditional `2^{n^{Ω(1)}}` intuitionistic Frege lower bounds on
the purely implicational Clique–Coloring tautologies `Φ_{n, k}` (`PNP.IntuitionisticFregeLowerBounds`),
Buss's polynomial-size `PK`-Frege refutations of the pigeonhole principle `phpCNF (k - 1)`
(`PNP.BussFregePHPPolyProof`), and the polynomial simulation of `FregeDerivation` inside Hilbert
`ClassicalFrege` (`PNP.ClassicalFregeAndBussTranslation`) to establish:

1. **Polynomial-Size `Classical-Frege` Proofs of `Φ_{n, k}` (`cliqueColorImp_classicalFrege_poly_proof`):**
   - For every `n : Nat` and `1 ≤ k`, `ClassicalFrege [] (cliqueColorImp n k).toIPCForm` admits
     an explicit proof of line count and symbol size at most `2^260 * (n + k + 2)^80`.
   - Uses Buss's `FregeRefutation (phpCNF (k - 1))` substituted along the composite matrix
     `M_{a, l} := ⋁_{i < n} (r_{a, i} ∧ q_{i, l})`, eliminating `p_e ∨ p'_e`, `α_{n, k}`, and
     `β_{n, k}` via `cfSplitLem`, `cfNegWrapExtract`, `cfNegTotElim`, and `cfImpNegToDisjNeg`.

2. **Strict `p`-Domination (`ipcFrege_strictly_p_dominated_by_classicalFrege`):**
   - `IPC_→ ≤_p IPC-Frege ≤_p Classical-Frege` (`ipcImpFrege_to_ipcFrege`,
     `ipcFrege_to_classicalFrege`), while no polynomial-size `NM_→`, `IPC_→`, `IPC-Frege`, or
     line-count `IPC-EF` system can simulate `Classical-Frege` on `KripkeValidImp` formulas.

3. **Exponential Speedup Atlas (`excluded_middle_exponential_speedup_atlas`):**
   - Summarizes the `2^{n^{Ω(1)}}` separation induced by the excluded-middle schema `α ∨ ¬α`.

## Attribution & References

- `FormalizedFormalLogic/Foundation` formalizes intuitionistic and classical propositional Hilbert
  entailment without proof-length complexity bounds; `cslib-frontier` formalizes classical
  propositional Frege (`Logics/Propositional/Frege.lean`) and monotone clique lower bounds.
- Primary proof-complexity sources: Buss (1987), *J. Symb. Logic* 52(4):916–927 (`phpCNF`
  polynomial Frege proofs); Hrubeš (2007), *APAL* 146(1):72–90 and *IPL* 103(3):83–87;
  Jeřábek (2009), *APAL* 160(1):1–19 and (2025), *BSL* 31(1), `arXiv:2303.15090`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IntuitionisticFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Formula Translations, Bounded Environment Builder, & Implication Padding -/

/-- Translating `ImpForm` via `ImpForm.toIPCForm` preserves syntactic formula size identically. -/
@[simp] theorem toIPCForm_size (φ : ImpForm) : φ.toIPCForm.size = φ.size := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [ImpForm.toIPCForm, IPCForm.size, ImpForm.size, ih₁, ih₂]

private theorem foldr_imp_eq_impChain_sep :
    ∀ (Δ : List ImpForm) (γ : ImpForm), Δ.foldr ImpForm.imp γ = impChain Δ γ
  | [], _ => rfl
  | δ :: Δ, γ => by rw [List.foldr_cons, impChain_cons, foldr_imp_eq_impChain_sep Δ γ]

private theorem sum_map_le_mul_of_le {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (hM : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hM x List.mem_cons_self
      have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private def ofFnBranch {α : Type} [DecidableEq α] {m : Nat} {f : Fin m → α}
    {P : α → Type} (g : ∀ i : Fin m, P (f i)) :
    ∀ x ∈ List.ofFn f, P x := fun x hx =>
  match hf : (List.finRange m).find? (fun i => decide (f i = x)) with
  | some i =>
      have heq : f i = x := of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
      heq ▸ g i
  | none =>
      False.elim (by
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
        have hbad := List.find?_eq_none.mp hf i (List.mem_finRange i)
        simp [hi] at hbad)

private def impSplitHypsIPC (n : Nat) : List IPCForm :=
  List.ofFn (fun e : Fin (n * n) =>
    IPCForm.imp (.imp (.var (ccPVar n e)) (.var ccUVar))
      (.imp (.imp (.var (ccP'Var n e)) (.var ccUVar)) (.var ccUVar)))

private def cliqueColorHypsIPC (n m : Nat) : List IPCForm :=
  impSplitHypsIPC n ++
    [.imp (alphaColoringImp n (m + 1)).toIPCForm (.var ccUVar),
     .imp (betaCliqueImp n (m + 1)).toIPCForm (.var ccUVar)]

private theorem cliqueColorImp_toIPCForm_eq (n m : Nat) :
    (cliqueColorImp n (m + 1)).toIPCForm =
      ipcImpChain (cliqueColorHypsIPC n m) (.var ccUVar) := by
  dsimp only [cliqueColorImp, impSplitGoal]
  rw [foldr_imp_eq_impChain_sep, toIPCForm_impChain]
  have hmap : (List.ofFn (fun i : Fin (n * n) =>
      (ImpForm.var (ccPVar n i) |>.imp (.var ccUVar)).imp
        ((ImpForm.var (ccP'Var n i) |>.imp (.var ccUVar)).imp (.var ccUVar)))).map
      ImpForm.toIPCForm = impSplitHypsIPC n := by
    simp only [impSplitHypsIPC, List.map_ofFn]
    rfl
  rw [hmap]
  simp only [cliqueColorHypsIPC, ipcImpChain_append, ipcImpChain_cons, ipcImpChain_nil,
    ImpForm.toIPCForm]

private theorem cliqueColorHypsIPC_length (n m : Nat) :
    (cliqueColorHypsIPC n m).length = n * n + 2 := by
  simp [cliqueColorHypsIPC, impSplitHypsIPC]

private theorem impSplitHypsIPC_size_le (n : Nat) :
    (impSplitHypsIPC n).length ≤ n * n ∧
    ∀ φ ∈ impSplitHypsIPC n, φ.size ≤ 9 := by
  refine ⟨by simp [impSplitHypsIPC], fun φ hφ => ?_⟩
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hφ
  simp [IPCForm.size]

private theorem impSize_impChain_eq :
    ∀ (Δ : List ImpForm) (γ : ImpForm),
      (impChain Δ γ).size = (Δ.map (fun δ => 1 + δ.size)).sum + γ.size
  | [], _ => by simp [impChain]
  | δ :: Δ, γ => by
      simp only [impChain_cons, ImpForm.size, List.map_cons, List.sum_cons,
        impSize_impChain_eq Δ γ]
      omega

/-- Helper bound `n^i * m^j ≤ (n + m + 3)^4` via monotonicity of multiplication and powers. -/
private theorem nat_pow4_bound_aux (n m a b : Nat) (ha : a ≤ n + m + 3) (hb : b ≤ n + m + 3) :
    a * b ≤ (n + m + 3) ^ 2 :=
  calc a * b ≤ (n + m + 3) * (n + m + 3) := Nat.mul_le_mul ha hb
    _ = (n + m + 3) ^ 2 := by ring

private theorem cliqueColorHypsIPC_item_size_le (n m : Nat) :
    ∀ φ ∈ cliqueColorHypsIPC n m, φ.size ≤ 35 * (n + m + 3) ^ 4 := by
  intro φ hφ
  have hpow : 1 ≤ (n + m + 3) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  rcases List.mem_append.mp hφ with hsp | htail
  · have h9 := (impSplitHypsIPC_size_le n).2 φ hsp
    omega
  · have hcc := cliqueColorImp_size_le n (m + 1)
    have h1 : n + (m + 1) + 2 = n + m + 3 := by omega
    rw [h1] at hcc
    have hcc_bd : (alphaColoringImp n (m + 1)).size + (betaCliqueImp n (m + 1)).size ≤
        (cliqueColorImp n (m + 1)).size := by
      dsimp only [cliqueColorImp, impSplitGoal]
      rw [foldr_imp_eq_impChain_sep, impSize_impChain_eq]
      simp only [ImpForm.size]
      omega
    rcases List.mem_cons.mp htail with rfl | htail2
    · simp only [IPCForm.size, toIPCForm_size]; omega
    · rcases List.mem_cons.mp htail2 with rfl | hnil
      · simp only [IPCForm.size, toIPCForm_size]; omega
      · exact False.elim (List.not_mem_nil hnil)

private theorem cliqueColorHypsIPC_andList_size_le (n m : Nat) :
    (ipcAndList (cliqueColorHypsIPC n m)).size ≤ 100 * (n + m + 3) ^ 6 := by
  rw [ipcAndList_size_eq]
  have hlen : (cliqueColorHypsIPC n m).length = n * n + 2 := cliqueColorHypsIPC_length n m
  have hsum : ((cliqueColorHypsIPC n m).map (fun x => x.size + 1)).sum ≤
      (n * n + 2) * (35 * (n + m + 3) ^ 4 + 1) := by
    rw [← hlen]
    refine sum_map_le_mul_of_le _ _ _ (fun x hx => ?_)
    have h1 := cliqueColorHypsIPC_item_size_le n m x hx
    omega
  have hn2 : n * n + 2 ≤ (n + m + 3) ^ 2 := by
    have hsq : (n + m + 3) ^ 2 = n * n + 2 * n * m + m * m + 6 * n + 6 * m + 9 := by ring
    omega
  have hpow4 : 1 ≤ (n + m + 3) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hprod : (n * n + 2) * (35 * (n + m + 3) ^ 4 + 1) ≤
      (n + m + 3) ^ 2 * (36 * (n + m + 3) ^ 4) := Nat.mul_le_mul hn2 (by omega)
  have hrhs : (n + m + 3) ^ 2 * (36 * (n + m + 3) ^ 4) = 36 * (n + m + 3) ^ 6 := by ring
  have hpow6_pos : 1 ≤ (n + m + 3) ^ 6 := Nat.one_le_pow 6 _ (by omega)
  omega

/-- Prepend a list of antecedents `Hs` to `p : ClassicalFrege Γ G` by repeated `cfImpConst`. -/
private def cfImpConstList {Γ : List IPCForm} {G : IPCForm} (p : ClassicalFrege Γ G) :
    (Hs : List IPCForm) →
      { q : ClassicalFrege Γ (ipcImpChain Hs G) //
        q.lines = p.lines + 2 * Hs.length ∧
        ∀ M : Nat, cfMaxSizeBound p M →
          (∀ h ∈ Hs, h.size ≤ M) → (ipcImpChain Hs G).size ≤ M →
          cfMaxSizeBound q (4 * M + 4) }
  | [] => ⟨p, by simp, fun _ hp _ _ => cfMaxSizeBound.mono (by omega) hp⟩
  | h :: Hs =>
      let ih := cfImpConstList p Hs
      let q : ClassicalFrege Γ (.imp h (ipcImpChain Hs G)) := cfImpConst h ih.1
      have hql : q.lines = p.lines + 2 * (h :: Hs).length := by
        have h1 := ih.2.1
        dsimp only [q]
        rw [cfImpConst_lines, List.length_cons]
        omega
      ⟨q, hql, fun M hp hHs hG => by
        have hch : (ipcImpChain Hs G).size ≤ (ipcImpChain (h :: Hs) G).size := by
          simp [ipcImpChain, IPCForm.size]
        have hihM := ih.2.2 M hp (fun z hz => hHs z (List.mem_cons_of_mem _ hz)) (Nat.le_trans hch hG)
        have hbound : 2 * (ipcImpChain Hs G).size + h.size + 3 ≤ 4 * M + 4 := by
          have hh := hHs h List.mem_cons_self
          omega
        exact cfImpConst_maxSize h hihM hbound⟩

/-- Bounded environment accumulator collecting derivations for a list of `Clause`s onto a valid
prefix trace while tracking exact step-count bounds. -/
private def cfBuildPhpEnv {Γ : List IPCForm} {nv : Nat} (τ : Fin nv → IPCForm)
    (M L_cl : Nat) :
    (cs : List (Clause nv)) →
    (hproofs : ∀ c ∈ cs,
      { p : ClassicalFrege Γ (seqToIPC τ ⟨[], [clauseToAC02 c]⟩) //
        p.lines ≤ L_cl ∧ cfMaxSizeBound p M }) →
    (acc : List ClassicalFregeStep) →
    (hacc : cfStepsValid Γ [] acc = true) →
    (hM_acc : ∀ φ ∈ cfRun [] acc, φ.size ≤ M) →
    (env : List (IPCForm × Nat)) →
    (henv : ∀ q ∈ env, q.2 < acc.length ∧ (cfRun [] acc).getD q.2 .bot = q.1) →
    { out : List ClassicalFregeStep × List (IPCForm × Nat) //
      cfStepsValid Γ [] out.1 = true ∧
      out.1.length ≤ acc.length + cs.length * L_cl ∧
      (∀ φ ∈ cfRun [] out.1, φ.size ≤ M) ∧
      (∀ q ∈ out.2, q.2 < out.1.length ∧ (cfRun [] out.1).getD q.2 .bot = q.1) ∧
      (∀ c ∈ cs, seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ out.2.map Prod.fst) ∧
      ∀ q ∈ env, q ∈ out.2 }
  | [] => fun _ acc hacc hM_acc env henv =>
      ⟨(acc, env), hacc, by simp, hM_acc, henv,
        fun _ h => False.elim (List.not_mem_nil h), fun _ h => h⟩
  | c :: rest => fun hproofs acc hacc hM_acc env henv =>
      let pc := hproofs c List.mem_cons_self
      let p := pc.1
      have hpl := pc.2.1
      have hpM := pc.2.2
      have hsh := shiftCF_inv Γ (cfRun [] acc) p.steps [] p.valid
      have hlen0 : (cfRun [] acc).length = acc.length := by
        rw [cfRun_length, List.length_nil, Nat.zero_add]
      let acc' := acc ++ p.steps.map (shiftCFStep acc.length)
      have hacc'_v : cfStepsValid Γ [] acc' = true := by
        rw [show acc' = acc ++ p.steps.map (shiftCFStep acc.length) from rfl,
          cfStepsValid_append, hacc, Bool.true_and]
        simpa [hlen0] using hsh.1
      have hrun' : cfRun [] acc' = cfRun [] acc ++ cfRun [] p.steps := by
        rw [show acc' = acc ++ p.steps.map (shiftCFStep acc.length) from rfl, cfRun_append]
        simpa [hlen0] using hsh.2
      have hM_acc' : ∀ φ ∈ cfRun [] acc', φ.size ≤ M := by
        intro φ hφ
        rw [hrun', List.mem_append] at hφ
        exact hφ.elim (hM_acc φ) (hpM φ)
      have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
      have hlen' : acc'.length = acc.length + p.steps.length := by simp [acc']
      have hlast_lt' : acc'.length - 1 < acc'.length := by omega
      have hlast_f' : (cfRun [] acc').getD (acc'.length - 1) .bot =
          seqToIPC τ ⟨[], [clauseToAC02 c]⟩ := by
        rw [hrun', hlen', show acc.length + p.steps.length - 1 =
            acc.length + (p.steps.length - 1) from by omega,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega),
          hlen0, show acc.length + (p.steps.length - 1) - acc.length = p.steps.length - 1 from by omega,
          ← List.getD_eq_getElem?_getD]
        exact p.last_form
      let env' := (seqToIPC τ ⟨[], [clauseToAC02 c]⟩, acc'.length - 1) :: env
      have henv' : ∀ q ∈ env', q.2 < acc'.length ∧ (cfRun [] acc').getD q.2 .bot = q.1 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hlast_lt', hlast_f'⟩
        · obtain ⟨h1, h2⟩ := henv q hq'
          refine ⟨by omega, ?_⟩
          rw [hrun', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen0 ▸ h1),
            ← List.getD_eq_getElem?_getD]
          exact h2
      let ih := cfBuildPhpEnv τ M L_cl rest
        (fun d hd => hproofs d (List.mem_cons_of_mem _ hd)) acc' hacc'_v hM_acc' env' henv'
      ⟨ih.1, ih.2.1,
        by
          have hps : p.steps.length = p.lines := rfl
          have hpl' : p.lines ≤ L_cl := hpl
          have h1 : ih.1.1.length ≤ acc.length + p.lines + rest.length * L_cl :=
            calc ih.1.1.length ≤ acc'.length + rest.length * L_cl := ih.2.2.1
              _ = acc.length + p.lines + rest.length * L_cl := by
                  dsimp only [acc']; rw [List.length_append, List.length_map, hps, Nat.add_assoc]
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega,
        ih.2.2.2.1, ih.2.2.2.2.1,
        fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_map.mpr
              ⟨(_, acc'.length - 1), ih.2.2.2.2.2.2 _ List.mem_cons_self, rfl⟩
          · exact ih.2.2.2.2.2.1 d hd',
        fun q hq => ih.2.2.2.2.2.2 q (List.mem_cons_of_mem _ hq)⟩

/-! ## Section 2: Composite Pigeonhole Matrix `phpMatIPC` & Hypothesis Extraction -/

/-- Composite pigeonhole cell `M_{a, l} := ⋁_{i < n} (r_{a, i} ∧ q_{i, l})` over `IPCForm`. -/
def phpMatIPC (n m : Nat) (a : Fin (m + 1)) (l : Fin m) : IPCForm :=
  ipcOrList (List.ofFn (fun i : Fin n =>
    IPCForm.conj (.var (ccRVar n (m + 1) a i)) (.var (ccQVar n (m + 1) i l))))

/-- Substitution mapping `phpVar m a l` to `phpMatIPC n m a l`. -/
def phpVarMap (n m : Nat) (v : Fin ((m + 1) * m)) : IPCForm :=
  let pr := decodePhpVar m v
  phpMatIPC n m pr.1 pr.2

@[simp] private theorem phpVarMap_phpVar (n m : Nat) (a : Fin (m + 1)) (l : Fin m) :
    phpVarMap n m (phpVar m a l) = phpMatIPC n m a l := by
  dsimp only [phpVarMap]
  have h := phpVar_decodePhpVar m (phpVar m a l)
  obtain ⟨h1, h2⟩ := phpVar_inj h
  rw [h1, h2]

private theorem phpMatIPC_size_le (n m : Nat) (a : Fin (m + 1)) (l : Fin m) :
    (phpMatIPC n m a l).size ≤ 4 * n + 1 := by
  dsimp only [phpMatIPC]
  rw [ipcOrList_size_eq]
  have hsum := sum_map_le_mul_of_le (List.ofFn (fun i : Fin n =>
      IPCForm.conj (.var (ccRVar n (m + 1) a i)) (.var (ccQVar n (m + 1) i l))))
    (fun x => x.size + 1) 4 (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      simp [IPCForm.size])
  simp only [List.length_ofFn] at hsum
  omega

private theorem phpVarMap_size_le (n m : Nat) (v : Fin ((m + 1) * m)) :
    (phpVarMap n m v).size ≤ 4 * n + 1 :=
  phpMatIPC_size_le n m _ _

private theorem alphaColoring_toIPCForm_eq (n m : Nat) :
    (alphaColoringImp n (m + 1)).toIPCForm =
      ipcImpChain ((colorTotHyps n (m + 1) ++ colorEdgeHyps n (m + 1)).map ImpForm.toIPCForm)
        (.var ccVVar) := by
  simp [alphaColoringImp, toIPCForm_impChain, ImpForm.toIPCForm]

private theorem betaClique_toIPCForm_eq (n m : Nat) :
    (betaCliqueImp n (m + 1)).toIPCForm =
      ipcImpChain
        ((cliqueTotHyps n (m + 1) ++ cliqueInjHyps n (m + 1) ++ cliqueEdgeHyps n (m + 1)).map
          ImpForm.toIPCForm)
        (.var ccWVar) := by
  simp [betaCliqueImp, toIPCForm_impChain, ImpForm.toIPCForm]

private theorem colorTotHyps_mem_toIPC (n m : Nat) (i : Fin n) :
    ipcImpChain
        ((List.ofFn (fun l : Fin m => IPCForm.var (ccQVar n (m + 1) i l))).map
          (fun x => .imp x (.var ccVVar))) (.var ccVVar) ∈
      (colorTotHyps n (m + 1) ++ colorEdgeHyps n (m + 1)).map ImpForm.toIPCForm := by
  have hm_eq : (m + 1) - 1 = m := Nat.succ_sub_one m
  refine List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  rw [toIPCForm_impChain]
  simp only [List.map_ofFn, hm_eq]
  rfl

private theorem colorEdgeHyps_mem_toIPC (n m : Nat) (i₁ i₂ : Fin n) (hne : i₁ ≠ i₂) (l : Fin m) :
    IPCForm.imp (.var (ccQVar n (m + 1) i₁ l))
        (.imp (.var (ccQVar n (m + 1) i₂ l))
          (.imp (.var (ccPVar n (edgeVar n i₁ i₂))) (.var ccVVar))) ∈
      (colorTotHyps n (m + 1) ++ colorEdgeHyps n (m + 1)).map ImpForm.toIPCForm := by
  let e := edgeVar n i₁ i₂
  have hsrc : edgeSrc e = i₁ := edgeSrc_edgeVar i₁ i₂
  have hdst : edgeDst e = i₂ := edgeDst_edgeVar i₁ i₂
  have hne_e : edgeSrc e ≠ edgeDst e := by rw [hsrc, hdst]; exact hne
  have hm_eq : (m + 1) - 1 = m := Nat.succ_sub_one m
  let l' : Fin ((m + 1) - 1) := Fin.cast hm_eq.symm l
  have hl' : l'.1 = l.1 := rfl
  have hmemE : (ImpForm.var (ccQVar n (m + 1) (edgeSrc e) l')).imp
      ((ImpForm.var (ccQVar n (m + 1) (edgeDst e) l')).imp
        ((ImpForm.var (ccPVar n e)).imp (.var ccVVar))) ∈ colorEdgeHyps n (m + 1) := by
    rw [colorEdgeHyps, List.mem_flatMap]
    refine ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true hne_e⟩, ?_⟩
    exact List.mem_map.mpr ⟨l', List.mem_finRange l', rfl⟩
  refine List.mem_map.mpr ⟨_, List.mem_append_right _ hmemE, ?_⟩
  have hq1 : ccQVar n (m + 1) (edgeSrc e) l' = ccQVar n (m + 1) i₁ l := by
    simp [ccQVar, hsrc, hl']
  have hq2 : ccQVar n (m + 1) (edgeDst e) l' = ccQVar n (m + 1) i₂ l := by
    simp [ccQVar, hdst, hl']
  simp only [ImpForm.toIPCForm, hq1, hq2, e]

private theorem cliqueTotHyps_mem_toIPC (n m : Nat) (a : Fin (m + 1)) :
    ipcImpChain
        ((List.ofFn (fun i : Fin n => IPCForm.var (ccRVar n (m + 1) a i))).map
          (fun x => .imp x (.var ccWVar))) (.var ccWVar) ∈
      (cliqueTotHyps n (m + 1) ++ cliqueInjHyps n (m + 1) ++ cliqueEdgeHyps n (m + 1)).map
        ImpForm.toIPCForm := by
  refine List.mem_map.mpr
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩)), ?_⟩
  rw [toIPCForm_impChain]
  simp only [List.map_ofFn]
  rfl

private theorem cliqueInjHyps_mem_toIPC (n m : Nat) {a₁ a₂ : Fin (m + 1)} (hlt : a₁.1 < a₂.1)
    (i : Fin n) :
    IPCForm.imp (.var (ccRVar n (m + 1) a₁ i))
        (.imp (.var (ccRVar n (m + 1) a₂ i)) (.var ccWVar)) ∈
      (cliqueTotHyps n (m + 1) ++ cliqueInjHyps n (m + 1) ++ cliqueEdgeHyps n (m + 1)).map
        ImpForm.toIPCForm := by
  have hmemI : (ImpForm.var (ccRVar n (m + 1) a₁ i)).imp
      ((ImpForm.var (ccRVar n (m + 1) a₂ i)).imp (.var ccWVar)) ∈ cliqueInjHyps n (m + 1) := by
    rw [cliqueInjHyps, List.mem_flatMap]
    refine ⟨a₁, List.mem_finRange a₁, List.mem_flatMap.mpr ⟨a₂, List.mem_finRange a₂, ?_⟩⟩
    simp only [hlt, ↓reduceIte]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  refine List.mem_map.mpr
    ⟨_, List.mem_append_left _ (List.mem_append_right _ hmemI), rfl⟩

private theorem cliqueEdgeHyps_mem_toIPC (n m : Nat) {a₁ a₂ : Fin (m + 1)} (hne : a₁ ≠ a₂)
    (i₁ i₂ : Fin n) :
    IPCForm.imp (.var (ccRVar n (m + 1) a₁ i₁))
        (.imp (.var (ccRVar n (m + 1) a₂ i₂))
          (.imp (.var (ccP'Var n (edgeVar n i₁ i₂))) (.var ccWVar))) ∈
      (cliqueTotHyps n (m + 1) ++ cliqueInjHyps n (m + 1) ++ cliqueEdgeHyps n (m + 1)).map
        ImpForm.toIPCForm := by
  let e := edgeVar n i₁ i₂
  have hsrc : edgeSrc e = i₁ := edgeSrc_edgeVar i₁ i₂
  have hdst : edgeDst e = i₂ := edgeDst_edgeVar i₁ i₂
  have hmemE : (ImpForm.var (ccRVar n (m + 1) a₁ (edgeSrc e))).imp
      ((ImpForm.var (ccRVar n (m + 1) a₂ (edgeDst e))).imp
        ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar))) ∈ cliqueEdgeHyps n (m + 1) := by
    rw [cliqueEdgeHyps, List.mem_flatMap]
    refine ⟨a₁, List.mem_finRange a₁, List.mem_flatMap.mpr ⟨a₂, List.mem_finRange a₂, ?_⟩⟩
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
  refine List.mem_map.mpr ⟨_, List.mem_append_right _ hmemE, ?_⟩
  simp only [ImpForm.toIPCForm, hsrc, hdst, e]

/-! ## Section 3: Polynomial `ClassicalFrege` Proofs of `phpCNF m` Clauses under `phpVarMap` -/

private structure CCContextProofs (Γ : List IPCForm) (n m M : Nat) where
  pnV : ClassicalFrege Γ (.imp (.var ccVVar) .bot)
  pnW : ClassicalFrege Γ (.imp (.var ccWVar) .bot)
  splitPair : ∀ e : Fin (n * n),
    ClassicalFrege Γ (.disj (.var (ccPVar n e)) (.var (ccP'Var n e)))
  colorTot : ∀ i : Fin n,
    ClassicalFrege Γ (ipcOrList (List.ofFn (fun l : Fin m => .var (ccQVar n (m + 1) i l))))
  colorEdge : ∀ (i₁ i₂ : Fin n), i₁ ≠ i₂ → ∀ l : Fin m,
    ClassicalFrege Γ (.imp (.var (ccQVar n (m + 1) i₁ l))
      (.imp (.var (ccQVar n (m + 1) i₂ l)) (.imp (.var (ccPVar n (edgeVar n i₁ i₂))) (.var ccVVar))))
  cliqueTot : ∀ a : Fin (m + 1),
    ClassicalFrege Γ (ipcOrList (List.ofFn (fun i : Fin n => .var (ccRVar n (m + 1) a i))))
  cliqueInj : ∀ {a₁ a₂ : Fin (m + 1)}, a₁.1 < a₂.1 → ∀ i : Fin n,
    ClassicalFrege Γ (.imp (.var (ccRVar n (m + 1) a₁ i))
      (.imp (.var (ccRVar n (m + 1) a₂ i)) (.var ccWVar)))
  cliqueEdge : ∀ {a₁ a₂ : Fin (m + 1)}, a₁ ≠ a₂ → ∀ i₁ i₂ : Fin n,
    ClassicalFrege Γ (.imp (.var (ccRVar n (m + 1) a₁ i₁))
      (.imp (.var (ccRVar n (m + 1) a₂ i₂))
        (.imp (.var (ccP'Var n (edgeVar n i₁ i₂))) (.var ccWVar))))
  pnV_lines : pnV.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  pnV_sz : cfMaxSizeBound pnV M
  pnW_lines : pnW.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  pnW_sz : cfMaxSizeBound pnW M
  splitPair_lines : ∀ e, (splitPair e).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  splitPair_sz : ∀ e, cfMaxSizeBound (splitPair e) M
  colorTot_lines : ∀ i, (colorTot i).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  colorTot_sz : ∀ i, cfMaxSizeBound (colorTot i) M
  colorEdge_lines : ∀ i₁ i₂ h l, (colorEdge i₁ i₂ h l).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  colorEdge_sz : ∀ i₁ i₂ h l, cfMaxSizeBound (colorEdge i₁ i₂ h l) M
  cliqueTot_lines : ∀ a, (cliqueTot a).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  cliqueTot_sz : ∀ a, cfMaxSizeBound (cliqueTot a) M
  cliqueInj_lines : ∀ {a₁ a₂ : Fin (m + 1)} (h : a₁.1 < a₂.1) (i : Fin n),
    (cliqueInj h i).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  cliqueInj_sz : ∀ {a₁ a₂ : Fin (m + 1)} (h : a₁.1 < a₂.1) (i : Fin n),
    cfMaxSizeBound (cliqueInj h i) M
  cliqueEdge_lines : ∀ {a₁ a₂ : Fin (m + 1)} (h : a₁ ≠ a₂) (i₁ i₂ : Fin n),
    (cliqueEdge h i₁ i₂).lines ≤ 2 ^ 30 * (n + m + 3) ^ 8
  cliqueEdge_sz : ∀ {a₁ a₂ : Fin (m + 1)} (h : a₁ ≠ a₂) (i₁ i₂ : Fin n),
    cfMaxSizeBound (cliqueEdge h i₁ i₂) M

private def buildCCContextProofs (n m : Nat) :
    let Γ₁ : List IPCForm := [.imp (.var ccUVar) .bot, ipcAndList (cliqueColorHypsIPC n m)]
    let M₁ : Nat := 2 ^ 28 * (n + m + 3) ^ 6
    CCContextProofs Γ₁ n m M₁ := by
  intro Γ₁ M₁
  let C : IPCForm := ipcAndList (cliqueColorHypsIPC n m)
  have hC_mem : C ∈ Γ₁ := by simp [Γ₁, C]
  have hU_mem : IPCForm.imp (.var ccUVar) .bot ∈ Γ₁ := by simp [Γ₁]
  let pC : ClassicalFrege Γ₁ C := cfHyp hC_mem
  let pNotU : ClassicalFrege Γ₁ (.imp (.var ccUVar) .bot) := cfHyp hU_mem
  have hC_sz : C.size ≤ 100 * (n + m + 3) ^ 6 := cliqueColorHypsIPC_andList_size_le n m
  have hHs_len : (cliqueColorHypsIPC n m).length = n * n + 2 := cliqueColorHypsIPC_length n m
  have hpow6 : 1 ≤ (n + m + 3) ^ 6 := Nat.one_le_pow 6 _ (by omega)
  have hpow4 : 1 ≤ (n + m + 3) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hM_base : 2 ^ 15 * (C.size + 50) ≤ M₁ := by
    dsimp only [M₁]
    have hlt : 2 ^ 15 * (100 * (n + m + 3) ^ 6 + 50) ≤ 2 ^ 28 * (n + m + 3) ^ 6 := by
      calc 2 ^ 15 * (100 * (n + m + 3) ^ 6 + 50)
          ≤ 2 ^ 15 * (150 * (n + m + 3) ^ 6) := by omega
        _ = (2 ^ 15 * 150) * (n + m + 3) ^ 6 := by ring
        _ ≤ 2 ^ 28 * (n + m + 3) ^ 6 := Nat.mul_le_mul_right _ (by decide)
    omega
  have hpC_sz : cfMaxSizeBound pC M₁ := cfHyp_maxSize _ (by omega)
  have hpNotU_sz : cfMaxSizeBound pNotU M₁ :=
    cfHyp_maxSize _ (by simp [IPCForm.size]; omega)
  have hnn_pos : n * n ≤ (n + m + 3) ^ 2 :=
    nat_pow4_bound_aux n m n n (by omega) (by omega)
  have hm1_sq : (m + 1) * (m + 1) ≤ (n + m + 3) ^ 2 :=
    nat_pow4_bound_aux n m (m + 1) (m + 1) (by omega) (by omega)
  have hpow8 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow8_1 : 1 ≤ (n + m + 3) ^ 8 := Nat.one_le_pow 8 _ (by omega)
  have hα₀_mem : IPCForm.imp (alphaColoringImp n (m + 1)).toIPCForm (.var ccUVar) ∈
      cliqueColorHypsIPC n m := by
    simp [cliqueColorHypsIPC]
  have hα₁_mem : IPCForm.imp (betaCliqueImp n (m + 1)).toIPCForm (.var ccUVar) ∈
      cliqueColorHypsIPC n m := by
    simp [cliqueColorHypsIPC]
  let pElimα₀ := cfAndListElimMem Γ₁ (cliqueColorHypsIPC n m) hα₀_mem
  let pElimα₁ := cfAndListElimMem Γ₁ (cliqueColorHypsIPC n m) hα₁_mem
  let pnα₀U : ClassicalFrege Γ₁ (.imp (alphaColoringImp n (m + 1)).toIPCForm (.var ccUVar)) :=
    cfMP pElimα₀.1 pC
  let pnα₁U : ClassicalFrege Γ₁ (.imp (betaCliqueImp n (m + 1)).toIPCForm (.var ccUVar)) :=
    cfMP pElimα₁.1 pC
  let pNegα₀ : ClassicalFrege Γ₁ (.imp (alphaColoringImp n (m + 1)).toIPCForm .bot) :=
    cfSyll pnα₀U pNotU
  let pNegα₁ : ClassicalFrege Γ₁ (.imp (betaCliqueImp n (m + 1)).toIPCForm .bot) :=
    cfSyll pnα₁U pNotU
  let Δα := (colorTotHyps n (m + 1) ++ colorEdgeHyps n (m + 1)).map ImpForm.toIPCForm
  let Δβ := (cliqueTotHyps n (m + 1) ++ cliqueInjHyps n (m + 1) ++
    cliqueEdgeHyps n (m + 1)).map ImpForm.toIPCForm
  let pNegα₀' : ClassicalFrege Γ₁ (.imp (ipcImpChain Δα (.var ccVVar)) .bot) :=
    pNegα₀.castGoal (congrArg (fun z => IPCForm.imp z .bot) (alphaColoring_toIPCForm_eq n m))
  let pNegα₁' : ClassicalFrege Γ₁ (.imp (ipcImpChain Δβ (.var ccWVar)) .bot) :=
    pNegα₁.castGoal (congrArg (fun z => IPCForm.imp z .bot) (betaClique_toIPCForm_eq n m))
  have hα₀_sz : (alphaColoringImp n (m + 1)).toIPCForm.size ≤ C.size :=
    Nat.le_trans (by simp only [IPCForm.size]; omega) (ipcAndList_mem_size_le hα₀_mem)
  have hα₁_sz : (betaCliqueImp n (m + 1)).toIPCForm.size ≤ C.size :=
    Nat.le_trans (by simp only [IPCForm.size]; omega) (ipcAndList_mem_size_le hα₁_mem)
  have hΔα_eq : ipcImpChain Δα (.var ccVVar) = (alphaColoringImp n (m + 1)).toIPCForm :=
    (alphaColoring_toIPCForm_eq n m).symm
  have hΔβ_eq : ipcImpChain Δβ (.var ccWVar) = (betaCliqueImp n (m + 1)).toIPCForm :=
    (betaClique_toIPCForm_eq n m).symm
  have hpNegα₀_sz : cfMaxSizeBound pNegα₀' M₁ := by
    have hel₀ : cfMaxSizeBound pElimα₀.1 M₁ := by
      refine cfMaxSizeBound.mono ?_ pElimα₀.2.2
      change 8 * C.size + 8 ≤ M₁
      omega
    exact cfCastGoal_maxSize _ (cfSyll_maxSize
      (cfMP_maxSize hel₀ hpC_sz) hpNotU_sz (by simp only [IPCForm.size]; omega))
  have hpNegα₁_sz : cfMaxSizeBound pNegα₁' M₁ := by
    have hel₁ : cfMaxSizeBound pElimα₁.1 M₁ := by
      refine cfMaxSizeBound.mono ?_ pElimα₁.2.2
      change 8 * C.size + 8 ≤ M₁
      omega
    exact cfCastGoal_maxSize _ (cfSyll_maxSize
      (cfMP_maxSize hel₁ hpC_sz) hpNotU_sz (by simp only [IPCForm.size]; omega))
  have hΔα_len : Δα.length ≤ (n + m + 3) ^ 4 := by
    have h1 : Δα.length = (colorTotHyps n (m + 1)).length + (colorEdgeHyps n (m + 1)).length := by
      simp [Δα]
    have hct : (colorTotHyps n (m + 1)).length = n := by simp [colorTotHyps]
    have hce : (colorEdgeHyps n (m + 1)).length ≤ n * n * m := by
      dsimp only [colorEdgeHyps]
      rw [List.length_flatMap]
      have hsum := sum_map_le_mul_of_le
        ((List.finRange (n * n)).filter (fun e => decide (edgeSrc e ≠ edgeDst e)))
        (fun e => ((List.finRange ((m + 1) - 1)).map (fun l =>
          (ImpForm.var (ccQVar n (m + 1) (edgeSrc e) l)).imp
            ((ImpForm.var (ccQVar n (m + 1) (edgeDst e) l)).imp
              ((ImpForm.var (ccPVar n e)).imp (.var ccVVar))))).length)
        m (fun e _ => by simp)
      have hfl : ((List.finRange (n * n)).filter
          (fun e => decide (edgeSrc e ≠ edgeDst e))).length ≤ n * n := by
        have := List.length_filter_le (fun e : Fin (n * n) => decide (edgeSrc e ≠ edgeDst e))
          (List.finRange (n * n))
        simpa [List.length_finRange] using this
      have hm1 := Nat.mul_le_mul_right m hfl
      omega
    have hnnm : n * n * m ≤ (n + m + 3) ^ 3 :=
      calc n * n * m ≤ (n + m + 3) ^ 2 * (n + m + 3) := Nat.mul_le_mul hnn_pos (by omega)
        _ = (n + m + 3) ^ 3 := by ring
    have hpow34 : (n + m + 3) ^ 3 ≤ (n + m + 3) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow13 : n + m + 3 ≤ (n + m + 3) ^ 3 := by
      calc n + m + 3 = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + m + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4exp : (n + m + 3) ^ 4 = (n + m + 3) * (n + m + 3) ^ 3 := by ring
    calc Δα.length ≤ n + (n + m + 3) ^ 3 := by omega
      _ ≤ 2 * (n + m + 3) ^ 3 := by omega
      _ ≤ (n + m + 3) ^ 4 := by
        calc 2 * (n + m + 3) ^ 3 ≤ (n + m + 3) * (n + m + 3) ^ 3 :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + m + 3) ^ 4 := h4exp.symm
  have hΔβ_len : Δβ.length ≤ (n + m + 3) ^ 4 := by
    have h1 : Δβ.length = (cliqueTotHyps n (m + 1)).length +
        (cliqueInjHyps n (m + 1)).length + (cliqueEdgeHyps n (m + 1)).length := by
      simp [Δβ, Nat.add_assoc]
    have hct : (cliqueTotHyps n (m + 1)).length = m + 1 := by simp [cliqueTotHyps]
    have hci : (cliqueInjHyps n (m + 1)).length ≤ (m + 1) * (m + 1) * n := by
      dsimp only [cliqueInjHyps]
      rw [List.length_flatMap]
      have hsum1 := sum_map_le_mul_of_le (List.finRange (m + 1)) (fun a =>
        ((List.finRange (m + 1)).flatMap (fun b => if a.1 < b.1 then
          (List.finRange n).map (fun i =>
            (ImpForm.var (ccRVar n (m + 1) a i)).imp
              ((ImpForm.var (ccRVar n (m + 1) b i)).imp (.var ccWVar))) else [])).length)
        ((m + 1) * n) (fun a _ => by
          rw [List.length_flatMap]
          have hsum2 := sum_map_le_mul_of_le (List.finRange (m + 1)) (fun b =>
            (if a.1 < b.1 then (List.finRange n).map (fun i =>
              (ImpForm.var (ccRVar n (m + 1) a i)).imp
                ((ImpForm.var (ccRVar n (m + 1) b i)).imp (.var ccWVar))) else []).length)
            n (fun b _ => by split_ifs <;> simp)
          simpa [List.length_finRange] using hsum2)
      simpa [List.length_finRange, Nat.mul_assoc] using hsum1
    have hce : (cliqueEdgeHyps n (m + 1)).length ≤ (m + 1) * (m + 1) * (n * n) := by
      dsimp only [cliqueEdgeHyps]
      rw [List.length_flatMap]
      have hsum1 := sum_map_le_mul_of_le (List.finRange (m + 1)) (fun a =>
        ((List.finRange (m + 1)).flatMap (fun b => if a ≠ b then
          (List.finRange (n * n)).map (fun e =>
            (ImpForm.var (ccRVar n (m + 1) a (edgeSrc e))).imp
              ((ImpForm.var (ccRVar n (m + 1) b (edgeDst e))).imp
                ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar)))) else [])).length)
        ((m + 1) * (n * n)) (fun a _ => by
          rw [List.length_flatMap]
          have hsum2 := sum_map_le_mul_of_le (List.finRange (m + 1)) (fun b =>
            (if a ≠ b then (List.finRange (n * n)).map (fun e =>
              (ImpForm.var (ccRVar n (m + 1) a (edgeSrc e))).imp
                ((ImpForm.var (ccRVar n (m + 1) b (edgeDst e))).imp
                  ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar)))) else []).length)
            (n * n) (fun b _ => by split_ifs <;> simp)
          simpa [List.length_finRange] using hsum2)
      simpa [List.length_finRange, Nat.mul_assoc] using hsum1
    have hc1 : (m + 1) * (m + 1) * n ≤ (n + m + 3) * (n + m + 3) * (n + m + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have hprod2 : (m + 1) * (m + 1) * (n * n) ≤
        ((n + m + 3) - 2) * ((n + m + 3) - 2) * (n + m + 3) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hnn_pos
    have h3 : (n + m + 3) * (n + m + 3) * (n + m + 3) = (n + m + 3) ^ 3 := by ring
    have hcomb : (m + 1) + (m + 1) * (m + 1) * n + (m + 1) * (m + 1) * (n * n) ≤
        (n + m + 3) ^ 4 := by
      have hfac1 : (m + 1) * (m + 1) * n + (m + 1) * (m + 1) * (n * n) =
          ((m + 1) * (m + 1)) * (n * (n + 1)) := by ring
      have hmn1 : n * (n + 1) ≤ (n + m + 2) * (n + m + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmm : (m + 1) * (m + 1) ≤ (n + m + 2) * (n + m + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hprod4 : ((m + 1) * (m + 1)) * (n * (n + 1)) ≤ (n + m + 2) ^ 4 :=
        calc ((m + 1) * (m + 1)) * (n * (n + 1))
            ≤ ((n + m + 2) * (n + m + 2)) * ((n + m + 2) * (n + m + 2)) := Nat.mul_le_mul hmm hmn1
          _ = (n + m + 2) ^ 4 := by ring
      have hexp4 : (n + m + 3) ^ 4 = (n + m + 2 + 1) ^ 4 := by ring
      have hbin : (n + m + 2 + 1) ^ 4 = (n + m + 2) ^ 4 + 4 * (n + m + 2) ^ 3 +
          6 * (n + m + 2) ^ 2 + 4 * (n + m + 2) + 1 := by ring
      have hpow2_3 : (n + m + 2) ≤ (n + m + 2) ^ 3 := by
        calc n + m + 2 = (n + m + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have hpNegα₀_lines : pNegα₀'.lines ≤ 6 * (n * n + 2) + 10 := by
    have hel : pElimα₀.1.lines ≤ 6 * (n * n + 2) + 1 := by
      calc pElimα₀.1.lines ≤ 6 * (cliqueColorHypsIPC n m).length + 1 := pElimα₀.2.1
        _ = 6 * (n * n + 2) + 1 := by rw [hHs_len]
    dsimp only [pNegα₀', pNegα₀, pnα₀U]
    rw [cfCastGoal_lines, cfSyll_lines, cfMP_lines, cfHyp_lines, cfHyp_lines]
    omega
  have hpNegα₁_lines : pNegα₁'.lines ≤ 6 * (n * n + 2) + 10 := by
    have hel : pElimα₁.1.lines ≤ 6 * (n * n + 2) + 1 := by
      calc pElimα₁.1.lines ≤ 6 * (cliqueColorHypsIPC n m).length + 1 := pElimα₁.2.1
        _ = 6 * (n * n + 2) + 1 := by rw [hHs_len]
    dsimp only [pNegα₁', pNegα₁, pnα₁U]
    rw [cfCastGoal_lines, cfSyll_lines, cfMP_lines, cfHyp_lines, cfHyp_lines]
    omega
  let exα := cfNegWrapExtract (.var ccVVar) Δα pNegα₀' M₁ hpNegα₀_sz (by rw [hΔα_eq]; omega)
  let exβ := cfNegWrapExtract (.var ccWVar) Δβ pNegα₁' M₁ hpNegα₁_sz (by rw [hΔβ_eq]; omega)
  let pv := exα.1.1
  let pw := exβ.1.1
  have hpv_lines : pv.lines ≤ 2 ^ 20 * (n + m + 3) ^ 4 := by
    have h1 := exα.1.2.1
    change pv.lines ≤ pNegα₀'.lines + 42 * Δα.length at h1
    have hpow24 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpw_lines : pw.lines ≤ 2 ^ 20 * (n + m + 3) ^ 4 := by
    have h1 := exβ.1.2.1
    change pw.lines ≤ pNegα₁'.lines + 42 * Δβ.length at h1
    have hpow24 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsplitPair : ∀ e : Fin (n * n),
      { p : ClassicalFrege Γ₁ (.disj (.var (ccPVar n e)) (.var (ccP'Var n e))) //
        p.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 ∧ cfMaxSizeBound p M₁ } := fun e => by
    have hmem_e : IPCForm.imp (.imp (.var (ccPVar n e)) (.var ccUVar))
        (.imp (.imp (.var (ccP'Var n e)) (.var ccUVar)) (.var ccUVar)) ∈
        cliqueColorHypsIPC n m :=
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨e, rfl⟩)
    let pEl := cfAndListElimMem Γ₁ (cliqueColorHypsIPC n m) hmem_e
    let pSp := cfMP pEl.1 pC
    let pRes := cfSplitLem pSp pNotU
    have hl : pRes.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 := by
      have h1 : pRes.lines ≤ 5 * (pSp.lines + pNotU.lines) + 2150 := cfSplitLem_lines pSp pNotU
      have hpC_l : pC.lines = 1 := cfHyp_lines _
      have hpNU_l : pNotU.lines = 1 := cfHyp_lines _
      have h2 : pEl.1.lines ≤ 6 * (n * n + 2) + 1 := by
        calc pEl.1.lines ≤ 6 * (cliqueColorHypsIPC n m).length + 1 := pEl.2.1
          _ = 6 * (n * n + 2) + 1 := by rw [hHs_len]
      dsimp only [pSp] at h1
      rw [cfMP_lines] at h1
      have hnn8 : n * n + 2 ≤ (n + m + 3) ^ 8 := by
        have hp28 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 8 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        calc n * n + 2 ≤ (n + m + 3) ^ 2 := by
              have hsq : (n + m + 3) ^ 2 = n * n + 2 * n * m + m * m + 6 * n + 6 * m + 9 := by ring
              omega
          _ ≤ (n + m + 3) ^ 8 := hp28
      calc pRes.lines ≤ 5 * (pEl.1.lines + pC.lines + 1 + pNotU.lines) + 2150 := h1
        _ ≤ 5 * (6 * (n + m + 3) ^ 8 + 4) + 2150 := by omega
        _ ≤ 30 * (n + m + 3) ^ 8 + 2170 * (n + m + 3) ^ 8 := by omega
        _ = 2200 * (n + m + 3) ^ 8 := by ring
        _ ≤ 2 ^ 30 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right ((n + m + 3) ^ 8) (by decide)
    have hsz : cfMaxSizeBound pRes M₁ := by
      let M₀ : Nat := 2 ^ 15 * (C.size + 50)
      have hpEl_sz : cfMaxSizeBound pEl.1 M₀ := by
        refine cfMaxSizeBound.mono ?_ pEl.2.2
        change 8 * C.size + 8 ≤ 2 ^ 15 * (C.size + 50)
        omega
      have hpC_sz₀ : cfMaxSizeBound pC M₀ := cfHyp_maxSize _ (by dsimp only [M₀]; omega)
      have hpNotU_sz₀ : cfMaxSizeBound pNotU M₀ :=
        cfHyp_maxSize _ (by simp only [IPCForm.size]; dsimp only [M₀]; omega)
      have hpSp_sz : cfMaxSizeBound pSp M₀ := cfMP_maxSize hpEl_sz hpC_sz₀
      have hsp_bd := cfSplitLem_maxSize hpSp_sz hpNotU_sz₀
        (by simp only [IPCForm.size]; dsimp only [M₀]; omega)
      refine cfMaxSizeBound.mono ?_ hsp_bd
      simp only [IPCForm.size]
      dsimp only [M₀, M₁]
      have h50p : C.size + 50 ≤ 150 * (n + m + 3) ^ 6 :=
        calc C.size + 50 ≤ 100 * (n + m + 3) ^ 6 + 50 := Nat.add_le_add_right hC_sz 50
          _ ≤ 100 * (n + m + 3) ^ 6 + 50 * (n + m + 3) ^ 6 :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_right 50 hpow6) _
          _ = 150 * (n + m + 3) ^ 6 := by ring
      have h7le : 7 ≤ 2 ^ 15 * (n + m + 3) ^ 6 :=
        calc 7 = 7 * 1 := rfl
          _ ≤ 2 ^ 15 * (n + m + 3) ^ 6 := Nat.mul_le_mul (by decide) hpow6
      have hm151 : 5 * (2 ^ 15 * (150 * (n + m + 3) ^ 6) + 2 ^ 15 * (n + m + 3) ^ 6) =
          (5 * 2 ^ 15 * 151) * (n + m + 3) ^ 6 := by ring
      calc 5 * (1 + 2 ^ 15 * (C.size + 50) + 6)
          = 5 * (2 ^ 15 * (C.size + 50) + 7) := by ring
        _ ≤ 5 * (2 ^ 15 * (150 * (n + m + 3) ^ 6) + 2 ^ 15 * (n + m + 3) ^ 6) :=
            Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.mul_le_mul_left (2 ^ 15) h50p) h7le)
        _ = (5 * 2 ^ 15 * 151) * (n + m + 3) ^ 6 := hm151
        _ ≤ 2 ^ 28 * (n + m + 3) ^ 6 := Nat.mul_le_mul_right ((n + m + 3) ^ 6) (by decide)
    exact ⟨pRes, hl, hsz⟩
  have hcolorTot : ∀ i : Fin n,
      { p : ClassicalFrege Γ₁
          (ipcOrList (List.ofFn (fun l : Fin m => .var (ccQVar n (m + 1) i l)))) //
        p.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 ∧ cfMaxSizeBound p M₁ } := fun i => by
    let qs := List.ofFn (fun l : Fin m => IPCForm.var (ccQVar n (m + 1) i l))
    let ph := exα.2 _ (colorTotHyps_mem_toIPC n m i)
    have hq_len : qs.length = m := by simp [qs]
    have hq_sz : (ipcOrList qs).size ≤ 2 * m + 1 := by
      rw [ipcOrList_size_eq]
      have hs := sum_map_le_mul_of_le qs (fun x => x.size + 1) 2 (fun x hx => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
        simp [IPCForm.size])
      rw [hq_len] at hs
      omega
    have hch_sz : (ipcImpChain (qs.map (fun l => .imp l (.var ccVVar))) (.var ccVVar)).size ≤
        4 * m + 1 := by
      rw [ipcImpChain_size_eq]
      have hs := sum_map_le_mul_of_le (qs.map (fun l => IPCForm.imp l (.var ccVVar)))
        (fun x => x.size + 1) 4 (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hy
          simp [IPCForm.size])
      simp only [List.length_map, hq_len, IPCForm.size] at hs ⊢
      omega
    have hm_bd : 2000 * ((ipcImpChain (qs.map (fun l => .imp l (.var ccVVar)))
        (.var ccVVar)).size + (ipcOrList qs).size + (IPCForm.var ccVVar).size + 6) ≤ M₁ := by
      dsimp only [M₁]; simp only [IPCForm.size]
      have hle16 : n + m + 3 ≤ (n + m + 3) ^ 6 := by
        calc n + m + 3 = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2000 * ((ipcImpChain (qs.map (fun l => .imp l (.var ccVVar))) (.var ccVVar)).size +
              (ipcOrList qs).size + 1 + 6)
          ≤ 2000 * (6 * m + 9) := by omega
        _ ≤ 2000 * (15 * (n + m + 3)) := by omega
        _ = 30000 * (n + m + 3) := by ring
        _ ≤ 2 ^ 28 * (n + m + 3) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 28 * (n + m + 3) ^ 6 := Nat.mul_le_mul_left _ hle16
    let pEl := cfNegTotElim (.var ccVVar) pv M₁ exα.1.2.2 qs hm_bd
    let pRes := cfMP pEl.1 ph.1
    have hl : pRes.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 := by
      have h1 : pEl.1.lines ≤ pv.lines + 2255 * m := by
        calc pEl.1.lines ≤ pv.lines + 2255 * qs.length := pEl.2.1
          _ = pv.lines + 2255 * m := by rw [hq_len]
      have h2 := ph.2.1
      have hpow48 : (n + m + 3) ^ 4 ≤ (n + m + 3) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hm8 : m ≤ (n + m + 3) ^ 8 :=
        calc m ≤ n + m + 3 := by omega
          _ = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 3) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp28 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hnn2 : n * n + 2 ≤ (n + m + 3) ^ 8 := by
        calc n * n + 2 ≤ (n + m + 3) ^ 2 := by
              have hsq : (n + m + 3) ^ 2 = n * n + 2 * n * m + m * m + 6 * n + 6 * m + 9 := by ring
              omega
          _ ≤ (n + m + 3) ^ 8 := hp28
      dsimp only [pRes]
      rw [cfMP_lines]
      calc pEl.1.lines + ph.1.lines + 1
          ≤ (2 ^ 20 * (n + m + 3) ^ 8 + 2255 * (n + m + 3) ^ 8) +
              (6 * (n + m + 3) ^ 8 + 10 * (n + m + 3) ^ 8 + 42 * (n + m + 3) ^ 8 +
                402 * (n + m + 3) ^ 8) + (n + m + 3) ^ 8 := by omega
        _ = (2 ^ 20 + 2255 + 460 + 1) * (n + m + 3) ^ 8 := by ring
        _ ≤ 2 ^ 30 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    exact ⟨pRes, hl, cfMP_maxSize pEl.2.2 ph.2.2⟩
  have hcliqueTot : ∀ a : Fin (m + 1),
      { p : ClassicalFrege Γ₁
          (ipcOrList (List.ofFn (fun i : Fin n => .var (ccRVar n (m + 1) a i)))) //
        p.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 ∧ cfMaxSizeBound p M₁ } := fun a => by
    let rs := List.ofFn (fun i : Fin n => IPCForm.var (ccRVar n (m + 1) a i))
    let ph := exβ.2 _ (cliqueTotHyps_mem_toIPC n m a)
    have hr_len : rs.length = n := by simp [rs]
    have hr_sz : (ipcOrList rs).size ≤ 2 * n + 1 := by
      rw [ipcOrList_size_eq]
      have hs := sum_map_le_mul_of_le rs (fun x => x.size + 1) 2 (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        simp [IPCForm.size])
      rw [hr_len] at hs
      omega
    have hch_sz : (ipcImpChain (rs.map (fun r => .imp r (.var ccWVar))) (.var ccWVar)).size ≤
        4 * n + 1 := by
      rw [ipcImpChain_size_eq]
      have hs := sum_map_le_mul_of_le (rs.map (fun r => IPCForm.imp r (.var ccWVar)))
        (fun x => x.size + 1) 4 (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
          simp [IPCForm.size])
      simp only [List.length_map, hr_len, IPCForm.size] at hs ⊢
      omega
    have hn_bd : 2000 * ((ipcImpChain (rs.map (fun r => .imp r (.var ccWVar)))
        (.var ccWVar)).size + (ipcOrList rs).size + (IPCForm.var ccWVar).size + 6) ≤ M₁ := by
      dsimp only [M₁]; simp only [IPCForm.size]
      have hle16 : n + m + 3 ≤ (n + m + 3) ^ 6 := by
        calc n + m + 3 = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2000 * ((ipcImpChain (rs.map (fun r => .imp r (.var ccWVar))) (.var ccWVar)).size +
              (ipcOrList rs).size + 1 + 6)
          ≤ 2000 * (6 * n + 9) := by omega
        _ ≤ 2000 * (15 * (n + m + 3)) := by omega
        _ = 30000 * (n + m + 3) := by ring
        _ ≤ 2 ^ 28 * (n + m + 3) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 28 * (n + m + 3) ^ 6 := Nat.mul_le_mul_left _ hle16
    let pEl := cfNegTotElim (.var ccWVar) pw M₁ exβ.1.2.2 rs hn_bd
    let pRes := cfMP pEl.1 ph.1
    have hl : pRes.lines ≤ 2 ^ 30 * (n + m + 3) ^ 8 := by
      have h1 : pEl.1.lines ≤ pw.lines + 2255 * n := by
        calc pEl.1.lines ≤ pw.lines + 2255 * rs.length := pEl.2.1
          _ = pw.lines + 2255 * n := by rw [hr_len]
      have h2 := ph.2.1
      have hpow48 : (n + m + 3) ^ 4 ≤ (n + m + 3) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hn8 : n ≤ (n + m + 3) ^ 8 :=
        calc n ≤ n + m + 3 := by omega
          _ = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 3) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp28 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hnn2 : n * n + 2 ≤ (n + m + 3) ^ 8 := by
        calc n * n + 2 ≤ (n + m + 3) ^ 2 := by
              have hsq : (n + m + 3) ^ 2 = n * n + 2 * n * m + m * m + 6 * n + 6 * m + 9 := by ring
              omega
          _ ≤ (n + m + 3) ^ 8 := hp28
      dsimp only [pRes]
      rw [cfMP_lines]
      calc pEl.1.lines + ph.1.lines + 1
          ≤ (2 ^ 20 * (n + m + 3) ^ 8 + 2255 * (n + m + 3) ^ 8) +
              (6 * (n + m + 3) ^ 8 + 10 * (n + m + 3) ^ 8 + 42 * (n + m + 3) ^ 8 +
                402 * (n + m + 3) ^ 8) + (n + m + 3) ^ 8 := by omega
        _ = (2 ^ 20 + 2255 + 460 + 1) * (n + m + 3) ^ 8 := by ring
        _ ≤ 2 ^ 30 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    exact ⟨pRes, hl, cfMP_maxSize pEl.2.2 ph.2.2⟩
  have hpow48 : (n + m + 3) ^ 4 ≤ (n + m + 3) ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact
    { pnV := pv
      pnW := pw
      splitPair := fun e => (hsplitPair e).1
      colorTot := fun i => (hcolorTot i).1
      colorEdge := fun i₁ i₂ h l => (exα.2 _ (colorEdgeHyps_mem_toIPC n m i₁ i₂ h l)).1
      cliqueTot := fun a => (hcliqueTot a).1
      cliqueInj := fun h i => (exβ.2 _ (cliqueInjHyps_mem_toIPC n m h i)).1
      cliqueEdge := fun h i₁ i₂ => (exβ.2 _ (cliqueEdgeHyps_mem_toIPC n m h i₁ i₂)).1
      pnV_lines := Nat.le_trans hpv_lines (by omega)
      pnV_sz := exα.1.2.2
      pnW_lines := Nat.le_trans hpw_lines (by omega)
      pnW_sz := exβ.1.2.2
      splitPair_lines := fun e => (hsplitPair e).2.1
      splitPair_sz := fun e => (hsplitPair e).2.2
      colorTot_lines := fun i => (hcolorTot i).2.1
      colorTot_sz := fun i => (hcolorTot i).2.2
      colorEdge_lines := fun i₁ i₂ h l => by
        have h1 := (exα.2 _ (colorEdgeHyps_mem_toIPC n m i₁ i₂ h l)).2.1
        omega
      colorEdge_sz := fun i₁ i₂ h l =>
        (exα.2 _ (colorEdgeHyps_mem_toIPC n m i₁ i₂ h l)).2.2
      cliqueTot_lines := fun a => (hcliqueTot a).2.1
      cliqueTot_sz := fun a => (hcliqueTot a).2.2
      cliqueInj_lines := fun h i => by
        have h1 := (exβ.2 _ (cliqueInjHyps_mem_toIPC n m h i)).2.1
        omega
      cliqueInj_sz := fun h i => (exβ.2 _ (cliqueInjHyps_mem_toIPC n m h i)).2.2
      cliqueEdge_lines := fun h i₁ i₂ => by
        have h1 := (exβ.2 _ (cliqueEdgeHyps_mem_toIPC n m h i₁ i₂)).2.1
        omega
      cliqueEdge_sz := fun h i₁ i₂ => (exβ.2 _ (cliqueEdgeHyps_mem_toIPC n m h i₁ i₂)).2.2 }

private theorem seqToIPC_clause_eq {nv : Nat} (τ : Fin nv → IPCForm) (c : Clause nv) :
    IPCForm.imp ipcTop (.disj (ipcOrList (c.map (fun lt =>
      if lt.sign then τ lt.var else .imp (τ lt.var) .bot))) .bot) =
      seqToIPC τ ⟨[], [clauseToAC02 c]⟩ := by
  have hmap : c.map (fun lt => if lt.sign then τ lt.var else .imp (τ lt.var) .bot) =
      ((c.map litToAC02).map (ac0ToIPC τ)) := by
    induction c with
    | nil => rfl
    | cons lt rest ih =>
        simp only [List.map_cons, litToAC02]
        cases lt.sign <;> simp [ac0ToIPC_var, ac0ToIPC_neg, ih]
  rw [hmap]
  simp only [seqToIPC, List.map_nil, List.map_cons, clauseToAC02, ac0ToIPC_orList, ipcAndList,
    ipcOrList, List.map_map]

private def cfProvePhpTotalityClause {Γ : List IPCForm} {n m : Nat}
    (ctx : CCContextProofs Γ n m (2 ^ 28 * (n + m + 3) ^ 6))
    (a : Fin (m + 1)) :
    { p : ClassicalFrege Γ
        (seqToIPC (phpVarMap n m) ⟨[], [clauseToAC02 (phpTotalityClause m a)]⟩) //
      p.lines ≤ 2 ^ 41 * (n + m + 3) ^ 10 ∧
      cfMaxSizeBound p (2 ^ 40 * (n + m + 3) ^ 10) } := by
  let τ := phpVarMap n m
  let matList : List IPCForm := List.ofFn (fun l : Fin m => phpMatIPC n m a l)
  let G : IPCForm := ipcOrList matList
  have hmat_eq : (phpTotalityClause m a).map (fun lt =>
      if lt.sign then τ lt.var else .imp (τ lt.var) .bot) = matList := by
    simp only [phpTotalityClause, matList, List.map_map, List.ofFn_eq_map]
    congr 1
    funext l
    simp [τ]
  have hG_sz : G.size ≤ 6 * (n + 1) * (m + 1) := by
    dsimp only [G, matList]
    rw [ipcOrList_size_eq]
    have hsum := sum_map_le_mul_of_le (List.ofFn (fun l : Fin m => phpMatIPC n m a l))
      (fun x => x.size + 1) (4 * n + 2) (fun x hx => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
        have := phpMatIPC_size_le n m a l
        omega)
    simp only [List.length_ofFn] at hsum
    have hexp4 : m * (4 * n + 2) + 1 = 4 * (n * m) + 2 * m + 1 := by ring
    have hexp6 : 6 * (n + 1) * (m + 1) = 6 * (n * m) + 6 * n + 6 * m + 6 := by ring
    omega
  have hnm_sq : (n + 1) * (m + 1) ≤ (n + m + 3) ^ 2 :=
    nat_pow4_bound_aux n m (n + 1) (m + 1) (by omega) (by omega)
  have hG_sq : G.size ≤ 6 * (n + m + 3) ^ 2 :=
    calc G.size ≤ 6 * ((n + 1) * (m + 1)) := by rw [← Nat.mul_assoc]; exact hG_sz
      _ ≤ 6 * (n + m + 3) ^ 2 := Nat.mul_le_mul_left 6 hnm_sq
  have hn_sq : n ≤ (n + m + 3) ^ 2 := by
    have hp12 : n + m + 3 ≤ (n + m + 3) ^ 2 := by
      calc n + m + 3 = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + m + 3) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm_sq : m ≤ (n + m + 3) ^ 2 := by
    have hp12 : n + m + 3 ≤ (n + m + 3) ^ 2 := by
      calc n + m + 3 = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + m + 3) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow28 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow8 : 1 ≤ (n + m + 3) ^ 8 := Nat.one_le_pow 8 _ (by omega)
  have hpow9 : 1 ≤ (n + m + 3) ^ 9 := Nat.one_le_pow 9 _ (by omega)
  have hpow10 : 1 ≤ (n + m + 3) ^ 10 := Nat.one_le_pow 10 _ (by omega)
  let M₁ := 2 ^ 28 * (n + m + 3) ^ 6
  let M_q := 2 ^ 29 * (n + m + 3) ^ 8
  let M_r := 2 ^ 34 * (n + m + 3) ^ 9
  let M_out := 2 ^ 40 * (n + m + 3) ^ 10
  have hM₁_q : M₁ ≤ M_q := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 6 ≤ 8)
    dsimp only [M₁, M_q]
    calc 2 ^ 28 * (n + m + 3) ^ 6 ≤ 2 ^ 28 * (n + m + 3) ^ 8 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 29 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
  have hG_Mq : 8 * (G.size + 4) ≤ M_q := by
    dsimp only [M_q]
    calc 8 * (G.size + 4) ≤ 8 * (6 * (n + m + 3) ^ 8 + 4 * (n + m + 3) ^ 8) := by omega
      _ = 80 * (n + m + 3) ^ 8 := by ring
      _ ≤ 2 ^ 29 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
  let hR_fn (i : Fin n) :
      { p : ClassicalFrege Γ (.imp (.var (ccRVar n (m + 1) a i)) G) //
        p.lines ≤ M_r ∧ cfMaxSizeBound p M_r } := by
    let Γ' : List IPCForm := .var (ccRVar n (m + 1) a i) :: Γ
    let qList : List IPCForm := List.ofFn (fun l : Fin m => .var (ccQVar n (m + 1) i l))
    have hq_len : qList.length = m := by simp [qList]
    have hq_sz : (ipcOrList qList).size ≤ 2 * m + 1 := by
      dsimp only [qList]; rw [ipcOrList_size_eq]
      have hs := sum_map_le_mul_of_le (List.ofFn (fun l : Fin m => IPCForm.var (ccQVar n (m + 1) i l)))
        (fun x => x.size + 1) 2 (fun x hx => by
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx; simp [IPCForm.size])
      simp only [List.length_ofFn] at hs; omega
    have hM_q_g : 8 * ((ipcOrList qList).size + G.size + 4) ≤ M_q := by
      dsimp only [M_q]
      calc 8 * ((ipcOrList qList).size + G.size + 4)
          ≤ 8 * (2 * (n + m + 3) ^ 8 + 1 + 6 * (n + m + 3) ^ 8 + 4) := by omega
        _ ≤ 8 * (13 * (n + m + 3) ^ 8) := by omega
        _ = 104 * (n + m + 3) ^ 8 := by ring
        _ ≤ 2 ^ 29 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    let hq_fn (l : Fin m) :
        { pq : ClassicalFrege Γ' (.imp (.var (ccQVar n (m + 1) i l)) G) //
          pq.lines ≤ M_q ∧ cfMaxSizeBound pq M_q } := by
      let cellList := List.ofFn (fun i' : Fin n =>
        IPCForm.conj (.var (ccRVar n (m + 1) a i')) (.var (ccQVar n (m + 1) i' l)))
      let cell := IPCForm.conj (.var (ccRVar n (m + 1) a i)) (.var (ccQVar n (m + 1) i l))
      have hcell_mem : cell ∈ cellList := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hmat_mem : phpMatIPC n m a l ∈ matList := List.mem_ofFn.mpr ⟨l, rfl⟩
      let Γ'' : List IPCForm := .var (ccQVar n (m + 1) i l) :: Γ'
      let pIntro1 := cfOrListIntroMem Γ'' matList hmat_mem
      let pIntro2 := cfOrListIntroMem Γ'' cellList hcell_mem
      let pConj : ClassicalFrege Γ'' cell :=
        cfMP (cfMP (cfAxConjI Γ'' (.var (ccRVar n (m + 1) a i))
            (.var (ccQVar n (m + 1) i l)))
          (cfHyp (show IPCForm.var (ccRVar n (m + 1) a i) ∈ Γ'' by simp [Γ'', Γ'])))
          (cfHyp (show IPCForm.var (ccQVar n (m + 1) i l) ∈ Γ'' by simp [Γ'']))
      let pBody : ClassicalFrege Γ'' G := cfMP pIntro1.1 (cfMP pIntro2.1 pConj)
      let pOut := cfDeduction pBody
      have hmat_sz : (phpMatIPC n m a l).size ≤ 4 * n + 1 := phpMatIPC_size_le n m a l
      have hpBody_lines : pBody.lines ≤ 6 * m + 6 * n + 9 := by
        have hm_len : matList.length = m := by simp [matList]
        have hn_len : cellList.length = n := by simp [cellList]
        have h1 : pIntro1.1.lines ≤ 6 * m + 1 :=
          calc pIntro1.1.lines ≤ 6 * matList.length + 1 := pIntro1.2.1
            _ = 6 * m + 1 := by rw [hm_len]
        have h2 : pIntro2.1.lines ≤ 6 * n + 1 :=
          calc pIntro2.1.lines ≤ 6 * cellList.length + 1 := pIntro2.2.1
            _ = 6 * n + 1 := by rw [hn_len]
        have hconj : pConj.lines = 5 := by
          dsimp only [pConj]
          rw [cfMP_lines, cfMP_lines, cfAxConjI_lines, cfHyp_lines, cfHyp_lines]
        have hpb : pBody.lines = pIntro1.1.lines + (pIntro2.1.lines + pConj.lines + 1) + 1 := by
          have hb1 : (cfMP pIntro1.1 (cfMP pIntro2.1 pConj)).lines =
              pIntro1.1.lines + (cfMP pIntro2.1 pConj).lines + 1 := cfMP_lines _ _
          have hb2 : (cfMP pIntro2.1 pConj).lines = pIntro2.1.lines + pConj.lines + 1 :=
            cfMP_lines _ _
          dsimp only [pBody]
          rw [hb1, hb2]
        rw [hpb, hconj]
        omega
      have hpBody_sz : cfMaxSizeBound pBody (8 * (G.size + (4 * n + 1) + 8)) := by
        have hG_eq : ipcOrList matList = G := rfl
        have hcell_eq : ipcOrList cellList = phpMatIPC n m a l := rfl
        have hb1 : cfMaxSizeBound pIntro1.1 (8 * (G.size + (4 * n + 1) + 8)) :=
          cfMaxSizeBound.mono (by rw [hG_eq]; omega) pIntro1.2.2
        have hb2 : cfMaxSizeBound pIntro2.1 (8 * (G.size + (4 * n + 1) + 8)) :=
          cfMaxSizeBound.mono (by rw [hcell_eq]; omega) pIntro2.2.2
        have hpc_sz : cfMaxSizeBound pConj (8 * (G.size + (4 * n + 1) + 8)) :=
          cfMP_maxSize (cfMP_maxSize (cfAxConjI_maxSize _ _ _ (by simp [IPCForm.size]; omega))
            (cfHyp_maxSize _ (by simp [IPCForm.size]; omega)))
            (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
        exact cfMP_maxSize hb1 (cfMP_maxSize hb2 hpc_sz)
      have hpOut_lines : pOut.lines ≤ M_q := by
        have h1 := cfDeduction_lines_le pBody
        dsimp only [M_q]
        calc pOut.lines ≤ 5 * pBody.lines := h1
          _ ≤ 5 * (6 * (n + m + 3) ^ 8 + 6 * (n + m + 3) ^ 8 + 9 * (n + m + 3) ^ 8) := by omega
          _ = 105 * (n + m + 3) ^ 8 := by ring
          _ ≤ 2 ^ 29 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
      have hpOut_sz : cfMaxSizeBound pOut M_q := by
        refine cfDeduction_maxSize_le hpBody_sz ?_
        simp only [IPCForm.size]
        dsimp only [M_q]
        calc 5 * (1 + 8 * (G.size + (4 * n + 1) + 8) + 4)
            ≤ 5 * (1 + 8 * (6 * (n + m + 3) ^ 8 + 4 * (n + m + 3) ^ 8 + 9) + 4) := by omega
          _ ≤ 5 * (85 * (n + m + 3) ^ 8 + 77) := by omega
          _ ≤ 5 * (162 * (n + m + 3) ^ 8) := by omega
          _ = 810 * (n + m + 3) ^ 8 := by ring
          _ ≤ 2 ^ 29 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
      exact ⟨pOut, hpOut_lines, hpOut_sz⟩
    let hq_branch : ∀ q ∈ qList,
        { pq : ClassicalFrege Γ' (.imp q G) // pq.lines ≤ M_q ∧ cfMaxSizeBound pq M_q } :=
      ofFnBranch hq_fn
    have hG_le_Mq : G.size ≤ M_q :=
      calc G.size ≤ 8 * (G.size + 4) := by omega
        _ ≤ M_q := hG_Mq
    let pElimQ := cfOrListElim Γ' G M_q hG_Mq qList hq_branch hM_q_g
    let pQ : ClassicalFrege Γ'
        (ipcOrList (List.ofFn (fun l : Fin m => .var (ccQVar n (m + 1) i l)))) :=
      (ctx.colorTot i).weaken (fun _ h => List.mem_cons_of_mem _ h)
    let pG' := cfMP pElimQ.1 pQ
    let pOut := cfDeduction pG'
    have hpG'_lines : pG'.lines ≤ m * (M_q + 3) + 2 ^ 30 * (n + m + 3) ^ 8 + 2 := by
      have h1 : pElimQ.1.lines ≤ m * (M_q + 3) + 1 := by
        calc pElimQ.1.lines ≤ qList.length * (M_q + 3) + 1 := pElimQ.2.1
          _ = m * (M_q + 3) + 1 := by rw [hq_len]
      have h2 := ctx.colorTot_lines i
      dsimp only [pG']
      rw [cfMP_lines, cfWeaken_lines]
      omega
    have hpOut_lines : pOut.lines ≤ M_r := by
      have hd := cfDeduction_lines_le pG'
      have hm3 : m * (M_q + 3) ≤ (n + m + 3) * (M_q + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have hMq3 : M_q + 3 ≤ (2 ^ 29 + 3) * (n + m + 3) ^ 8 := by
        dsimp only [M_q]; omega
      have hprod : (n + m + 3) * (M_q + 3) ≤ (2 ^ 29 + 3) * (n + m + 3) ^ 9 :=
        calc (n + m + 3) * (M_q + 3)
            ≤ (n + m + 3) * ((2 ^ 29 + 3) * (n + m + 3) ^ 8) := Nat.mul_le_mul_left _ hMq3
          _ = (2 ^ 29 + 3) * (n + m + 3) ^ 9 := by ring
      have hp89 : (n + m + 3) ^ 8 ≤ (n + m + 3) ^ 9 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [M_r]
      calc pOut.lines ≤ 5 * pG'.lines := hd
        _ ≤ 5 * ((2 ^ 29 + 3) * (n + m + 3) ^ 9 + 2 ^ 30 * (n + m + 3) ^ 9 + 2 * (n + m + 3) ^ 9) := by
            omega
        _ = (5 * (2 ^ 29 + 3 + 2 ^ 30 + 2)) * (n + m + 3) ^ 9 := by ring
        _ ≤ 2 ^ 34 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
    have hpG'_sz : cfMaxSizeBound pG' M_q :=
      cfMP_maxSize pElimQ.2.2 (cfMaxSizeBound.mono hM₁_q (cfWeaken_maxSize _ (ctx.colorTot_sz i)))
    have hpOut_sz : cfMaxSizeBound pOut M_r := by
      refine cfDeduction_maxSize_le hpG'_sz ?_
      simp only [IPCForm.size]
      have hp89 : (n + m + 3) ^ 8 ≤ (n + m + 3) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [M_q, M_r]
      calc 5 * (1 + 2 ^ 29 * (n + m + 3) ^ 8 + 4)
          ≤ 5 * (5 + 2 ^ 29) * (n + m + 3) ^ 8 := by omega
        _ ≤ 2 ^ 34 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 34 * (n + m + 3) ^ 9 := Nat.mul_le_mul_left _ hp89
    exact ⟨pOut, hpOut_lines, hpOut_sz⟩
  let hR_branch : ∀ r ∈ List.ofFn (fun i : Fin n => IPCForm.var (ccRVar n (m + 1) a i)),
      { p : ClassicalFrege Γ (.imp r G) // p.lines ≤ M_r ∧ cfMaxSizeBound p M_r } :=
    ofFnBranch hR_fn
  let rList : List IPCForm := List.ofFn (fun i : Fin n => IPCForm.var (ccRVar n (m + 1) a i))
  have hr_len : rList.length = n := by simp [rList]
  have hr_sz : (ipcOrList rList).size ≤ 2 * n + 1 := by
    dsimp only [rList]; rw [ipcOrList_size_eq]
    have hs := sum_map_le_mul_of_le (List.ofFn (fun i : Fin n => IPCForm.var (ccRVar n (m + 1) a i)))
      (fun x => x.size + 1) 2 (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; simp [IPCForm.size])
    simp only [List.length_ofFn] at hs; omega
  have hM_r_g : 8 * ((ipcOrList rList).size + G.size + 4) ≤ M_r := by
    have hp89 : (n + m + 3) ^ 8 ≤ (n + m + 3) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [M_r]
    calc 8 * ((ipcOrList rList).size + G.size + 4)
        ≤ 8 * (2 * (n + m + 3) ^ 9 + 1 + 6 * (n + m + 3) ^ 9 + 4) := by omega
      _ ≤ 8 * (13 * (n + m + 3) ^ 9) := by omega
      _ = 104 * (n + m + 3) ^ 9 := by ring
      _ ≤ 2 ^ 34 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
  have hG_le_Mr : 8 * (G.size + 4) ≤ M_r :=
    calc 8 * (G.size + 4) ≤ 8 * ((ipcOrList rList).size + G.size + 4) := by omega
      _ ≤ M_r := hM_r_g
  let pElimR := cfOrListElim Γ G M_r hG_le_Mr rList hR_branch hM_r_g
  let pG := cfMP pElimR.1 (ctx.cliqueTot a)
  let pWrapped : ClassicalFrege Γ (.imp ipcTop (.disj G .bot)) :=
    cfImpConst ipcTop (cfMP (cfAxDisjIL Γ G .bot) pG)
  let pRes : ClassicalFrege Γ (seqToIPC τ ⟨[], [clauseToAC02 (phpTotalityClause m a)]⟩) :=
    pWrapped.castGoal (by
      change IPCForm.imp ipcTop (.disj (ipcOrList matList) .bot) = _
      rw [← hmat_eq]
      exact seqToIPC_clause_eq τ (phpTotalityClause m a))
  have hM₁_r : M₁ ≤ M_r := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 6 ≤ 9)
    dsimp only [M₁, M_r]
    calc 2 ^ 28 * (n + m + 3) ^ 6 ≤ 2 ^ 28 * (n + m + 3) ^ 9 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 34 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
  have hMr_out : M_r ≤ M_out := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 9 ≤ 10)
    dsimp only [M_r, M_out]
    calc 2 ^ 34 * (n + m + 3) ^ 9 ≤ 2 ^ 34 * (n + m + 3) ^ 10 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
  have hpRes_lines : pRes.lines ≤ 2 ^ 41 * (n + m + 3) ^ 10 := by
    have h1 : pElimR.1.lines ≤ n * (M_r + 3) + 1 := by
      calc pElimR.1.lines ≤ rList.length * (M_r + 3) + 1 := pElimR.2.1
        _ = n * (M_r + 3) + 1 := by rw [hr_len]
    have h2 := ctx.cliqueTot_lines a
    have hlines_eq : pRes.lines = (1 + (pElimR.1.lines + (ctx.cliqueTot a).lines + 1) + 1) + 2 := by
      dsimp only [pRes, pWrapped, pG]
      rw [cfCastGoal_lines, cfImpConst_lines, cfMP_lines, cfAxDisjIL_lines, cfMP_lines]
    rw [hlines_eq]
    have hpow810 : (n + m + 3) ^ 8 ≤ (n + m + 3) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hMr3 : M_r + 3 ≤ (2 ^ 34 + 3) * (n + m + 3) ^ 9 := by dsimp only [M_r]; omega
    have hmul : n * (M_r + 3) ≤ (2 ^ 34 + 3) * (n + m + 3) ^ 10 :=
      calc n * (M_r + 3) ≤ (n + m + 3) * ((2 ^ 34 + 3) * (n + m + 3) ^ 9) :=
            Nat.mul_le_mul (by omega) hMr3
        _ = (2 ^ 34 + 3) * (n + m + 3) ^ 10 := by ring
    calc (1 + (pElimR.1.lines + (ctx.cliqueTot a).lines + 1) + 1) + 2
        ≤ (2 ^ 34 + 3) * (n + m + 3) ^ 10 + 1 + 2 ^ 30 * (n + m + 3) ^ 10 + 5 := by omega
      _ ≤ (2 ^ 34 + 3 + 1 + 2 ^ 30 + 5) * (n + m + 3) ^ 10 := by omega
      _ ≤ 2 ^ 41 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
  have hpRes_sz : cfMaxSizeBound pRes M_out := by
    have hpG_sz : cfMaxSizeBound pG M_out :=
      cfMP_maxSize (cfMaxSizeBound.mono hMr_out pElimR.2.2)
        (cfMaxSizeBound.mono (Nat.le_trans hM₁_r hMr_out) (ctx.cliqueTot_sz a))
    have hG10 : G.size ≤ 6 * (n + m + 3) ^ 10 :=
      Nat.le_trans hG_sq (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by omega) (by omega)))
    have hax_sz : 2 * G.size + IPCForm.bot.size + 2 ≤ M_out := by
      simp only [IPCForm.size]; dsimp only [M_out]
      calc 2 * G.size + 1 + 2 ≤ 12 * (n + m + 3) ^ 10 + 3 * (n + m + 3) ^ 10 := by omega
        _ = 15 * (n + m + 3) ^ 10 := by ring
        _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
    have himp_sz : 2 * (IPCForm.disj G .bot).size + ipcTop.size + 3 ≤ M_out := by
      simp only [IPCForm.size, ipcTop_size]; dsimp only [M_out]
      calc 2 * (1 + G.size + 1) + 3 + 3 ≤ 12 * (n + m + 3) ^ 10 + 10 * (n + m + 3) ^ 10 := by omega
        _ = 22 * (n + m + 3) ^ 10 := by ring
        _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
    exact cfCastGoal_maxSize _ (cfImpConst_maxSize _
      (cfMP_maxSize (cfAxDisjIL_maxSize _ _ _ hax_sz) hpG_sz) himp_sz)
  exact ⟨pRes, hpRes_lines, hpRes_sz⟩

private def cfProvePhpInjectivityClause {Γ : List IPCForm} {n m : Nat}
    (ctx : CCContextProofs Γ n m (2 ^ 28 * (n + m + 3) ^ 6))
    {a₁ a₂ : Fin (m + 1)} (hlt : a₁.1 < a₂.1) (l : Fin m) :
    { p : ClassicalFrege Γ
        (seqToIPC (phpVarMap n m) ⟨[], [clauseToAC02 (phpInjectivityClause m a₁ a₂ l)]⟩) //
      p.lines ≤ 2 ^ 41 * (n + m + 3) ^ 10 ∧
      cfMaxSizeBound p (2 ^ 40 * (n + m + 3) ^ 10) } := by
  let τ := phpVarMap n m
  let M₁ := 2 ^ 28 * (n + m + 3) ^ 6
  let M_in := 2 ^ 36 * (n + m + 3) ^ 8
  let M_out := 2 ^ 39 * (n + m + 3) ^ 9
  let M_fin := 2 ^ 40 * (n + m + 3) ^ 10
  let mat₁ := phpMatIPC n m a₁ l
  let mat₂ := phpMatIPC n m a₂ l
  let G_out : IPCForm := .imp mat₂ .bot
  have hmat₁_sz : mat₁.size ≤ 4 * n + 1 := phpMatIPC_size_le n m a₁ l
  have hmat₂_sz : mat₂.size ≤ 4 * n + 1 := phpMatIPC_size_le n m a₂ l
  have hM₁_in : M₁ ≤ M_in := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 6 ≤ 8)
    dsimp only [M₁, M_in]
    calc 2 ^ 28 * (n + m + 3) ^ 6 ≤ 2 ^ 28 * (n + m + 3) ^ 8 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 36 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
  have hM_in_out : M_in ≤ M_out := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 8 ≤ 9)
    dsimp only [M_in, M_out]
    calc 2 ^ 36 * (n + m + 3) ^ 8 ≤ 2 ^ 36 * (n + m + 3) ^ 9 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 39 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
  have hM_out_fin : M_out ≤ M_fin := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ n + m + 3) (by omega : 9 ≤ 10)
    dsimp only [M_out, M_fin]
    calc 2 ^ 39 * (n + m + 3) ^ 9 ≤ 2 ^ 39 * (n + m + 3) ^ 10 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
  have hpow6 : 1 ≤ (n + m + 3) ^ 6 := Nat.one_le_pow 6 _ (by omega)
  have hpow8 : 1 ≤ (n + m + 3) ^ 8 := Nat.one_le_pow 8 _ (by omega)
  have hpow9 : 1 ≤ (n + m + 3) ^ 9 := Nat.one_le_pow 9 _ (by omega)
  have hpow10 : 1 ≤ (n + m + 3) ^ 10 := Nat.one_le_pow 10 _ (by omega)
  have hne_a : a₁ ≠ a₂ := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  let cList₁ : List IPCForm := List.ofFn (fun i₁ : Fin n =>
    IPCForm.conj (.var (ccRVar n (m + 1) a₁ i₁)) (.var (ccQVar n (m + 1) i₁ l)))
  let cList₂ : List IPCForm := List.ofFn (fun i₂ : Fin n =>
    IPCForm.conj (.var (ccRVar n (m + 1) a₂ i₂)) (.var (ccQVar n (m + 1) i₂ l)))
  let hc₁_fn (i₁ : Fin n) :
      { p : ClassicalFrege Γ
          (.imp (.conj (.var (ccRVar n (m + 1) a₁ i₁)) (.var (ccQVar n (m + 1) i₁ l))) G_out) //
        p.lines ≤ M_out ∧ cfMaxSizeBound p M_out } := by
    let Γ₁ : List IPCForm :=
      .conj (.var (ccRVar n (m + 1) a₁ i₁)) (.var (ccQVar n (m + 1) i₁ l)) :: Γ
    let hc₂_fn (i₂ : Fin n) :
        { p : ClassicalFrege Γ₁
            (.imp (.conj (.var (ccRVar n (m + 1) a₂ i₂)) (.var (ccQVar n (m + 1) i₂ l))) .bot) //
          p.lines ≤ M_in ∧ cfMaxSizeBound p M_in } := by
      let Γ₂ : List IPCForm :=
        .conj (.var (ccRVar n (m + 1) a₂ i₂)) (.var (ccQVar n (m + 1) i₂ l)) :: Γ₁
      let r1 : ClassicalFrege Γ₂ (.var (ccRVar n (m + 1) a₁ i₁)) :=
        cfMP (cfAxConjEL Γ₂ (.var (ccRVar n (m + 1) a₁ i₁)) (.var (ccQVar n (m + 1) i₁ l)))
          (cfHyp (by simp [Γ₂, Γ₁]))
      let q1 : ClassicalFrege Γ₂ (.var (ccQVar n (m + 1) i₁ l)) :=
        cfMP (cfAxConjER Γ₂ (.var (ccRVar n (m + 1) a₁ i₁)) (.var (ccQVar n (m + 1) i₁ l)))
          (cfHyp (by simp [Γ₂, Γ₁]))
      let r2 : ClassicalFrege Γ₂ (.var (ccRVar n (m + 1) a₂ i₂)) :=
        cfMP (cfAxConjEL Γ₂ (.var (ccRVar n (m + 1) a₂ i₂)) (.var (ccQVar n (m + 1) i₂ l)))
          (cfHyp (by simp [Γ₂]))
      let q2 : ClassicalFrege Γ₂ (.var (ccQVar n (m + 1) i₂ l)) :=
        cfMP (cfAxConjER Γ₂ (.var (ccRVar n (m + 1) a₂ i₂)) (.var (ccQVar n (m + 1) i₂ l)))
          (cfHyp (by simp [Γ₂]))
      have hM₁_20 : 20 ≤ M₁ := by
        dsimp only [M₁]
        calc 20 = 20 * 1 := rfl
          _ ≤ 2 ^ 28 * (n + m + 3) ^ 6 := Nat.mul_le_mul (by decide) hpow6
      have hr1_sz : cfMaxSizeBound r1 M₁ :=
        cfMP_maxSize (cfAxConjEL_maxSize _ _ _ (by simp [IPCForm.size]; omega))
          (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      have hq1_sz : cfMaxSizeBound q1 M₁ :=
        cfMP_maxSize (cfAxConjER_maxSize _ _ _ (by simp [IPCForm.size]; omega))
          (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      have hr2_sz : cfMaxSizeBound r2 M₁ :=
        cfMP_maxSize (cfAxConjEL_maxSize _ _ _ (by simp [IPCForm.size]; omega))
          (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      have hq2_sz : cfMaxSizeBound q2 M₁ :=
        cfMP_maxSize (cfAxConjER_maxSize _ _ _ (by simp [IPCForm.size]; omega))
          (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      let hsub : ∀ α ∈ Γ, α ∈ Γ₂ :=
        fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      let pBot : ClassicalFrege Γ₂ .bot :=
        if heq : i₁ = i₂ then
          cfMP (ctx.pnW.weaken hsub)
            (cfMP (cfMP ((ctx.cliqueInj hlt i₁).weaken hsub) r1)
              (r2.castGoal (by rw [heq])))
        else
          cfMP (cfMP (cfMP (cfAxDisjE Γ₂ (.var (ccPVar n (edgeVar n i₁ i₂)))
              (.var (ccP'Var n (edgeVar n i₁ i₂))) .bot)
            (cfSyll (cfMP (cfMP ((ctx.colorEdge i₁ i₂ heq l).weaken hsub) q1) q2)
              (ctx.pnV.weaken hsub)))
            (cfSyll (cfMP (cfMP ((ctx.cliqueEdge hne_a i₁ i₂).weaken hsub) r1) r2)
              (ctx.pnW.weaken hsub)))
            ((ctx.splitPair (edgeVar n i₁ i₂)).weaken hsub)
      have hr1l : r1.lines = 3 := by dsimp only [r1]; rw [cfMP_lines, cfAxConjEL_lines, cfHyp_lines]
      have hq1l : q1.lines = 3 := by dsimp only [q1]; rw [cfMP_lines, cfAxConjER_lines, cfHyp_lines]
      have hr2l : r2.lines = 3 := by dsimp only [r2]; rw [cfMP_lines, cfAxConjEL_lines, cfHyp_lines]
      have hq2l : q2.lines = 3 := by dsimp only [q2]; rw [cfMP_lines, cfAxConjER_lines, cfHyp_lines]
      have hpBot_lines : pBot.lines ≤ 2 ^ 33 * (n + m + 3) ^ 8 + 100 := by
        dsimp only [pBot]
        split_ifs with heq
        · have h1 := ctx.pnW_lines
          have h2 := ctx.cliqueInj_lines hlt i₁
          simp only [cfMP_lines, cfCastGoal_lines, cfWeaken_lines]
          omega
        · have h1 := ctx.colorEdge_lines i₁ i₂ heq l
          have h2 := ctx.cliqueEdge_lines hne_a i₁ i₂
          have h3 := ctx.pnV_lines
          have h4 := ctx.pnW_lines
          have h5 := ctx.splitPair_lines (edgeVar n i₁ i₂)
          simp only [cfMP_lines, cfAxDisjE_lines, cfSyll_lines, cfWeaken_lines]
          omega
      have hpBot_sz : cfMaxSizeBound pBot M₁ := by
        dsimp only [pBot]
        split_ifs with heq
        · exact cfMP_maxSize (cfWeaken_maxSize hsub ctx.pnW_sz)
            (cfMP_maxSize (cfMP_maxSize (cfWeaken_maxSize hsub (ctx.cliqueInj_sz hlt i₁)) hr1_sz)
              (cfCastGoal_maxSize _ hr2_sz))
        · have hpNP : cfMaxSizeBound
              (cfSyll (cfMP (cfMP ((ctx.colorEdge i₁ i₂ heq l).weaken hsub) q1) q2)
                (ctx.pnV.weaken hsub)) M₁ :=
            cfSyll_maxSize (cfMP_maxSize (cfMP_maxSize
              (cfWeaken_maxSize hsub (ctx.colorEdge_sz i₁ i₂ heq l)) hq1_sz) hq2_sz)
              (cfWeaken_maxSize hsub ctx.pnV_sz) (by simp only [IPCForm.size]; omega)
          have hpNP' : cfMaxSizeBound
              (cfSyll (cfMP (cfMP ((ctx.cliqueEdge hne_a i₁ i₂).weaken hsub) r1) r2)
                (ctx.pnW.weaken hsub)) M₁ :=
            cfSyll_maxSize (cfMP_maxSize (cfMP_maxSize
              (cfWeaken_maxSize hsub (ctx.cliqueEdge_sz hne_a i₁ i₂)) hr1_sz) hr2_sz)
              (cfWeaken_maxSize hsub ctx.pnW_sz) (by simp only [IPCForm.size]; omega)
          exact cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
            (cfAxDisjE_maxSize _ _ _ _ (by simp only [IPCForm.size]; omega))
            hpNP) hpNP') (cfWeaken_maxSize hsub (ctx.splitPair_sz (edgeVar n i₁ i₂)))
      let pOut := cfDeduction pBot
      have hpOut_lines : pOut.lines ≤ M_in := by
        have hd := cfDeduction_lines_le pBot
        dsimp only [M_in]
        calc pOut.lines ≤ 5 * pBot.lines := hd
          _ ≤ 5 * (2 ^ 33 * (n + m + 3) ^ 8 + 100 * (n + m + 3) ^ 8) := by omega
          _ = (5 * (2 ^ 33 + 100)) * (n + m + 3) ^ 8 := by ring
          _ ≤ 2 ^ 36 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
      have hpOut_sz : cfMaxSizeBound pOut M_in := by
        refine cfDeduction_maxSize_le hpBot_sz ?_
        simp only [IPCForm.size]
        have hp68 : (n + m + 3) ^ 6 ≤ (n + m + 3) ^ 8 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [M₁, M_in]
        calc 5 * (3 + 2 ^ 28 * (n + m + 3) ^ 6 + 4)
            ≤ 5 * (7 + 2 ^ 28) * (n + m + 3) ^ 6 := by omega
          _ ≤ 2 ^ 36 * (n + m + 3) ^ 6 := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 2 ^ 36 * (n + m + 3) ^ 8 := Nat.mul_le_mul_left _ hp68
      exact ⟨pOut, hpOut_lines, hpOut_sz⟩
    let hc₂_branch : ∀ c₂ ∈ cList₂,
        { p : ClassicalFrege Γ₁ (.imp c₂ .bot) // p.lines ≤ M_in ∧ cfMaxSizeBound p M_in } :=
      ofFnBranch hc₂_fn
    have hc₂_sz : (ipcOrList cList₂).size ≤ 4 * n + 1 := hmat₂_sz
    have hM_c₂ : 8 * ((ipcOrList cList₂).size + IPCForm.bot.size + 4) ≤ M_in := by
      simp only [IPCForm.size]; dsimp only [M_in]
      have hn_8 : n ≤ (n + m + 3) ^ 8 :=
        calc n ≤ n + m + 3 := by omega
          _ = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + m + 3) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 8 * ((ipcOrList cList₂).size + 1 + 4) ≤ 8 * (4 * (n + m + 3) ^ 8 + 6 * (n + m + 3) ^ 8) := by omega
        _ = 80 * (n + m + 3) ^ 8 := by ring
        _ ≤ 2 ^ 36 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    let pElim2 := cfOrListElim Γ₁ .bot M_in (by
      simp only [IPCForm.size]; dsimp only [M_in]
      calc 8 * (1 + 4) = 40 * 1 := rfl
        _ ≤ 2 ^ 36 * (n + m + 3) ^ 8 := Nat.mul_le_mul (by decide) hpow8)
      cList₂ hc₂_branch hM_c₂
    let pOut := cfDeduction pElim2.1
    have hpOut_lines : pOut.lines ≤ M_out := by
      have hd := cfDeduction_lines_le pElim2.1
      have hlen2 : cList₂.length = n := by simp [cList₂]
      have h1 : pElim2.1.lines ≤ n * (M_in + 3) + 1 := by
        calc pElim2.1.lines ≤ cList₂.length * (M_in + 3) + 1 := pElim2.2.1
          _ = n * (M_in + 3) + 1 := by rw [hlen2]
      have hMin3 : M_in + 3 ≤ (2 ^ 36 + 3) * (n + m + 3) ^ 8 := by dsimp only [M_in]; omega
      have hmul : n * (M_in + 3) ≤ (2 ^ 36 + 3) * (n + m + 3) ^ 9 :=
        calc n * (M_in + 3) ≤ (n + m + 3) * ((2 ^ 36 + 3) * (n + m + 3) ^ 8) :=
              Nat.mul_le_mul (by omega) hMin3
          _ = (2 ^ 36 + 3) * (n + m + 3) ^ 9 := by ring
      dsimp only [M_out]
      calc pOut.lines ≤ 5 * pElim2.1.lines := hd
        _ ≤ 5 * ((2 ^ 36 + 3) * (n + m + 3) ^ 9 + 1 * (n + m + 3) ^ 9) := by omega
        _ = (5 * (2 ^ 36 + 4)) * (n + m + 3) ^ 9 := by ring
        _ ≤ 2 ^ 39 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
    have hpOut_sz : cfMaxSizeBound pOut M_out := by
      refine cfDeduction_maxSize_le pElim2.2.2 ?_
      simp only [IPCForm.size]
      have hp89 : (n + m + 3) ^ 8 ≤ (n + m + 3) ^ 9 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [M_in, M_out]
      calc 5 * (3 + 2 ^ 36 * (n + m + 3) ^ 8 + 4)
          ≤ 5 * (7 + 2 ^ 36) * (n + m + 3) ^ 8 := by omega
        _ ≤ 2 ^ 39 * (n + m + 3) ^ 8 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 39 * (n + m + 3) ^ 9 := Nat.mul_le_mul_left _ hp89
    exact ⟨pOut, hpOut_lines, hpOut_sz⟩
  let hc₁_branch : ∀ c₁ ∈ cList₁,
      { p : ClassicalFrege Γ (.imp c₁ G_out) // p.lines ≤ M_out ∧ cfMaxSizeBound p M_out } :=
    ofFnBranch hc₁_fn
  have hM_c₁ : 8 * ((ipcOrList cList₁).size + G_out.size + 4) ≤ M_out := by
    have hGout : G_out.size ≤ 4 * n + 3 := by dsimp only [G_out]; simp [IPCForm.size]; omega
    have h1 : (ipcOrList cList₁).size ≤ 4 * n + 1 := hmat₁_sz
    have hn_9 : n ≤ (n + m + 3) ^ 9 :=
      calc n ≤ n + m + 3 := by omega
        _ = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + m + 3) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [M_out]
    calc 8 * ((ipcOrList cList₁).size + G_out.size + 4)
        ≤ 8 * (8 * (n + m + 3) ^ 9 + 8 * (n + m + 3) ^ 9) := by omega
      _ = 128 * (n + m + 3) ^ 9 := by ring
      _ ≤ 2 ^ 39 * (n + m + 3) ^ 9 := Nat.mul_le_mul_right _ (by decide)
  let pImp := cfOrListElim Γ G_out M_out (by
    have hGout : G_out.size ≤ 4 * n + 3 := by dsimp only [G_out]; simp [IPCForm.size]; omega
    calc 8 * (G_out.size + 4) ≤ 8 * ((ipcOrList cList₁).size + G_out.size + 4) := by omega
      _ ≤ M_out := hM_c₁) cList₁ hc₁_branch hM_c₁
  let pDisj : ClassicalFrege Γ (.disj (.imp mat₁ .bot) (.disj (.imp mat₂ .bot) .bot)) :=
    cfMP (cfImpNegToDisjNeg Γ mat₁ mat₂) pImp.1
  let pWrapped : ClassicalFrege Γ (.imp ipcTop (.disj (.disj (.imp mat₁ .bot)
      (.disj (.imp mat₂ .bot) .bot)) .bot)) :=
    cfImpConst ipcTop (cfMP (cfAxDisjIL Γ _ .bot) pDisj)
  let pRes : ClassicalFrege Γ
      (seqToIPC τ ⟨[], [clauseToAC02 (phpInjectivityClause m a₁ a₂ l)]⟩) :=
    pWrapped.castGoal (by
      have hcl : seqToIPC τ ⟨[], [clauseToAC02 (phpInjectivityClause m a₁ a₂ l)]⟩ =
          IPCForm.imp ipcTop (.disj (.disj (.imp mat₁ .bot) (.disj (.imp mat₂ .bot) .bot)) .bot) := by
        simpa [phpInjectivityClause, τ, ipcOrList, mat₁, mat₂] using
          (seqToIPC_clause_eq τ (phpInjectivityClause m a₁ a₂ l)).symm
      exact hcl.symm)
  have hpRes_lines : pRes.lines ≤ 2 ^ 41 * (n + m + 3) ^ 10 := by
    have hlen1 : cList₁.length = n := by simp [cList₁]
    have h1 : pImp.1.lines ≤ n * (M_out + 3) + 1 := by
      calc pImp.1.lines ≤ cList₁.length * (M_out + 3) + 1 := pImp.2.1
        _ = n * (M_out + 3) + 1 := by rw [hlen1]
    have h2 := cfImpNegToDisjNeg_lines Γ mat₁ mat₂
    have hlines_eq : pRes.lines =
        (1 + ((cfImpNegToDisjNeg Γ mat₁ mat₂).lines + pImp.1.lines + 1) + 1) + 2 := by
      have hpDisj_l : pDisj.lines =
          (cfImpNegToDisjNeg Γ mat₁ mat₂).lines + pImp.1.lines + 1 := by
        dsimp only [pDisj]; exact cfMP_lines _ _
      dsimp only [pRes, pWrapped]
      simp only [cfCastGoal_lines, cfImpConst_lines, cfMP_lines, cfAxDisjIL_lines, hpDisj_l]
    rw [hlines_eq]
    have hMout3 : M_out + 3 ≤ (2 ^ 39 + 3) * (n + m + 3) ^ 9 := by dsimp only [M_out]; omega
    have hmul : n * (M_out + 3) ≤ (2 ^ 39 + 3) * (n + m + 3) ^ 10 :=
      calc n * (M_out + 3) ≤ (n + m + 3) * ((2 ^ 39 + 3) * (n + m + 3) ^ 9) :=
            Nat.mul_le_mul (by omega) hMout3
        _ = (2 ^ 39 + 3) * (n + m + 3) ^ 10 := by ring
    calc (1 + ((cfImpNegToDisjNeg Γ mat₁ mat₂).lines + pImp.1.lines + 1) + 1) + 2
        ≤ (2 ^ 39 + 3) * (n + m + 3) ^ 10 + 1 + 250 + 5 := by omega
      _ ≤ (2 ^ 39 + 3 + 256) * (n + m + 3) ^ 10 := by omega
      _ ≤ 2 ^ 41 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
  have hpRes_sz : cfMaxSizeBound pRes M_fin := by
    have hn_10 : n ≤ (n + m + 3) ^ 10 :=
      calc n ≤ n + m + 3 := by omega
        _ = (n + m + 3) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + m + 3) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpNeg_sz : cfMaxSizeBound (cfImpNegToDisjNeg Γ mat₁ mat₂) M_fin := by
      refine cfMaxSizeBound.mono ?_ (cfImpNegToDisjNeg_maxSize Γ mat₁ mat₂)
      dsimp only [M_fin]
      calc 250 * (mat₁.size + mat₂.size + 6)
          ≤ 250 * (8 * (n + m + 3) ^ 10 + 8 * (n + m + 3) ^ 10) := by omega
        _ = 4000 * (n + m + 3) ^ 10 := by ring
        _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
    have hpDisj_sz : cfMaxSizeBound pDisj M_fin :=
      cfMP_maxSize hpNeg_sz (cfMaxSizeBound.mono hM_out_fin pImp.2.2)
    have hax_sz : 2 * (IPCForm.disj (.imp mat₁ .bot) (.disj (.imp mat₂ .bot) .bot)).size +
        IPCForm.bot.size + 2 ≤ M_fin := by
      simp only [IPCForm.size]; dsimp only [M_fin]
      calc 2 * (1 + (1 + mat₁.size + 1) + (1 + (1 + mat₂.size + 1) + 1)) + 1 + 2
          ≤ 16 * (n + m + 3) ^ 10 + 25 * (n + m + 3) ^ 10 := by omega
        _ = 41 * (n + m + 3) ^ 10 := by ring
        _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
    have himp_sz : 2 * (IPCForm.disj (.disj (.imp mat₁ .bot)
        (.disj (.imp mat₂ .bot) .bot)) .bot).size + ipcTop.size + 3 ≤ M_fin := by
      simp only [IPCForm.size, ipcTop_size]; dsimp only [M_fin]
      calc 2 * (1 + (1 + (1 + mat₁.size + 1) + (1 + (1 + mat₂.size + 1) + 1)) + 1) + 3 + 3
          ≤ 16 * (n + m + 3) ^ 10 + 30 * (n + m + 3) ^ 10 := by omega
        _ = 46 * (n + m + 3) ^ 10 := by ring
        _ ≤ 2 ^ 40 * (n + m + 3) ^ 10 := Nat.mul_le_mul_right _ (by decide)
    exact cfCastGoal_maxSize _ (cfImpConst_maxSize _
      (cfMP_maxSize (cfAxDisjIL_maxSize _ _ _ hax_sz) hpDisj_sz) himp_sz)
  exact ⟨pRes, hpRes_lines, hpRes_sz⟩

private def cfProvePhpCNFClause {Γ : List IPCForm} {n m : Nat}
    (ctx : CCContextProofs Γ n m (2 ^ 28 * (n + m + 3) ^ 6))
    (c : Clause ((m + 1) * m)) (hc : c ∈ phpCNF m) :
    { p : ClassicalFrege Γ (seqToIPC (phpVarMap n m) ⟨[], [clauseToAC02 c]⟩) //
      p.lines ≤ 2 ^ 41 * (n + m + 3) ^ 10 ∧
      cfMaxSizeBound p (2 ^ 40 * (n + m + 3) ^ 10) } := by
  have hdec : (∃ a : Fin (m + 1), c = phpTotalityClause m a) ∨
      (∃ (a₁ a₂ : Fin (m + 1)) (l : Fin m), a₁.1 < a₂.1 ∧ c = phpInjectivityClause m a₁ a₂ l) := by
    rcases List.mem_append.mp hc with hT | hI
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp hT
      exact Or.inl ⟨a, ha.symm⟩
    · rw [List.mem_flatMap] at hI
      obtain ⟨a₁, _, hI1⟩ := hI
      rw [List.mem_flatMap] at hI1
      obtain ⟨a₂, ha₂f, hI2⟩ := hI1
      have hlt : a₁.1 < a₂.1 := of_decide_eq_true (List.mem_filter.mp ha₂f).2
      obtain ⟨l, _, hl⟩ := List.mem_map.mp hI2
      exact Or.inr ⟨a₁, a₂, l, hlt, hl.symm⟩
  -- Use decidable search over `finRange` so the term stays computable.
  match hf : (List.finRange (m + 1)).find? (fun a => decide (c = phpTotalityClause m a)) with
  | some a =>
      have ha_eq : c = phpTotalityClause m a :=
        of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
      rw [ha_eq]
      exact cfProvePhpTotalityClause ctx a
  | none =>
      have hnoTot : ∀ a : Fin (m + 1), c ≠ phpTotalityClause m a := fun a he => by
        have hfind := (List.find?_eq_none.mp hf) a (List.mem_finRange a)
        simp [he] at hfind
      have hInj : ∃ (a₁ a₂ : Fin (m + 1)) (l : Fin m),
          a₁.1 < a₂.1 ∧ c = phpInjectivityClause m a₁ a₂ l := by
        rcases hdec with ⟨a, ha⟩ | ⟨a₁, a₂, l, hlt, hl⟩
        · exact False.elim (hnoTot a ha)
        · exact ⟨a₁, a₂, l, hlt, hl⟩
      let triples : List (Fin (m + 1) × Fin (m + 1) × Fin m) :=
        (List.finRange (m + 1)).flatMap (fun a₁ =>
          ((List.finRange (m + 1)).filter (fun a₂ => decide (a₁.1 < a₂.1))).flatMap (fun a₂ =>
            (List.finRange m).map (fun l => (a₁, a₂, l))))
      match htr : triples.find? (fun t => decide (c = phpInjectivityClause m t.1 t.2.1 t.2.2)) with
      | some (a₁, a₂, l) =>
          have ht := List.find?_eq_some_iff_append.mp htr
          have hmem_tr : (a₁, a₂, l) ∈ triples := by
            rcases ht.2 with ⟨as, bs, hts, _⟩
            rw [hts]; simp
          have hlt : a₁.1 < a₂.1 := by
            dsimp only [triples] at hmem_tr
            rw [List.mem_flatMap] at hmem_tr
            obtain ⟨x, _, h1⟩ := hmem_tr
            rw [List.mem_flatMap] at h1
            obtain ⟨y, hy, h2⟩ := h1
            obtain ⟨z, _, hz⟩ := List.mem_map.mp h2
            cases hz
            exact of_decide_eq_true (List.mem_filter.mp hy).2
          have hceq : c = phpInjectivityClause m a₁ a₂ l := of_decide_eq_true ht.1
          rw [hceq]
          exact cfProvePhpInjectivityClause ctx hlt l
      | none =>
          exfalso
          obtain ⟨a₁, a₂, l, hlt, rfl⟩ := hInj
          have hmem : (a₁, a₂, l) ∈ triples := by
            dsimp only [triples]
            refine List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁,
              List.mem_flatMap.mpr ⟨a₂, List.mem_filter.mpr
                ⟨List.mem_finRange a₂, decide_eq_true hlt⟩,
                List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩⟩
          have hbad := List.find?_eq_none.mp htr (a₁, a₂, l) hmem
          simp at hbad

private theorem phpCNF_length_le (m : Nat) : (phpCNF m).length ≤ 2 * (m + 2) ^ 3 := by
  dsimp only [phpCNF]
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hsum1 := sum_map_le_mul_of_le (List.finRange (m + 1)) (fun i₁ =>
    (((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
      (fun i₂ => (List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j))).length)
    ((m + 1) * m) (fun i₁ _ => by
      rw [List.length_flatMap]
      have hsum2 := sum_map_le_mul_of_le
        ((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val)))
        (fun i₂ => ((List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j)).length)
        m (fun i₂ _ => by simp)
      have hfl : ((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).length ≤
          m + 1 := by
        have := List.length_filter_le (fun i₂ : Fin (m + 1) => decide (i₁.val < i₂.val))
          (List.finRange (m + 1))
        simpa [List.length_finRange] using this
      have hm1 := Nat.mul_le_mul_right m hfl
      omega)
  simp only [List.length_finRange, Nat.mul_assoc] at hsum1
  have hpow13 : m + 1 ≤ (m + 2) ^ 3 := by
    calc m + 1 ≤ m + 2 := by omega
      _ = (m + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (m + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul3 : (m + 1) * ((m + 1) * m) ≤ (m + 2) ^ 3 :=
    calc (m + 1) * ((m + 1) * m)
        ≤ (m + 2) * ((m + 2) * (m + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (m + 2) ^ 3 := by ring
  omega

/-! ## Section 4: Polynomial-Size `Classical-Frege` Proofs of `Φ_{n, k}` -/

private theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos 1) h

private theorem pow2_le_pow2_of_le {c k₀ k : Nat} (h1 : c ≤ 2 ^ k₀) (h2 : k₀ ≤ k) :
    c ≤ 2 ^ k :=
  Nat.le_trans h1 (pow2_le_pow2 h2)

private theorem mul_mul_mul_swap (a b c d : Nat) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Nat.mul_assoc a b (c * d), ← Nat.mul_assoc b c d, Nat.mul_comm b c,
    Nat.mul_assoc c b d, ← Nat.mul_assoc a c (b * d)]

private theorem cliqueColor_phpBot_proof (n m : Nat) :
    ∃ pBot : ClassicalFrege
        [.imp (.var ccUVar) .bot, ipcAndList (cliqueColorHypsIPC n m)] .bot,
      pBot.lines ≤ 2 ^ 166 * (n + m + 3) ^ 57 ∧
      cfMaxSizeBound pBot (2 ^ 73 * (n + m + 3) ^ 20) := by
  let ctx := buildCCContextProofs n m
  let τ := phpVarMap n m
  let Γ₁ : List IPCForm := [.imp (.var ccUVar) .bot, ipcAndList (cliqueColorHypsIPC n m)]
  let M_cl := 2 ^ 40 * (n + m + 3) ^ 10
  let L_cl := 2 ^ 41 * (n + m + 3) ^ 10
  let envRes := cfBuildPhpEnv τ M_cl L_cl (phpCNF m)
    (fun c hc => cfProvePhpCNFClause ctx c hc) [] rfl
    (fun _ h => False.elim (List.not_mem_nil h)) [] (fun _ h => False.elim (List.not_mem_nil h))
  let acc := envRes.1.1
  let env := envRes.1.2
  have hacc_len : acc.length ≤ 2 ^ 42 * (n + m + 3) ^ 13 := by
    have h1 : acc.length ≤ (phpCNF m).length * L_cl := by
      have hraw := envRes.2.2.1
      simp only [List.length_nil, Nat.zero_add] at hraw
      exact hraw
    have h2 := phpCNF_length_le m
    have hm2 : m + 2 ≤ n + m + 3 := by omega
    have hpow3 : (m + 2) ^ 3 ≤ (n + m + 3) ^ 3 := Nat.pow_le_pow_left hm2 3
    have hprod : (phpCNF m).length * L_cl ≤ 2 * (n + m + 3) ^ 3 * (2 ^ 41 * (n + m + 3) ^ 10) :=
      Nat.mul_le_mul (Nat.le_trans h2 (Nat.mul_le_mul_left 2 hpow3)) (Nat.le_refl _)
    have hexp : 2 * (n + m + 3) ^ 3 * (2 ^ 41 * (n + m + 3) ^ 10) = 2 ^ 42 * (n + m + 3) ^ 13 := by
      calc 2 * (n + m + 3) ^ 3 * (2 ^ 41 * (n + m + 3) ^ 10)
          = (2 * 2 ^ 41) * ((n + m + 3) ^ 3 * (n + m + 3) ^ 10) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 ^ 42 * (n + m + 3) ^ 13 := by
            rw [Nat.mul_comm 2 (2 ^ 41), ← Nat.pow_succ, ← Nat.pow_add]
    rw [hexp] at hprod
    exact Nat.le_trans h1 hprod
  obtain ⟨π_php, hπ_php⟩ := buss_frege_php_poly_proof m
  let B : Nat := 4 * n + 1
  have hB : 1 ≤ B := by omega
  have hτ : ∀ v : Fin ((m + 1) * m), (τ v).size ≤ B := phpVarMap_size_le n m
  let r_bot := fregeRefutation_to_classicalFrege_bot τ (env.map Prod.fst ++ Γ₁)
    (fun c hc => List.mem_append_left Γ₁ (envRes.2.2.2.2.2.1 c hc)) B hB hτ π_php
  let pBot_res := cfEmbedAppend env acc envRes.2.1 envRes.2.2.2.2.1 M_cl
    (300000 * (B * π_php.symbolSize) + 150000) envRes.2.2.2.1 r_bot.1 r_bot.2.2.1
  let pBot : ClassicalFrege Γ₁ .bot := pBot_res.1
  have hm2_le : m + 2 ≤ n + m + 3 := by omega
  have hπ_bd : π_php.symbolSize ≤ 2 ^ 49 * (n + m + 3) ^ 19 :=
    Nat.le_trans hπ_php (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm2_le 19))
  have hπ_cube : π_php.symbolSize ^ 3 ≤ 2 ^ 147 * (n + m + 3) ^ 57 := by
    calc π_php.symbolSize ^ 3
        ≤ (2 ^ 49 * (n + m + 3) ^ 19) ^ 3 := Nat.pow_le_pow_left hπ_bd 3
      _ = 2 ^ (49 * 3) * (n + m + 3) ^ (19 * 3) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ 147 * (n + m + 3) ^ 57 := rfl
  have hrBot_lines : r_bot.1.lines ≤ 2 ^ 163 * (n + m + 3) ^ 57 := by
    have h1 := r_bot.2.1
    have hpow57 : 1 ≤ (n + m + 3) ^ 57 := Nat.one_le_pow 57 _ (by omega)
    have h147 : 30000 * 2 ^ 147 + 6 ≤ 2 ^ 163 := by
      have h6 : 6 ≤ 2 ^ 147 := pow2_le_pow2_of_le (by decide : 6 ≤ 2 ^ 3) (by decide)
      calc 30000 * 2 ^ 147 + 6 ≤ 30000 * 2 ^ 147 + 2 ^ 147 := Nat.add_le_add_left h6 _
        _ = (30000 + 1) * 2 ^ 147 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ 16 * 2 ^ 147 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 163 := by rw [← Nat.pow_add]
    calc r_bot.1.lines ≤ 30000 * π_php.symbolSize ^ 3 + 6 := h1
      _ ≤ 30000 * (2 ^ 147 * (n + m + 3) ^ 57) + 6 * (n + m + 3) ^ 57 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hπ_cube) (Nat.mul_le_mul_left 6 hpow57)
      _ = (30000 * 2 ^ 147 + 6) * (n + m + 3) ^ 57 := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 2 ^ 163 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ h147
  have hpBot_lines : pBot.lines ≤ 2 ^ 166 * (n + m + 3) ^ 57 := by
    have h1 := pBot_res.2.1
    have hpow1357 : (n + m + 3) ^ 13 ≤ (n + m + 3) ^ 57 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hacc2 : acc.length ≤ 2 ^ 42 * (n + m + 3) ^ 57 :=
      Nat.le_trans hacc_len (Nat.mul_le_mul_left _ hpow1357)
    have h42_163 : 2 ^ 42 ≤ 2 ^ 163 := Nat.pow_le_pow_right (by decide) (by omega)
    have hcoeff : 2 ^ 42 + 3 * 2 ^ 163 ≤ 2 ^ 166 :=
      calc 2 ^ 42 + 3 * 2 ^ 163 ≤ 2 ^ 163 + 3 * 2 ^ 163 := Nat.add_le_add_right h42_163 _
        _ = (1 + 3) * 2 ^ 163 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ 3 * 2 ^ 163 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 166 := by rw [← Nat.pow_add]
    calc pBot.lines ≤ acc.length + 3 * r_bot.1.lines := h1
      _ ≤ 2 ^ 42 * (n + m + 3) ^ 57 + 3 * (2 ^ 163 * (n + m + 3) ^ 57) :=
          Nat.add_le_add hacc2 (Nat.mul_le_mul_left 3 hrBot_lines)
      _ = (2 ^ 42 + 3 * 2 ^ 163) * (n + m + 3) ^ 57 := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 2 ^ 166 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ hcoeff
  have hB_le : B ≤ 4 * (n + m + 3) := by dsimp only [B]; omega
  have hMrBot_bd : 300000 * (B * π_php.symbolSize) + 150000 ≤ 2 ^ 71 * (n + m + 3) ^ 20 := by
    have hBp : B * π_php.symbolSize ≤ 2 ^ 51 * (n + m + 3) ^ 20 :=
      calc B * π_php.symbolSize
          ≤ 4 * (n + m + 3) * (2 ^ 49 * (n + m + 3) ^ 19) := Nat.mul_le_mul hB_le hπ_bd
        _ = (4 * 2 ^ 49) * ((n + m + 3) * (n + m + 3) ^ 19) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 ^ 51 * (n + m + 3) ^ 20 := by
            rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm (2 ^ 2) _, ← Nat.pow_add,
              Nat.mul_comm (n + m + 3) _, ← Nat.pow_succ]
    have hpow20 : 1 ≤ (n + m + 3) ^ 20 := Nat.one_le_pow 20 _ (by omega)
    have h51 : 300000 * 2 ^ 51 + 150000 ≤ 2 ^ 71 := by
      have h15 : 150000 ≤ 2 ^ 51 :=
        pow2_le_pow2_of_le (by decide : 150000 ≤ 2 ^ 18) (by decide)
      calc 300000 * 2 ^ 51 + 150000 ≤ 300000 * 2 ^ 51 + 2 ^ 51 := Nat.add_le_add_left h15 _
        _ = (300000 + 1) * 2 ^ 51 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ 20 * 2 ^ 51 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 71 := by rw [← Nat.pow_add]
    calc 300000 * (B * π_php.symbolSize) + 150000
        ≤ 300000 * (2 ^ 51 * (n + m + 3) ^ 20) + 150000 * (n + m + 3) ^ 20 :=
          Nat.add_le_add (Nat.mul_le_mul_left 300000 hBp) (Nat.mul_le_mul_left 150000 hpow20)
      _ = (300000 * 2 ^ 51 + 150000) * (n + m + 3) ^ 20 := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 2 ^ 71 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h51
  have hM_cl_le : M_cl ≤ 2 ^ 71 * (n + m + 3) ^ 20 := by
    have hp1020 : (n + m + 3) ^ 10 ≤ (n + m + 3) ^ 20 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h40_71 : 2 ^ 40 ≤ 2 ^ 71 := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [M_cl]
    calc 2 ^ 40 * (n + m + 3) ^ 10 ≤ 2 ^ 40 * (n + m + 3) ^ 20 := Nat.mul_le_mul_left _ hp1020
      _ ≤ 2 ^ 71 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h40_71
  have hpBot_sz : cfMaxSizeBound pBot (2 ^ 73 * (n + m + 3) ^ 20) := by
    have hpow20 : 1 ≤ (n + m + 3) ^ 20 := Nat.one_le_pow 20 _ (by omega)
    refine cfMaxSizeBound.mono ?_ pBot_res.2.2
    have hmx : max M_cl (300000 * (B * π_php.symbolSize) + 150000) ≤
        2 ^ 71 * (n + m + 3) ^ 20 := max_le hM_cl_le hMrBot_bd
    have h2_71 : 2 ≤ 2 ^ 71 := pow2_le_pow2_of_le (by decide : 2 ≤ 2 ^ 1) (by decide)
    have h73 : 3 * 2 ^ 71 + 2 ≤ 2 ^ 73 :=
      calc 3 * 2 ^ 71 + 2 ≤ 3 * 2 ^ 71 + 2 ^ 71 := Nat.add_le_add_left h2_71 _
        _ = (3 + 1) * 2 ^ 71 := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ 73 := by rw [show (3 + 1 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    calc 3 * max M_cl (300000 * (B * π_php.symbolSize) + 150000) + 2
        ≤ 3 * (2 ^ 71 * (n + m + 3) ^ 20) + 2 * (n + m + 3) ^ 20 :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 hmx) (Nat.mul_le_mul_left 2 hpow20)
      _ = (3 * 2 ^ 71 + 2) * (n + m + 3) ^ 20 := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 2 ^ 73 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h73
  exact ⟨pBot, hpBot_lines, hpBot_sz⟩

private theorem cliqueColorImp_classicalFrege_poly_aux (n m : Nat) :
    ∃ π : ClassicalFrege [] (cliqueColorImp n (m + 1)).toIPCForm,
      π.lines ≤ 2 ^ 260 * (n + m + 3) ^ 80 ∧
      π.symbolSize ≤ 2 ^ 260 * (n + m + 3) ^ 80 := by
  let Hs := cliqueColorHypsIPC n m
  let u : IPCForm := .var ccUVar
  let C : IPCForm := ipcAndList Hs
  let Γ₁ : List IPCForm := [.imp u .bot, C]
  have hC_sz : C.size ≤ 100 * (n + m + 3) ^ 6 := cliqueColorHypsIPC_andList_size_le n m
  have hHs_len : Hs.length = n * n + 2 := cliqueColorHypsIPC_length n m
  have hpow6 : 1 ≤ (n + m + 3) ^ 6 := Nat.one_le_pow 6 _ (by omega)
  have hnn2 : n * n + 2 ≤ (n + m + 3) ^ 2 := by
    have hsq : (n + m + 3) ^ 2 = n * n + 2 * n * m + m * m + 6 * n + 6 * m + 9 := by ring
    omega
  have hchain_sz : (ipcImpChain Hs u).size ≤ 100 * (n + m + 3) ^ 6 := by
    rw [← cliqueColorImp_toIPCForm_eq n m, toIPCForm_size]
    have hcc := cliqueColorImp_size_le n (m + 1)
    have h1 : n + (m + 1) + 2 = n + m + 3 := by omega
    rw [h1] at hcc
    have hp46 : (n + m + 3) ^ 4 ≤ (n + m + 3) ^ 6 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans hcc (Nat.mul_le_mul (by decide) hp46)
  -- Branch 1: `u` holds (`Γ = [u]`).
  let pU_body := cfImpConstList (cfHyp (show u ∈ [u] by simp)) Hs
  let pU_branch : ClassicalFrege [] (.imp u (ipcImpChain Hs u)) := cfDeduction pU_body.1
  have hpU_lines : pU_branch.lines ≤ 5 * (2 * (n * n + 2) + 1) := by
    have h1 : pU_body.1.lines = 1 + 2 * (n * n + 2) := by
      calc pU_body.1.lines = (cfHyp (show u ∈ [u] by simp)).lines + 2 * Hs.length := pU_body.2.1
        _ = 1 + 2 * (n * n + 2) := by rw [cfHyp_lines, hHs_len]
    dsimp only [pU_branch]
    have hd := cfDeduction_lines_le pU_body.1
    omega
  have hpU_sz : cfMaxSizeBound pU_branch (2 ^ 13 * (n + m + 3) ^ 6) := by
    let M₀ := 100 * (n + m + 3) ^ 6
    have hhyp_sz : cfMaxSizeBound (cfHyp (show u ∈ [u] by simp)) M₀ :=
      cfHyp_maxSize _ (by
        simp only [u, IPCForm.size]; dsimp only [M₀]
        calc 1 = 1 * 1 := rfl
          _ ≤ 100 * (n + m + 3) ^ 6 := Nat.mul_le_mul (by decide) hpow6)
    have hbody_sz := pU_body.2.2 M₀ hhyp_sz
      (fun h hh => Nat.le_trans (cliqueColorHypsIPC_item_size_le n m h hh) (by
        have hp46 : (n + m + 3) ^ 4 ≤ (n + m + 3) ^ 6 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [M₀]; exact Nat.mul_le_mul (by decide) hp46))
      hchain_sz
    refine cfDeduction_maxSize_le hbody_sz ?_
    simp only [u, IPCForm.size]
    dsimp only [M₀]
    calc 5 * (1 + (4 * (100 * (n + m + 3) ^ 6) + 4) + 4)
        ≤ 5 * (400 * (n + m + 3) ^ 6 + 9 * (n + m + 3) ^ 6) := by omega
      _ = 2045 * (n + m + 3) ^ 6 := by rw [← Nat.add_mul, ← Nat.mul_assoc]
      _ ≤ 2 ^ 13 * (n + m + 3) ^ 6 := Nat.mul_le_mul_right _ (by decide)
  -- Branch 2: `¬u` holds (`Γ₁ = [.imp u .bot, C]`), reduce to `buss_frege_php_poly_proof m`.
  obtain ⟨pBot, hpBot_lines, hpBot_sz⟩ := cliqueColor_phpBot_proof n m
  -- Discharge `C` and `¬u` via `cfDeduction` + `cfAndListImpToImpChain`.
  let pBot_swap : ClassicalFrege [C, .imp u .bot] .bot :=
    pBot.weaken (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_cons_of_mem _ (List.mem_cons_self)
      · rcases List.mem_cons.mp hx2 with rfl | hnil
        · exact List.mem_cons_self
        · exact False.elim (List.not_mem_nil hnil))
  let pC_bot : ClassicalFrege [.imp u .bot] (.imp C .bot) := cfDeduction pBot_swap
  let pC_u : ClassicalFrege [.imp u .bot] (.imp C u) :=
    cfSyll pC_bot (cfAxEFQ [.imp u .bot] u)
  let pConv := cfAndListImpToImpChain [.imp u .bot] Hs u
  let pNu_body : ClassicalFrege [.imp u .bot] (ipcImpChain Hs u) := cfMP pConv.1 pC_u
  let pNu_branch : ClassicalFrege [] (.imp (.imp u .bot) (ipcImpChain Hs u)) :=
    cfDeduction pNu_body
  let pGoalChain : ClassicalFrege [] (ipcImpChain Hs u) :=
    cfMP (cfMP (cfMP (cfAxDisjE [] u (.imp u .bot) (ipcImpChain Hs u))
      pU_branch) pNu_branch) (cfAxLEM [] u)
  let pFinal : ClassicalFrege [] (cliqueColorImp n (m + 1)).toIPCForm :=
    pGoalChain.castGoal (cliqueColorImp_toIPCForm_eq n m).symm
  have hpNu_lines : pNu_branch.lines ≤ 2 ^ 171 * (n + m + 3) ^ 57 := by
    have hd1 := cfDeduction_lines_le pBot_swap
    have hd2 := cfDeduction_lines_le pNu_body
    have hconv : pConv.1.lines ≤ 890 * (n * n + 2) + 40 := by
      calc pConv.1.lines ≤ 890 * Hs.length + 40 := pConv.2.1
        _ = 890 * (n * n + 2) + 40 := by rw [hHs_len]
    have hsw : pBot_swap.lines = pBot.lines := cfWeaken_lines _ _
    have hpCu : pC_u.lines = pC_bot.lines + 6 := by
      dsimp only [pC_u]; rw [cfSyll_lines, cfAxEFQ_lines]
    have hpNb : pNu_body.lines = pConv.1.lines + pC_u.lines + 1 := by
      dsimp only [pNu_body]; rw [cfMP_lines]
    have hpow257 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 57 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow57 : 1 ≤ (n + m + 3) ^ 57 := Nat.one_le_pow 57 _ (by omega)
    have hnn57 : n * n + 2 ≤ (n + m + 3) ^ 57 := Nat.le_trans hnn2 hpow257
    have h937 : 937 ≤ 2 ^ 166 :=
      pow2_le_pow2_of_le (by decide : 937 ≤ 2 ^ 10) (by decide)
    have hc171 : 5 * (890 + 5 * 2 ^ 166 + 47) ≤ 2 ^ 171 :=
      calc 5 * (890 + 5 * 2 ^ 166 + 47)
          = 5 * (937 + 5 * 2 ^ 166) := by
            rw [Nat.add_right_comm 890 _ 47]
        _ ≤ 5 * (2 ^ 166 + 5 * 2 ^ 166) := Nat.mul_le_mul_left 5 (Nat.add_le_add_right h937 _)
        _ = 5 * ((1 + 5) * 2 ^ 166) := by rw [Nat.add_mul, Nat.one_mul]
        _ = (5 * 6) * 2 ^ 166 := by rw [Nat.mul_assoc]
        _ ≤ 2 ^ 5 * 2 ^ 166 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 171 := by rw [← Nat.pow_add]
    have hpNb_bd : pNu_body.lines ≤ (890 + 5 * 2 ^ 166 + 47) * (n + m + 3) ^ 57 := by
      have hpCb_bd : pC_bot.lines ≤ 5 * (2 ^ 166 * (n + m + 3) ^ 57) :=
        Nat.le_trans hd1 (Nat.mul_le_mul_left 5 (hsw ▸ hpBot_lines))
      have hconv57 : pConv.1.lines ≤ 890 * (n + m + 3) ^ 57 + 40 * (n + m + 3) ^ 57 := by
        calc pConv.1.lines ≤ 890 * (n * n + 2) + 40 := hconv
          _ ≤ 890 * (n + m + 3) ^ 57 + 40 * (n + m + 3) ^ 57 :=
              Nat.add_le_add (Nat.mul_le_mul_left 890 hnn57) (Nat.mul_le_mul_left 40 hpow57)
      calc pNu_body.lines = pConv.1.lines + (pC_bot.lines + 6) + 1 := by rw [hpNb, hpCu]
        _ = pConv.1.lines + (pC_bot.lines + 7) := by omega
        _ ≤ (890 * (n + m + 3) ^ 57 + 40 * (n + m + 3) ^ 57) +
              (5 * (2 ^ 166 * (n + m + 3) ^ 57) + 7 * (n + m + 3) ^ 57) :=
            Nat.add_le_add hconv57 (Nat.add_le_add hpCb_bd (Nat.mul_le_mul_left 7 hpow57))
        _ = (890 * (n + m + 3) ^ 57 + 40 * (n + m + 3) ^ 57) +
              ((5 * 2 ^ 166) * (n + m + 3) ^ 57 + 7 * (n + m + 3) ^ 57) := by
            rw [Nat.mul_assoc 5 (2 ^ 166)]
        _ = (890 + 40 + 5 * 2 ^ 166 + 7) * (n + m + 3) ^ 57 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
            exact (Nat.add_assoc _ _ _).symm
        _ = (890 + 5 * 2 ^ 166 + 47) * (n + m + 3) ^ 57 := by
            rw [Nat.add_right_comm 890 40 (5 * 2 ^ 166),
              Nat.add_assoc (890 + 5 * 2 ^ 166) 40 7]
    dsimp only [pNu_branch]
    calc pNu_branch.lines ≤ 5 * pNu_body.lines := hd2
      _ ≤ 5 * ((890 + 5 * 2 ^ 166 + 47) * (n + m + 3) ^ 57) := Nat.mul_le_mul_left 5 hpNb_bd
      _ = (5 * (890 + 5 * 2 ^ 166 + 47)) * (n + m + 3) ^ 57 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ 171 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ hc171
  have hpFinal_lines : pFinal.lines ≤ 2 ^ 260 * (n + m + 3) ^ 80 := by
    have hpow257 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 57 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow57 : 1 ≤ (n + m + 3) ^ 57 := Nat.one_le_pow 57 _ (by omega)
    have hpow57_80 : (n + m + 3) ^ 57 ≤ (n + m + 3) ^ 80 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hU2 : pU_branch.lines ≤ 15 * (n + m + 3) ^ 57 := by omega
    have h20_171 : 20 ≤ 2 ^ 171 :=
      pow2_le_pow2_of_le (by decide : 20 ≤ 2 ^ 5) (by decide)
    have hc173 : 15 + 2 ^ 171 + 5 ≤ 2 ^ 173 :=
      calc 15 + 2 ^ 171 + 5 = 20 + 2 ^ 171 := by omega
        _ ≤ 2 ^ 171 + 2 ^ 171 := Nat.add_le_add_right h20_171 _
        _ = (1 + 1) * 2 ^ 171 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ 2 * 2 ^ 171 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 173 := by rw [← Nat.pow_add]
    have h173_260 : 2 ^ 173 ≤ 2 ^ 260 := pow2_le_pow2 (by decide : 173 ≤ 260)
    dsimp only [pFinal, pGoalChain]
    rw [cfCastGoal_lines, cfMP_lines, cfMP_lines, cfMP_lines, cfAxDisjE_lines, cfAxLEM_lines]
    calc 1 + pU_branch.lines + 1 + pNu_branch.lines + 1 + 1 + 1
        = pU_branch.lines + pNu_branch.lines + 5 := by omega
      _ ≤ (15 * (n + m + 3) ^ 57 + 2 ^ 171 * (n + m + 3) ^ 57) + 5 * (n + m + 3) ^ 57 :=
          Nat.add_le_add (Nat.add_le_add hU2 hpNu_lines) (Nat.mul_le_mul_left 5 hpow57)
      _ = (15 + 2 ^ 171 + 5) * (n + m + 3) ^ 57 := by rw [Nat.add_mul, Nat.add_mul]
      _ ≤ 2 ^ 173 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ hc173
      _ ≤ 2 ^ 260 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ h173_260
      _ ≤ 2 ^ 260 * (n + m + 3) ^ 80 := Nat.mul_le_mul_left _ hpow57_80
  have hpFinal_sz : cfMaxSizeBound pFinal (2 ^ 83 * (n + m + 3) ^ 20) := by
    have hp620 : (n + m + 3) ^ 6 ≤ (n + m + 3) ^ 20 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow20 : 1 ≤ (n + m + 3) ^ 20 := Nat.one_le_pow 20 _ (by omega)
    have hC_20 : C.size ≤ 100 * (n + m + 3) ^ 20 :=
      Nat.le_trans hC_sz (Nat.mul_le_mul_left 100 hp620)
    have hch_20 : (ipcImpChain Hs u).size ≤ 100 * (n + m + 3) ^ 20 :=
      Nat.le_trans hchain_sz (Nat.mul_le_mul_left 100 hp620)
    have hpC_bot_sz : cfMaxSizeBound pC_bot (2 ^ 76 * (n + m + 3) ^ 20) := by
      refine cfDeduction_maxSize_le (cfWeaken_maxSize _ hpBot_sz) ?_
      have h520 : 520 ≤ 2 ^ 73 :=
        pow2_le_pow2_of_le (by decide : 520 ≤ 2 ^ 10) (by decide)
      have hc76 : 5 * (100 + 2 ^ 73 + 4) ≤ 2 ^ 76 :=
        calc 5 * (100 + 2 ^ 73 + 4)
            = 5 * (104 + 2 ^ 73) := by rw [Nat.add_right_comm 100 _ 4]
          _ = 520 + 5 * 2 ^ 73 := by rw [Nat.mul_add]
          _ ≤ 2 ^ 73 + 5 * 2 ^ 73 := Nat.add_le_add_right h520 _
          _ = (1 + 5) * 2 ^ 73 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 2 ^ 3 * 2 ^ 73 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 76 := by rw [← Nat.pow_add]
      calc 5 * (C.size + 2 ^ 73 * (n + m + 3) ^ 20 + 4)
          ≤ 5 * (100 * (n + m + 3) ^ 20 + 2 ^ 73 * (n + m + 3) ^ 20 + 4 * (n + m + 3) ^ 20) :=
            Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.add_le_add_right hC_20 _)
              (Nat.mul_le_mul_left 4 hpow20))
        _ = (5 * (100 + 2 ^ 73 + 4)) * (n + m + 3) ^ 20 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc]
        _ ≤ 2 ^ 76 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ hc76
    have hpCu_sz : cfMaxSizeBound pC_u (2 ^ 77 * (n + m + 3) ^ 20) := by
      have h76_77 : 2 ^ 76 ≤ 2 ^ 77 := pow2_le_pow2 (by decide : 76 ≤ 77)
      have h76 : cfMaxSizeBound pC_bot (2 ^ 77 * (n + m + 3) ^ 20) :=
        cfMaxSizeBound.mono (Nat.mul_le_mul_right _ h76_77) hpC_bot_sz
      have h3_77 : 3 ≤ 2 ^ 77 :=
        pow2_le_pow2_of_le (by decide : 3 ≤ 2 ^ 2) (by decide)
      have h600_77 : 600 ≤ 2 ^ 77 :=
        pow2_le_pow2_of_le (by decide : 600 ≤ 2 ^ 10) (by decide)
      refine cfSyll_maxSize h76 (cfAxEFQ_maxSize _ _ (by
        simp only [u, IPCForm.size]
        exact Nat.mul_le_mul h3_77 hpow20)) ?_
      simp only [u, IPCForm.size]
      calc 3 * C.size + 2 * 1 + 2 * 1 + 7 ≤ 300 * (n + m + 3) ^ 20 + 11 * (n + m + 3) ^ 20 := by omega
        _ = (300 + 11) * (n + m + 3) ^ 20 := (Nat.add_mul _ _ _).symm
        _ ≤ 600 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 77 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h600_77
    have hpConv_sz : cfMaxSizeBound pConv.1 (2 ^ 77 * (n + m + 3) ^ 20) := by
      refine cfMaxSizeBound.mono ?_ pConv.2.2
      simp only [u, IPCForm.size]
      have h211 : 1000 * 211 ≤ 2 ^ 77 :=
        pow2_le_pow2_of_le (by decide : 1000 * 211 ≤ 2 ^ 18) (by decide)
      calc 1000 * (C.size + (ipcImpChain Hs u).size + 1 + 10)
          = 1000 * (C.size + (ipcImpChain Hs u).size + 11) := by
            rw [Nat.add_assoc (C.size + (ipcImpChain Hs u).size) 1 10]
        _ ≤ 1000 * (100 * (n + m + 3) ^ 20 + 100 * (n + m + 3) ^ 20 + 11 * (n + m + 3) ^ 20) :=
            Nat.mul_le_mul_left 1000 (Nat.add_le_add (Nat.add_le_add hC_20 hch_20)
              (Nat.mul_le_mul_left 11 hpow20))
        _ = (1000 * (100 + 100 + 11)) * (n + m + 3) ^ 20 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc]
        _ ≤ 2 ^ 77 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h211
    have hpNu_sz : cfMaxSizeBound pNu_branch (2 ^ 80 * (n + m + 3) ^ 20) := by
      refine cfDeduction_maxSize_le (cfMP_maxSize hpConv_sz hpCu_sz) ?_
      simp only [u, IPCForm.size]
      have h35 : 35 ≤ 2 ^ 77 :=
        pow2_le_pow2_of_le (by decide : 35 ≤ 2 ^ 6) (by decide)
      have hc80 : 5 * (7 + 2 ^ 77) ≤ 2 ^ 80 :=
        calc 5 * (7 + 2 ^ 77) = 35 + 5 * 2 ^ 77 := by rw [Nat.mul_add]
          _ ≤ 2 ^ 77 + 5 * 2 ^ 77 := Nat.add_le_add_right h35 _
          _ = (1 + 5) * 2 ^ 77 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 2 ^ 3 * 2 ^ 77 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 80 := by rw [← Nat.pow_add]
      calc 5 * (3 + 2 ^ 77 * (n + m + 3) ^ 20 + 4)
          = 5 * (7 + 2 ^ 77 * (n + m + 3) ^ 20) := by
            rw [Nat.add_right_comm 3 _ 4]
        _ ≤ 5 * (7 * (n + m + 3) ^ 20 + 2 ^ 77 * (n + m + 3) ^ 20) :=
            Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hpow20) _)
        _ = (5 * (7 + 2 ^ 77)) * (n + m + 3) ^ 20 := by
            rw [← Nat.add_mul, ← Nat.mul_assoc]
        _ ≤ 2 ^ 80 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ hc80
    have hpU_big : cfMaxSizeBound pU_branch (2 ^ 80 * (n + m + 3) ^ 20) :=
      cfMaxSizeBound.mono (by
        have h13_80 : 2 ^ 13 ≤ 2 ^ 80 := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ 13 * (n + m + 3) ^ 6 ≤ 2 ^ 13 * (n + m + 3) ^ 20 := Nat.mul_le_mul_left _ hp620
          _ ≤ 2 ^ 80 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h13_80) hpU_sz
    have haxD_sz : cfMaxSizeBound (cfAxDisjE [] u (.imp u .bot) (ipcImpChain Hs u))
        (2 ^ 80 * (n + m + 3) ^ 20) := by
      refine cfAxDisjE_maxSize _ _ _ _ ?_
      simp only [u, IPCForm.size]
      have h314 : 314 ≤ 2 ^ 80 :=
        pow2_le_pow2_of_le (by decide : 314 ≤ 2 ^ 9) (by decide)
      calc 2 * 1 + 2 * (1 + 1 + 1) + 3 * (ipcImpChain Hs u).size + 6
          ≤ 300 * (n + m + 3) ^ 20 + 14 * (n + m + 3) ^ 20 := by omega
        _ = 314 * (n + m + 3) ^ 20 := (Nat.add_mul 300 14 _).symm
        _ ≤ 2 ^ 80 * (n + m + 3) ^ 20 := Nat.mul_le_mul_right _ h314
    have hlem_sz : cfMaxSizeBound (cfAxLEM [] u) (2 ^ 80 * (n + m + 3) ^ 20) := by
      refine cfAxLEM_maxSize _ _ ?_
      simp only [u, IPCForm.size]
      have h5 : 5 ≤ 2 ^ 80 :=
        pow2_le_pow2_of_le (by decide : 5 ≤ 2 ^ 3) (by decide)
      calc 2 * 1 + 3 = 5 * 1 := rfl
        _ ≤ 2 ^ 80 * (n + m + 3) ^ 20 := Nat.mul_le_mul h5 hpow20
    have h80_83 : 2 ^ 80 ≤ 2 ^ 83 := pow2_le_pow2 (by decide : 80 ≤ 83)
    exact cfCastGoal_maxSize _ (cfMaxSizeBound.mono (Nat.mul_le_mul_right _ h80_83)
      (cfMP_maxSize (cfMP_maxSize (cfMP_maxSize haxD_sz hpU_big) hpNu_sz) hlem_sz))
  have hpFinal_sym : pFinal.symbolSize ≤ 2 ^ 260 * (n + m + 3) ^ 80 := by
    have hsym := ClassicalFrege.symbolSize_le_mul pFinal (2 ^ 83 * (n + m + 3) ^ 20) hpFinal_sz
    have hline_bd : pFinal.lines ≤ 2 ^ 173 * (n + m + 3) ^ 57 := by
      have hpow257 : (n + m + 3) ^ 2 ≤ (n + m + 3) ^ 57 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow57 : 1 ≤ (n + m + 3) ^ 57 := Nat.one_le_pow 57 _ (by omega)
      have hU2 : pU_branch.lines ≤ 15 * (n + m + 3) ^ 57 := by omega
      have h20_171 : 20 ≤ 2 ^ 171 :=
        pow2_le_pow2_of_le (by decide : 20 ≤ 2 ^ 5) (by decide)
      have hc173 : 15 + 2 ^ 171 + 5 ≤ 2 ^ 173 :=
        calc 15 + 2 ^ 171 + 5 = 20 + 2 ^ 171 := by omega
          _ ≤ 2 ^ 171 + 2 ^ 171 := Nat.add_le_add_right h20_171 _
          _ = (1 + 1) * 2 ^ 171 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 2 ^ 2 * 2 ^ 171 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 173 := by rw [← Nat.pow_add]
      dsimp only [pFinal, pGoalChain]
      rw [cfCastGoal_lines, cfMP_lines, cfMP_lines, cfMP_lines, cfAxDisjE_lines, cfAxLEM_lines]
      calc 1 + pU_branch.lines + 1 + pNu_branch.lines + 1 + 1 + 1
          = pU_branch.lines + pNu_branch.lines + 5 := by omega
        _ ≤ (15 * (n + m + 3) ^ 57 + 2 ^ 171 * (n + m + 3) ^ 57) + 5 * (n + m + 3) ^ 57 :=
            Nat.add_le_add (Nat.add_le_add hU2 hpNu_lines) (Nat.mul_le_mul_left 5 hpow57)
        _ = (15 + 2 ^ 171 + 5) * (n + m + 3) ^ 57 := by rw [Nat.add_mul, Nat.add_mul]
        _ ≤ 2 ^ 173 * (n + m + 3) ^ 57 := Nat.mul_le_mul_right _ hc173
    have hpow77 : (n + m + 3) ^ 77 ≤ (n + m + 3) ^ 80 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h256_260 : 2 ^ 256 ≤ 2 ^ 260 := pow2_le_pow2 (by decide : 256 ≤ 260)
    calc pFinal.symbolSize
        ≤ pFinal.lines * (2 ^ 83 * (n + m + 3) ^ 20) := hsym
      _ ≤ (2 ^ 173 * (n + m + 3) ^ 57) * (2 ^ 83 * (n + m + 3) ^ 20) :=
          Nat.mul_le_mul_right _ hline_bd
      _ = 2 ^ 256 * (n + m + 3) ^ 77 := by
          rw [mul_mul_mul_swap, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ 260 * (n + m + 3) ^ 77 := Nat.mul_le_mul_right _ h256_260
      _ ≤ 2 ^ 260 * (n + m + 3) ^ 80 := Nat.mul_le_mul_left _ hpow77
  exact ⟨pFinal, hpFinal_lines, hpFinal_sym⟩

/-- **Polynomial-Size `Classical-Frege` Proofs of `Φ_{n, k}`:**
for every `n : Nat` and `1 ≤ k`, there exists an explicit `ClassicalFrege [] (cliqueColorImp n k).toIPCForm`
derivation whose line count and total symbol size are bounded by `2^260 * (n + k + 2)^80`. -/
theorem cliqueColorImp_classicalFrege_poly_proof (n k : Nat) (hk : 1 ≤ k) :
    ∃ π : ClassicalFrege [] (cliqueColorImp n k).toIPCForm,
      π.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 ∧
      π.symbolSize ≤ 2 ^ 260 * (n + k + 2) ^ 80 := by
  have hkm : (k - 1) + 1 = k := by omega
  have heq : n + (k - 1) + 3 = n + k + 2 := by omega
  obtain ⟨π, hl, hs⟩ := cliqueColorImp_classicalFrege_poly_aux n (k - 1)
  have h1 : ∃ π' : ClassicalFrege [] (cliqueColorImp n ((k - 1) + 1)).toIPCForm,
      π'.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 ∧
      π'.symbolSize ≤ 2 ^ 260 * (n + k + 2) ^ 80 := by
    rw [← heq]
    exact ⟨π, hl, hs⟩
  rwa [hkm] at h1

/-! ## Section 5: Strict `p`-Domination `IPC_→ ≤_p IPC-Frege ⊊_p Classical-Frege` & Speedup Atlas -/

/-- **Unconditional Refutation of Polynomial-Size `IPC-Frege` Claims:**
there do NOT exist constants `C d : Nat` such that every intuitionistically valid `ImpForm`
admits an `IPCFrege [] φ.toIPCForm` derivation of line count at most `C * φ.size ^ d`. -/
theorem no_polysize_ipcFrege_proofs_for_ipcImp_tautologies :
    ¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCFrege [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d := by
  rintro ⟨C, d, hpoly⟩
  let A := 4 * (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 + 4
  let E := 3 * max (32 * d) 16
  obtain ⟨t, ht, hgap⟩ := exists_pow2_gt_mul_pow A E
  let n := 256 * t ^ 8
  let k := t ^ 2 + 1
  have hk : 1 ≤ k := by omega
  have hval : kripkeValidImp (cliqueColorImp n k) := cliqueColorImp_kripke_valid n k hk
  obtain ⟨π, hlines⟩ := hpoly (cliqueColorImp n k) hval
  have hlb := ipcFrege_emptyCtx_exponential_lower_bound ht (Nat.le_refl n) π
  have hnk : n + k + 2 ≤ 260 * t ^ 8 := by
    have ht1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht8 : 1 ≤ t ^ 8 := Nat.one_le_pow 8 t (by omega)
    dsimp only [n, k]
    omega
  have hpow_d : (cliqueColorImp n k).size ^ d ≤ (30 * (260 ^ 4)) ^ d * t ^ (32 * d) := by
    have h0 := cliqueColorImp_size_le n k
    have hpow4 : (n + k + 2) ^ 4 ≤ (260 * t ^ 8) ^ 4 := Nat.pow_le_pow_left hnk 4
    have hmul : (260 * t ^ 8) ^ 4 = 260 ^ 4 * t ^ 32 := by ring
    have hsz : (cliqueColorImp n k).size ≤ 30 * (260 ^ 4) * t ^ 32 := by
      calc (cliqueColorImp n k).size ≤ 30 * (n + k + 2) ^ 4 := h0
        _ ≤ 30 * (260 * t ^ 8) ^ 4 := Nat.mul_le_mul_left 30 hpow4
        _ = 30 * (260 ^ 4) * t ^ 32 := by rw [hmul]; ring
    calc (cliqueColorImp n k).size ^ d
        ≤ (30 * (260 ^ 4) * t ^ 32) ^ d := Nat.pow_le_pow_left hsz d
      _ = (30 * (260 ^ 4)) ^ d * t ^ (32 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hnn_bd : n * n = 65536 * t ^ 16 := by dsimp only [n]; ring
  let Mexp := max (32 * d) 16
  have ht32d : t ^ (32 * d) ≤ t ^ Mexp := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have ht16 : t ^ 16 ≤ t ^ Mexp := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1M : 1 ≤ t ^ Mexp := Nat.one_le_pow _ _ (by omega)
  have hbase_le : 11 * π.lines + 11 * (n * n) + 9 ≤
      (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) * t ^ Mexp := by
    have hp1 : 11 * π.lines ≤ 11 * C * (30 * (260 ^ 4)) ^ d * t ^ Mexp := by
      calc 11 * π.lines ≤ 11 * (C * (cliqueColorImp n k).size ^ d) := Nat.mul_le_mul_left 11 hlines
        _ ≤ 11 * (C * ((30 * (260 ^ 4)) ^ d * t ^ (32 * d))) :=
            Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left C hpow_d)
        _ ≤ 11 * C * (30 * (260 ^ 4)) ^ d * t ^ Mexp := by
            calc 11 * (C * ((30 * (260 ^ 4)) ^ d * t ^ (32 * d)))
                ≤ 11 * (C * ((30 * (260 ^ 4)) ^ d * t ^ Mexp)) :=
                  Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ ht32d))
              _ = 11 * C * (30 * (260 ^ 4)) ^ d * t ^ Mexp := by ring
    calc 11 * π.lines + 11 * (n * n) + 9
        ≤ 11 * C * (30 * (260 ^ 4)) ^ d * t ^ Mexp + 11 * (65536 * t ^ Mexp) + 9 * t ^ Mexp := by
          rw [hnn_bd]
          have h11nn : 11 * (65536 * t ^ 16) ≤ 11 * (65536 * t ^ Mexp) :=
            Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left 65536 ht16)
          omega
      _ = (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) * t ^ Mexp := by ring
  have hcube : 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4 ≤ A * t ^ E := by
    have hp3 := Nat.pow_le_pow_left hbase_le 3
    have hmul3 : ((11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) * t ^ Mexp) ^ 3 =
        (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [E, Mexp]; rw [Nat.mul_comm _ 3]
    have h1E : 1 ≤ t ^ E := Nat.one_le_pow _ _ (by omega)
    have h4le : 4 ≤ 4 * t ^ E :=
      calc 4 = 4 * 1 := rfl
        _ ≤ 4 * t ^ E := Nat.mul_le_mul_left 4 h1E
    calc 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4
        ≤ 4 * ((11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E) + 4 := by
          rw [← hmul3]; gcongr
      _ ≤ 4 * (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E + 4 * t ^ E := by
          calc 4 * ((11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E) + 4
              = 4 * (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E + 4 := by ring
            _ ≤ 4 * (11 * C * (30 * (260 ^ 4)) ^ d + 11 * 65536 + 9) ^ 3 * t ^ E + 4 * t ^ E :=
                Nat.add_le_add_left h4le _
      _ = A * t ^ E := by dsimp only [A]; ring
  omega

/-- **Unconditional Refutation of Polynomial-Line `IPC-EF` Claims:**
there do NOT exist constants `C d : Nat` such that every intuitionistically valid `ImpForm`
admits an `IPCEF [] φ.toIPCForm` derivation of line count at most `C * φ.size ^ d`. -/
theorem no_polysize_ipcEF_line_proofs_for_ipcImp_tautologies :
    ¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCEF [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d := by
  rintro ⟨C, d, hpoly⟩
  apply no_polysize_ipcFrege_proofs_for_ipcImp_tautologies
  refine ⟨5 * C, d, fun φ hval => ?_⟩
  obtain ⟨π, hlines⟩ := hpoly φ hval
  refine ⟨ipcEF_to_ipcFrege π, Nat.le_trans (ipcEF_to_ipcFrege_lines_le π) ?_⟩
  calc 5 * π.lines ≤ 5 * (C * φ.size ^ d) := Nat.mul_le_mul_left 5 hlines
    _ = (5 * C) * φ.size ^ d := by ring

/-- **Strict `p`-Domination Hierarchy (`IPC_→ ≤_p IPC-Frege ⊊_p Classical-Frege`):**
1. `IPC_→ ≤_p IPC-Frege` (`ipcImpFrege_to_ipcFrege`, preserving line count).
2. `IPC-Frege ≤_p Classical-Frege` (`ipcFrege_to_classicalFrege`, preserving lines and symbol size).
3. `Classical-Frege` proves every `cliqueColorImp n k` (`1 ≤ k`) in polynomial size
   (`≤ 2^260 * (n + k + 2)^80`), whereas neither `NM_→`, `IPC_→`, `IPC-Frege`, nor `IPC-EF` (lines)
   admits polynomial-size proofs across intuitionistically valid `ImpForm` tautologies. -/
theorem ipcFrege_strictly_p_dominated_by_classicalFrege :
    (∀ {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal),
      ∃ π' : IPCFrege (Γ.map ImpForm.toIPCForm) goal.toIPCForm, π'.lines = π.lines) ∧
    (∀ {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal),
      ∃ π' : ClassicalFrege Γ goal, π'.lines = π.lines ∧ π'.symbolSize = π.symbolSize) ∧
    (∃ C D : Nat, ∀ n k : Nat, 1 ≤ k →
      ∃ π : ClassicalFrege [] (cliqueColorImp n k).toIPCForm,
        π.lines ≤ C * (n + k + 2) ^ D ∧ π.symbolSize ≤ C * (n + k + 2) ^ D) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCImpFrege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCFrege [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ImpForm, kripkeValidImp φ →
      ∃ π : IPCEF [] φ.toIPCForm, π.lines ≤ C * φ.size ^ d) :=
  ⟨fun π => ⟨ipcImpFrege_to_ipcFrege π, ipcImpFrege_to_ipcFrege_lines π⟩,
   fun π => ⟨ipcFrege_to_classicalFrege π, ipcFrege_to_classicalFrege_lines π,
     ipcFrege_to_classicalFrege_symbolSize π⟩,
   ⟨2 ^ 260, 80, fun n k hk => cliqueColorImp_classicalFrege_poly_proof n k hk⟩,
   no_polysize_ipcImpFrege_proofs_for_ipcImp_tautologies,
   no_polysize_ipcFrege_proofs_for_ipcImp_tautologies,
   no_polysize_ipcEF_line_proofs_for_ipcImp_tautologies⟩

/-- **Excluded-Middle Exponential Speedup Atlas (`Φ_{n, k}`):**
unified quantitative witness contrasting `Classical-Frege` polynomial proofs (`2^260 * (n + k + 2)^80`)
against unconditional `2^{n^{Ω(1)}}` lower bounds on `NM_→`, `NM_→*`, `IPC_→`, `IPC-Frege`, and
`IPC-EF` for `cliqueColorImp n (t^2 + 1)`. -/
theorem excluded_middle_exponential_speedup_atlas :
    (∀ {Γ : List IPCForm} {goal : IPCForm}, ClassicalFrege Γ goal → ∀ (ρ : Nat → Bool),
      (∀ α ∈ Γ, α.eval ρ = true) → goal.eval ρ = true) ∧
    (∀ n k : Nat, 1 ≤ k → kripkeValidImp (cliqueColorImp n k) ∧
      (cliqueColorImp n k).size ≤ 30 * (n + k + 2) ^ 4) ∧
    (∀ n k : Nat, 1 ≤ k →
      ∃ π : ClassicalFrege [] (cliqueColorImp n k).toIPCForm,
        π.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 ∧
        π.symbolSize ≤ 2 ^ 260 * (n + k + 2) ^ 80) ∧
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
        2 ^ t ≤ 4 * (55 * π.lines + 11 * (n * n) + 9) ^ 3 + 4)) :=
  ⟨fun π ρ hΓ => classicalFrege_sound π ρ hΓ,
   fun n k hk => ⟨cliqueColorImp_kripke_valid n k hk, cliqueColorImp_size_le n k⟩,
   cliqueColorImp_classicalFrege_poly_proof,
   fun ht hn =>
     ⟨nmImp_exponential_line_lower_bound ht hn,
      nmImpTree_exponential_lower_bound ht hn,
      ipcImpFrege_exponential_lower_bound ht hn,
      ipcFrege_emptyCtx_exponential_lower_bound ht hn,
      ipcEF_emptyCtx_exponential_lower_bound ht hn⟩⟩

end PNP.IntuitionisticFrege
