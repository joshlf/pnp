/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tiu06DeepInferenceNecessityTheorem

/-!
# Tiu (2006) Need for Deep Inference — Public Atlas and Witnesses

This atlas exposes the full formalization of Alwen Tiu's deep-inference necessity theorem
(`LMCS` 2006, §4 / §7: System `BV` cannot be captured by any bounded-depth shallow calculus of
structures) with zero Mathlib imports and zero `Classical.choice`:

1. **Structures, Relation Webs, and `MLL` Bridge (`Tiu06BVStructuresAndWebsCore`)**:
   deep syntax `RawTree`/`BVCtx`/`BVEquiv`, unit-free normal trees `NNFTree`, `relRaw`, canonical
   trees `CanonBV` and web injectivity (`CanonBV.bvEquiv_of_sameRelRaw`), dual-pair erasure, and
   soundness/embedding from multiplicative linear logic (`mllDerivToBV`, `bvProvable_ks_eval`).
2. **Forbidden 4-Atom Configurations and Rigidity (`Tiu06ForbiddenFourAndRigidityCore`)**:
   `lemma_7_3_no_forbidden4`, shallow rule schemes (`ShallowSystem`, `ShallowSystem.EquivToBV`),
   canonical depth preservation (`lemma_6_6_shallow_preserves`), and `S₀` web rigidity
   (`lemma_7_8_web_rigidity`, `lemma_7_8_shallow`).
3. **Witness Family `Sₙ` and Main Impossibility (`Tiu06DeepInferenceNecessityTheorem`)**:
   explicit derivations `bvDeriv_alpha0`/`bvDeriv_alpha`/`bvProvable_S_struct`, copar-context
   exclusion (`lemma_7_6_no_copar_ctx`), depth-`2n` lower bound (`lemma_7_7_alpha0_depth`),
   inductive web preservation (`lemma_7_9_preserve_step`, `lemma_7_10_preserve_alpha`), and the
   headline impossibility theorem `tiu06_no_shallow_system_equiv_bv` (`Theorem 7.11`).
4. **Finite `decide`-Checked Witnesses**: concrete checks on `S_struct 0`, `S_struct 1`, the three
   forbidden 4-atom patterns (`witness_f1`, `witness_f2`, `witness_f3`), and `MLL` compilation.
-/

namespace PNP.Tiu06

open PNP.DeepInference

/-! ## Section 1: Flagship Theorems and `KSForm` / `MLL` Bridge -/

/-- Relation-web isomorphism theorem (`Theorem 5.4`): two distinct-atom `BV` structures with the
same leaf set and pairwise structural relations are `BVEquiv`. -/
theorem atlas_web_injectivity {R S : BVStruct}
    (hndR : NNFTree.NoDupRaw BVAtom.dual R) (hndS : NNFTree.NoDupRaw BVAtom.dual S)
    (hSame : SameLeaves BVAtom.dual R S)
    (hRel : ∀ x y, NNFTree.relRaw BVAtom.dual R x y = NNFTree.relRaw BVAtom.dual S x y) :
    BVEquiv R S :=
  CanonBV.bvEquiv_of_sameRelRaw BVAtom.dual_dual hndR hndS hSame hRel

/-- Any multiplicative linear logic (`CoSMLL`) derivation from `.tt` into `φ` compiles cleanly
into a `BVProvable` proof of `ksToBV φ`. -/
theorem atlas_mll_to_bv {frag : CoSFrag} {φ : KSForm}
    (d : CoSDeriv frag .tt φ) (hM : CoSMLL d) :
    BVProvable (ksToBV φ) :=
  ⟨mllDerivToBV d hM⟩

/-- Classical Boolean soundness of `BV` provability via `optToKS`. -/
theorem atlas_bv_ks_sound {S : BVStruct} (h : BVProvable S) (α : Nat → Bool) :
    (optToKS (NNFTree.ofRaw BVAtom.dual S)).eval α = true :=
  bvProvable_ks_eval h α

/-- Every `BV`-provable distinct-atom structure places every present dual pair in `.par`
(`DualPar`). -/
theorem atlas_bv_dualPar {S : BVStruct} (h : BVProvable S) (hnd : NNFTree.NoDupRaw BVAtom.dual S) :
    DualPar S :=
  bvProvable_dualPar h hnd

/-- Every `BV`-provable distinct-atom structure avoids all three forbidden 4-atom configurations
`Forbidden4_1`, `Forbidden4_2`, and `Forbidden4_3` (`Lemma 7.3`). -/
theorem atlas_no_forbidden4 {S : BVStruct} (h : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) (a b : BVAtom) : ¬ HasForbidden4 S a b :=
  lemma_7_3_no_forbidden4 h hnd a b

/-- Shallow rule preservation (`Lemma 6.6`): any substructure at canonical context depth strictly
above `ρ.depth` preserves all internal structural relations across an instance of `ρ`. -/
theorem atlas_shallow_depth_preservation (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hnd : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    (ctx : NNFCtx BVAtom) (p : NNFTree BVAtom)
    (hDepth : ρ.depth < ctx.depth)
    (hEq : BVEquiv (ctx.toRaw.fill p.toRaw) (instScheme σ ρ.concl)) :
    ∀ x y, x ∈ p.leaves → y ∈ p.leaves →
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y :=
  lemma_6_6_shallow_preserves ρ σ hnd ctx p hDepth hEq

/-- Six-atom web rigidity for `S₀` (`Lemma 7.8`): a `BV`-provable shallow premise matching the
anchor edges `a ↓ b` and `b̄ ↓ c̄` preserves all structural relations of the 6 atoms. -/
theorem atlas_s0_web_rigidity (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hProv : BVProvable (instScheme σ ρ.prem))
    (hndT : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    {a b c : BVAtom} (hS0 : S0Config (instScheme σ ρ.concl) a b c)
    (habP : NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) a b = some .par)
    (hbdcdP : NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) b.dual c.dual = some .par) :
    S0Config (instScheme σ ρ.prem) a b c :=
  lemma_7_8_shallow ρ σ hProv hndT hS0 habP hbdcdP

/-- Witness family properties (`Lemmas 7.2, 7.5–7.6`): every `S_struct n` is `BVProvable`,
distinct-atom (`NoDupRaw`), and admits no non-unit `ctx.fill [R, R̄]` decomposition. -/
theorem atlas_bv_witness_family (n : Nat) :
    BVProvable (S_struct n) ∧
    NNFTree.NoDupRaw BVAtom.dual (S_struct n) ∧
    ∀ (ctx : BVCtx) (R : BVStruct), NNFTree.ofRaw BVAtom.dual R ≠ none →
      ¬ BVEquiv (ctx.fill (.mkPar R (.neg R))) (S_struct n) :=
  ⟨bvProvable_S_struct n, noDupRaw_S_struct n, fun ctx R hRne hEq =>
    lemma_7_6_no_copar_ctx n ctx R hRne hEq⟩

/-- **Theorem 7.11 (`Tiu06` p. 22):** No shallow system of bounded depth can prove the same
ground `BV` structures as System `BV`. -/
theorem atlas_tiu06_deep_inference_necessity : ¬ ∃ S : ShallowSystem, S.EquivToBV :=
  tiu06_no_shallow_system_equiv_bv

/-- Unified master atlas theorem bundling `M1–M3` results into a single specification:
(1) `MLL` compilation into `BVProvable`, (2) `BV` Boolean soundness and forbidden-4 exclusion,
(3) `S_struct n` provability, distinct-atom invariant, and `copar`-context exclusion, and
(4) impossibility of any `BV`-equivalent bounded-depth shallow system. -/
theorem tiu06_atlas_master :
    (∀ {frag : CoSFrag} {φ : KSForm} (d : CoSDeriv frag .tt φ), CoSMLL d → BVProvable (ksToBV φ)) ∧
    (∀ {S : BVStruct}, BVProvable S → NNFTree.NoDupRaw BVAtom.dual S →
      (∀ α, (optToKS (NNFTree.ofRaw BVAtom.dual S)).eval α = true) ∧
      (∀ a b, ¬ HasForbidden4 S a b)) ∧
    (∀ n : Nat, BVProvable (S_struct n) ∧ NNFTree.NoDupRaw BVAtom.dual (S_struct n) ∧
      ∀ (ctx : BVCtx) (R : BVStruct), NNFTree.ofRaw BVAtom.dual R ≠ none →
        ¬ BVEquiv (ctx.fill (.mkPar R (.neg R))) (S_struct n)) ∧
    (¬ ∃ S : ShallowSystem, S.EquivToBV) :=
  ⟨fun d hM => ⟨mllDerivToBV d hM⟩,
   fun hProv hnd => ⟨fun α => bvProvable_ks_eval hProv α, fun a b => lemma_7_3_no_forbidden4 hProv hnd a b⟩,
   fun n => atlas_bv_witness_family n,
   tiu06_no_shallow_system_equiv_bv⟩

/-! ## Section 2: `decide`-Checked Concrete Witnesses -/

/-- Concrete path-encoding values and pairwise disjointness across paths and atom roles. -/
theorem witness_encodePath_distinct :
    encodePath [] = 1 ∧ encodePath [false] = 2 ∧ encodePath [true] = 3 ∧
    encodePath [false, true] = 6 ∧
    (aAtom []).id ≠ (bAtom []).id ∧ (bAtom []).id ≠ (cAtom []).id ∧
    (aAtom []).id ≠ (aAtom [false]).id ∧ (cAtom [false]).id ≠ (aAtom [true]).id := by
  decide

/-- Concrete `decide`-verified leaf distinctness, leaf counts, and depth check on `S_struct 0`,
`S_struct 1`, and a depth-2 `α₀` surrounding context. -/
theorem witness_S0_concrete_checks :
    (alphaNNF 0 [] none none).leaves.Nodup ∧
    (alphaNNF 0 [] none none).leaves.length = 6 ∧
    (alphaNNF 1 [] none none).leaves.length = 18 ∧
    (NNFCtx.connL .par (.connL .seq .hole (.leaf (cAtom []))) (.leaf (aAtom []).dual)).depth = 2 := by
  decide

/-- `S_struct 0` is both `BVProvable` and strictly non-equivalent to `.unit`. -/
theorem witness_S0_provable_and_nonunit :
    BVProvable (S_struct 0) ∧ ¬ BVEquiv .unit (S_struct 0) := by
  refine ⟨bvProvable_S_struct 0, fun hU => ?_⟩
  have hPos : 1 ≤ NNFTree.rawCount BVAtom.dual (aAtom []) (S_struct 0) := by decide
  rw [← NNFTree.rawCount_equiv BVAtom.dual_dual hU (aAtom [])] at hPos
  exact absurd hPos (by decide)

/-- First minimal forbidden 4-atom configuration `[(a, b̄), (ā, b)]`. -/
def witness_f1 : BVStruct :=
  .mkPar (.mkCopar (.leaf (.pos 0)) (.leaf (.neg 1))) (.mkCopar (.leaf (.neg 0)) (.leaf (.pos 1)))

/-- Second minimal forbidden 4-atom configuration `[⟨a; b̄⟩, (ā, b)]`. -/
def witness_f2 : BVStruct :=
  .mkPar (.mkSeq (.leaf (.pos 0)) (.leaf (.neg 1))) (.mkCopar (.leaf (.neg 0)) (.leaf (.pos 1)))

/-- Third minimal forbidden 4-atom configuration `[⟨a; b̄⟩, ⟨b; ā⟩]`. -/
def witness_f3 : BVStruct :=
  .mkPar (.mkSeq (.leaf (.pos 0)) (.leaf (.neg 1))) (.mkSeq (.leaf (.pos 1)) (.leaf (.neg 0)))

/-- Concrete `decide`-verified proof that `witness_f1` is not `BVProvable`. -/
theorem witness_f1_not_bvProvable : ¬ BVProvable witness_f1 := by
  intro hProv
  have hnd : NNFTree.NoDupRaw BVAtom.dual witness_f1 := by
    dsimp only [NNFTree.NoDupRaw, witness_f1, NNFTree.ofRaw, NNFTree.normOfRaw,
      NNFTree.combineOpt, NNFTree.NoDup]
    decide
  have hf : Forbidden4_1 witness_f1 (.pos 0) (.pos 1) := by
    dsimp only [Forbidden4_1]; repeat' constructor <;> decide
  exact lemma_7_3_no_forbidden4 hProv hnd (.pos 0) (.pos 1) (.inl hf)

/-- Concrete `decide`-verified proof that `witness_f2` is not `BVProvable`. -/
theorem witness_f2_not_bvProvable : ¬ BVProvable witness_f2 := by
  intro hProv
  have hnd : NNFTree.NoDupRaw BVAtom.dual witness_f2 := by
    dsimp only [NNFTree.NoDupRaw, witness_f2, NNFTree.ofRaw, NNFTree.normOfRaw,
      NNFTree.combineOpt, NNFTree.NoDup]
    decide
  have hf : Forbidden4_2 witness_f2 (.pos 0) (.pos 1) := by
    dsimp only [Forbidden4_2]; repeat' constructor <;> decide
  exact lemma_7_3_no_forbidden4 hProv hnd (.pos 0) (.pos 1) (.inr (.inl hf))

/-- Concrete `decide`-verified proof that `witness_f3` is not `BVProvable`. -/
theorem witness_f3_not_bvProvable : ¬ BVProvable witness_f3 := by
  intro hProv
  have hnd : NNFTree.NoDupRaw BVAtom.dual witness_f3 := by
    dsimp only [NNFTree.NoDupRaw, witness_f3, NNFTree.ofRaw, NNFTree.normOfRaw,
      NNFTree.combineOpt, NNFTree.NoDup]
    decide
  have hf : Forbidden4_3 witness_f3 (.pos 0) (.pos 1) := by
    dsimp only [Forbidden4_3]; repeat' constructor <;> decide
  exact lemma_7_3_no_forbidden4 hProv hnd (.pos 0) (.pos 1) (.inr (.inr hf))

/-- Concrete 1-step `KSProof` of `p₀ ⅋ p̄₀` compiled through `mllDerivToBV` and evaluated. -/
theorem witness_mll_lem_bv :
    BVProvable (ksToBV (.or (.pos 0) (.neg 0))) ∧
    bvEval (fun _ => true) (ksToBV (.or (.pos 0) (.neg 0))) = true ∧
    bvEval (fun _ => false) (ksToBV (.or (.pos 0) (.neg 0))) = true := by
  let d : KSProof (.or (.pos 0) (.neg 0)) :=
    .step .hole (.aiDown 0) rfl rfl rfl (.refl _)
  have hM : CoSMLL d := .step .hole (.aiDown 0) rfl rfl rfl (.refl _) rfl (.refl _)
  refine ⟨⟨mllDerivToBV d hM⟩, by decide, by decide⟩

end PNP.Tiu06
