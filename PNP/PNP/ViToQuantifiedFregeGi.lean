/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantifiedFregeBlockCombinators

/-!
# Arbitrary-Level Cook–Nguyen / Krajíček–Pudlák Propositional Translation (`V^i → G_i`)

This module mechanizes the arbitrary-level propositional proof translation from the two-sorted
second-order bounded arithmetic hierarchy `V^i` (`i : Nat`) and `V = ⋃_i V^i` into Krajíček and
Pudlák's quantified propositional sequent calculi `G_i^*`, `G_i`, and `G` (Krajíček–Pudlák 1990;
Krajíček–Pudlák–Takeuti 1991; Cook–Nguyen 2010, Chapter IX §4):

1. **Two-Sorted `V⁰` and `V⁰_ext` → Quantifier-Free `G_0^*` / `G_0` (`compileV0Proof`,
   `compileV0ExtProof`, `v0_proof_translates_to_poly_g0`):**
   Compiles every `V0Proof` and `V0ExtProof` derivation constructively and without `Classical.choice`
   into an explicit polynomial-size tree-like `GStarProof 0` (and DAG `GDAGProof 0`) derivation.
2. **Arbitrary-Level `V^i → G_i^*` / `G_i` and `V → G` (`compileViProof`,
   `vi_proof_translates_to_poly_gi`, `vFull_translates_to_poly_fullG`):**
   Compiles every `π : ViProof i L Γ Δ` constructively into a polynomial-size `GStarProof r`
   (`max 1 i ≤ r`) and, for `i ≥ 1` on `Σ^B_i ∪ Π^B_i` sequents, into an explicit polynomial-size
   DAG `GDAGProof i` (`G_i`) proof, as well as compiling arbitrary `VFullProof` derivations into
   unbounded `FullGProof` (`G`).
3. **Proof-Complexity Lower-Bound Transfer (`gi_superpoly_lb_implies_vi_unprovable`):**
   Proves that for every `i ≥ 1`, any `Σ^B_i ∪ Π^B_i` (in particular `Σ^B_0` or `Π^B_1`) formula
   whose propositional translations require superpolynomial `G_i` proofs is unprovable in `V^i`.
-/

set_option autoImplicit false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith
open PNP.QuantifiedFregeG hiding updateEnv

/-! ## Section 1: Constructive `V⁰` & `V⁰_ext` → `G_0^*` Compilers -/

private theorem translateS0_eq_qBool_of_isArithAtom (ρ L : Nat → Nat) :
    ∀ (φ : SigmaB0Form), φ.isArithAtom = true →
      translateS0 ρ L φ = qBool (satArithAtom ρ L φ)
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ => rfl
  | .mem _ _, h | .const _, h | .neg _, h | .and _ _, h
  | .or _ _, h | .bAll _ _ _, h | .bEx _ _ _, h => Bool.noConfusion h

private def findFalseArithAtom (ρ L : Nat → Nat) :
    (Γ : List SigmaB0Form) →
      Option { γ : SigmaB0Form // γ ∈ Γ ∧ satArithAtom ρ L γ = false }
  | [] => none
  | γ :: rest =>
      if h : satArithAtom ρ L γ = false then
        some ⟨γ, List.mem_cons_self, h⟩
      else
        match findFalseArithAtom ρ L rest with
        | some ⟨γ', hmem, hf⟩ => some ⟨γ', List.mem_cons_of_mem _ hmem, hf⟩
        | none => none

private theorem all_satArithAtom_of_findFalse_none (ρ L : Nat → Nat) :
    ∀ (Γ : List SigmaB0Form), findFalseArithAtom ρ L Γ = none →
      ∀ γ ∈ Γ, satArithAtom ρ L γ = true
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | γ :: rest, hnone, ψ, hψ => by
      dsimp only [findFalseArithAtom] at hnone
      split_ifs at hnone with hγ
      have hγt : satArithAtom ρ L γ = true := Bool.eq_true_of_not_eq_false hγ
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact hγt
      · rcases hfind : findFalseArithAtom ρ L rest with _ | ⟨γ', hmem, hf⟩
        · exact all_satArithAtom_of_findFalse_none ρ L rest hfind ψ hrest
        · simp [hfind] at hnone

private def findTrueArithAtom (ρ L : Nat → Nat) :
    (Δ : List SigmaB0Form) → (∃ δ ∈ Δ, satArithAtom ρ L δ = true) →
      { δ : SigmaB0Form // δ ∈ Δ ∧ satArithAtom ρ L δ = true }
  | [], hex => False.elim (let ⟨_, hm, _⟩ := hex; List.not_mem_nil hm)
  | δ :: rest, hex =>
      if h : satArithAtom ρ L δ = true then
        ⟨δ, List.mem_cons_self, h⟩
      else
        let ⟨δ', hm, ht⟩ := findTrueArithAtom ρ L rest (by
          obtain ⟨d, hmd, htd⟩ := hex
          rcases List.mem_cons.mp hmd with rfl | hr
          · exact absurd htd h
          · exact ⟨d, hr, htd⟩)
        ⟨δ', List.mem_cons_of_mem _ hm, ht⟩

/-- Choice-free single-leaf `GStarProof 0` derivation of any valid pure-arithmetic atom sequent. -/
def gStarBasicArith {Γ Δ : List SigmaB0Form}
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true)
    (ρ L : Nat → Nat) :
    GStarProof 0 (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L)) :=
  match hfind : findFalseArithAtom ρ L Γ with
  | some ⟨γ, hmem, hf⟩ =>
      have ha : γ.isArithAtom = true := hatoms γ (List.mem_append_left Δ hmem)
      have hbot : translateS0 ρ L γ = .bot := by
        rw [translateS0_eq_qBool_of_isArithAtom ρ L γ ha, hf]; rfl
      .botL (hbot ▸ List.mem_map_of_mem hmem)
  | none =>
      let hall := all_satArithAtom_of_findFalse_none ρ L Γ hfind
      let res := findTrueArithAtom ρ L Δ (hvalid ρ L hall)
      have ha : res.1.isArithAtom = true := hatoms res.1 (List.mem_append_right Γ res.2.1)
      have htop : translateS0 ρ L res.1 = .top := by
        rw [translateS0_eq_qBool_of_isArithAtom ρ L res.1 ha, res.2.2]; rfl
      .topR (htop ▸ List.mem_map_of_mem res.2.1)

/-- `gStarBasicArith` consists of a single leaf node (`gStarSize = seqSize`). -/
theorem gStarBasicArith_size {Γ Δ : List SigmaB0Form}
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true)
    (ρ L : Nat → Nat) :
    gStarSize (gStarBasicArith hatoms hvalid ρ L) =
      seqSize (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L)) := by
  unfold gStarBasicArith
  split <;> rfl

private def gStarS0IffRefl {r : Nat} (A : QForm) :
    GStarProof r [] [.and (.or (.neg A) A) (.or (.neg A) A)] :=
  let hor : GStarProof r [] [.or (.neg A) A] :=
    .orR (.neg A) A (.negR A (.ax A List.mem_cons_self List.mem_cons_self))
  .andR _ _ hor hor

private theorem gStarS0IffRefl_size {r : Nat} (A : QForm) :
    gStarSize (gStarS0IffRefl (r := r) A) ≤ 16 * qSize A + 24 := by
  dsimp only [gStarS0IffRefl, gStarSize, seqSize, qListSize, qSize]
  omega

private def gStarBasicLeIff (t₁ t₂ : NumTerm) (ρ L : Nat → Nat) :
    GStarProof 0 [] [translateS0 ρ L (.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂)))] :=
  let a := t₁.evalLen ρ L
  let b := t₂.evalLen ρ L
  if hlt : a < b then
    have hle : a ≤ b := Nat.le_of_lt hlt
    have heq : translateS0 ρ L (.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))) =
        .and (.or (.neg .top) (.or .top (qBool (decide (a = b)))))
             (.or (.neg (.or .top (qBool (decide (a = b))))) .top) := by
      simp [SigmaB0Form.iff, SigmaB0Form.imp, translateS0, a, b, hlt, hle, qBool]
    let c1 : GStarProof 0 [] [.or (.neg .top) (.or .top (qBool (decide (a = b))))] :=
      .orR (.neg .top) _ (.exchangeR (Δ₁ := []) _ (.neg .top)
        (.orR .top _ (.topR List.mem_cons_self)))
    let c2 : GStarProof 0 [] [.or (.neg (.or .top (qBool (decide (a = b))))) .top] :=
      .orR _ .top (.topR (List.mem_cons_of_mem _ List.mem_cons_self))
    gStarCastR (congrArg (· :: []) heq.symm) (.andR _ _ c1 c2)
  else if he : a = b then
    have heq : translateS0 ρ L (.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))) =
        .and (.or (.neg .top) (.or .bot .top))
             (.or (.neg (.or .bot .top)) .top) := by
      simp [SigmaB0Form.iff, SigmaB0Form.imp, translateS0, a, b, he, qBool]
    let c1 : GStarProof 0 [] [.or (.neg .top) (.or .bot .top)] :=
      .orR (.neg .top) _ (.exchangeR (Δ₁ := []) _ (.neg .top)
        (.orR .bot .top (.topR (List.mem_cons_of_mem _ List.mem_cons_self))))
    let c2 : GStarProof 0 [] [.or (.neg (.or .bot .top)) .top] :=
      .orR _ .top (.topR (List.mem_cons_of_mem _ List.mem_cons_self))
    gStarCastR (congrArg (· :: []) heq.symm) (.andR _ _ c1 c2)
  else
    have hle : ¬ (a ≤ b) := fun h => (Nat.lt_or_eq_of_le h).elim hlt he
    have heq : translateS0 ρ L (.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))) =
        .and (.or (.neg .bot) (.or .bot .bot))
             (.or (.neg (.or .bot .bot)) .bot) := by
      simp [SigmaB0Form.iff, SigmaB0Form.imp, translateS0, a, b, hlt, he, hle, qBool]
    let c1 : GStarProof 0 [] [.or (.neg .bot) (.or .bot .bot)] :=
      .orR (.neg .bot) _ (.negR .bot (.botL List.mem_cons_self))
    let c2 : GStarProof 0 [] [.or (.neg (.or .bot .bot)) .bot] :=
      .orR (.neg (.or .bot .bot)) .bot
        (.negR (.or .bot .bot) (.orL .bot .bot (.botL List.mem_cons_self) (.botL List.mem_cons_self)))
    gStarCastR (congrArg (· :: []) heq.symm) (.andR _ _ c1 c2)

private theorem gStarBasicLeIff_size (t₁ t₂ : NumTerm) (ρ L : Nat → Nat) :
    gStarSize (gStarBasicLeIff t₁ t₂ ρ L) ≤ 150 := by
  dsimp only [gStarBasicLeIff]
  split_ifs
  · rw [gStarSize_castR]
    dsimp only [gStarSize, seqSize, qListSize, qSize, List.nil_append]
    rw [qSize_qBool]; omega
  · rw [gStarSize_castR]
    dsimp only [gStarSize, seqSize, qListSize, qSize, List.nil_append]; omega
  · rw [gStarSize_castR]
    dsimp only [gStarSize, seqSize, qListSize, qSize, List.nil_append]; omega

private def gStarCutTopL {r : Nat} {Γ Δ : List QForm}
    (d : GStarProof r (.top :: Γ) Δ) : GStarProof r Γ Δ :=
  GStarProof.cut .top (by cases r <;> rfl) (.topR List.mem_cons_self) d

private theorem gStarCutTopL_size {r : Nat} {Γ Δ : List QForm}
    (d : GStarProof r (.top :: Γ) Δ) :
    gStarSize (gStarCutTopL d) ≤ gStarSize d + 2 * seqSize Γ Δ + 4 := by
  dsimp only [gStarCutTopL, gStarSize, seqSize, qListSize, qSize]
  omega

private theorem qSize_mem_qListSize : ∀ {f : QForm} {fs : List QForm},
    f ∈ fs → qSize f ≤ qListSize fs
  | _, [], h => False.elim (List.not_mem_nil h)
  | _, a :: rest, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · simp [qListSize]
      · have ih := qSize_mem_qListSize hr
        simp [qListSize]; omega

private theorem map_translateS0_update_fresh {x k : Nat} {ρ L : Nat → Nat} :
    ∀ (Γ : List SigmaB0Form), (∀ γ ∈ Γ, γ.maxVar < x) →
      Γ.map (translateS0 (updateEnv ρ x k) L) = Γ.map (translateS0 ρ L)
  | [], _ => rfl
  | γ :: rest, h => by
      have h1 : translateS0 (updateEnv ρ x k) L γ = translateS0 ρ L γ :=
        translateS0_congr_num γ _ _ L fun u hu => by
          have hux : u ≠ x := Nat.ne_of_lt (Nat.lt_of_le_of_lt hu (h γ List.mem_cons_self))
          simp [updateEnv, hux]
      simp only [List.map_cons, h1,
        map_translateS0_update_fresh rest fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)]

/-- Constructive choice-free compiler from two-sorted `V0Proof` into tree-like `GStarProof 0`. -/
def compileV0Proof {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) (ρ L : Nat → Nat) :
    GStarProof 0 (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L)) :=
  match π with
  | .ax φ => .ax (translateS0 ρ L φ) List.mem_cons_self List.mem_cons_self
  | .weakL φ π₀ => .weakenL (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .weakR φ π₀ => .weakenR (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .contrL φ π₀ => .contractL (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .contrR φ π₀ => .contractR (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ π₀ =>
      have h1 : ((Γ₁ ++ φ :: ψ :: Γ₂).map (translateS0 ρ L)) =
          Γ₁.map (translateS0 ρ L) ++ translateS0 ρ L φ :: translateS0 ρ L ψ ::
            Γ₂.map (translateS0 ρ L) := by simp
      have h2 : (Γ₁.map (translateS0 ρ L) ++ translateS0 ρ L ψ :: translateS0 ρ L φ ::
          Γ₂.map (translateS0 ρ L)) = ((Γ₁ ++ ψ :: φ :: Γ₂).map (translateS0 ρ L)) := by simp
      gStarCastL h2 (.exchangeL _ _ (gStarCastL h1 (compileV0Proof π₀ ρ L)))
  | .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) φ ψ π₀ =>
      have h1 : ((Δ₁ ++ φ :: ψ :: Δ₂).map (translateS0 ρ L)) =
          Δ₁.map (translateS0 ρ L) ++ translateS0 ρ L φ :: translateS0 ρ L ψ ::
            Δ₂.map (translateS0 ρ L) := by simp
      have h2 : (Δ₁.map (translateS0 ρ L) ++ translateS0 ρ L ψ :: translateS0 ρ L φ ::
          Δ₂.map (translateS0 ρ L)) = ((Δ₁ ++ ψ :: φ :: Δ₂).map (translateS0 ρ L)) := by simp
      gStarCastR h2 (.exchangeR _ _ (gStarCastR h1 (compileV0Proof π₀ ρ L)))
  | V0Proof.cut φ p1 p2 =>
      GStarProof.cut (translateS0 ρ L φ) (by simp [isQFree_translateS0])
        (compileV0Proof p1 ρ L) (compileV0Proof p2 ρ L)
  | .constFalseL => .botL List.mem_cons_self
  | .constTrueR => .topR List.mem_cons_self
  | .negL φ π₀ => .negL (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .negR φ π₀ => .negR (translateS0 ρ L φ) (compileV0Proof π₀ ρ L)
  | .andL₁ φ ψ π₀ =>
      .andL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.exchangeL (Γ₁ := []) (translateS0 ρ L ψ) (translateS0 ρ L φ)
          (.weakenL (translateS0 ρ L ψ) (compileV0Proof π₀ ρ L)))
  | .andL₂ φ ψ π₀ =>
      .andL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.weakenL (translateS0 ρ L φ) (compileV0Proof π₀ ρ L))
  | .andR φ ψ p1 p2 =>
      .andR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (compileV0Proof p1 ρ L) (compileV0Proof p2 ρ L)
  | .orL φ ψ p1 p2 =>
      .orL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (compileV0Proof p1 ρ L) (compileV0Proof p2 ρ L)
  | .orR₁ φ ψ π₀ =>
      .orR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.exchangeR (Δ₁ := []) (translateS0 ρ L ψ) (translateS0 ρ L φ)
          (.weakenR (translateS0 ρ L ψ) (compileV0Proof π₀ ρ L)))
  | .orR₂ φ ψ π₀ =>
      .orR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.weakenR (translateS0 ρ L φ) (compileV0Proof π₀ ρ L))
  | .bAllL (Γ := Γ₀) x b s φ π₀ =>
      if hlt : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ
        have hidx : s.evalLen ρ L < fs.length := by simp [fs, hlt]
        have hget : translateS0 ρ L (φ.substNum x s) = fs[s.evalLen ρ L] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateS0_substNum x s φ ρ L
        have hlt_top : translateS0 ρ L (.lt s b) = .top := by simp [translateS0, qBool, hlt]
        let d_proj := gStarQConjProj fs (s.evalLen ρ L) hidx
          (gStarCastL (congrArg (· :: Γ₀.map (translateS0 ρ L)) hget) (compileV0Proof π₀ ρ L))
        gStarCastL (by simp [List.map_cons, hlt_top]; rfl) (.weakenL .top d_proj)
      else
        have hlt_bot : translateS0 ρ L (.lt s b) = .bot := by simp [translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | .bAllR (Γ := Γ₀) (Δ := Δ₀) x b φ hfresh π₀ =>
      gStarConjRMap (List.range (b.evalLen ρ L))
        (fun k => translateS0 (updateEnv ρ x k) L φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
          have hb_eq : b.evalLen (updateEnv ρ x k) L = b.evalLen ρ L :=
            evalLen_update_above b ρ L x k hfresh.1
          have htop : translateS0 (updateEnv ρ x k) L (.lt (.var x) b) = .top := by
            simp [translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.2.1 (k := k) (ρ := ρ) (L := L)
          have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2.2 (k := k) (ρ := ρ) (L := L)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hΓ_eq])
            (gStarCastR (by simp [List.map_cons, hΔ_eq]) (compileV0Proof π₀ (updateEnv ρ x k) L)))
  | .bExL (Γ := Γ₀) (Δ := Δ₀) x b φ hfresh π₀ =>
      gStarDisjLMap (List.range (b.evalLen ρ L))
        (fun k => translateS0 (updateEnv ρ x k) L φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
          have hb_eq : b.evalLen (updateEnv ρ x k) L = b.evalLen ρ L :=
            evalLen_update_above b ρ L x k hfresh.1
          have htop : translateS0 (updateEnv ρ x k) L (.lt (.var x) b) = .top := by
            simp [translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.2.1 (k := k) (ρ := ρ) (L := L)
          have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2.2 (k := k) (ρ := ρ) (L := L)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hΓ_eq])
            (gStarCastR hΔ_eq (compileV0Proof π₀ (updateEnv ρ x k) L)))
  | .bExR (Δ := Δ₀) x b s φ π₀ =>
      if hlt : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ
        have hidx : s.evalLen ρ L < fs.length := by simp [fs, hlt]
        have hget : translateS0 ρ L (φ.substNum x s) = fs[s.evalLen ρ L] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateS0_substNum x s φ ρ L
        have hlt_top : translateS0 ρ L (.lt s b) = .top := by simp [translateS0, qBool, hlt]
        let d_inj := gStarQDisjInj fs (s.evalLen ρ L) hidx
          (gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) hget) (compileV0Proof π₀ ρ L))
        gStarCastL (by simp [List.map_cons, hlt_top]) (.weakenL .top d_inj)
      else
        have hlt_bot : translateS0 ρ L (.lt s b) = .bot := by simp [translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | .basicAddZero _ => .topR (by simp [translateS0, NumTerm.evalLen, qBool])
  | .basicAddSucc _ _ => .topR (by simp [translateS0, NumTerm.evalLen, Nat.add_assoc, qBool])
  | .basicMulZero _ => .topR (by simp [translateS0, NumTerm.evalLen, qBool])
  | .basicMulSucc _ _ => .topR (by simp [translateS0, NumTerm.evalLen, Nat.mul_add, qBool])
  | .basicLtZero _ => .botL (by simp [translateS0, NumTerm.evalLen, qBool])
  | .basicLtSucc t₁ t₂ =>
      gStarCastR (by
        simp only [List.map, SigmaB0Form.iff, SigmaB0Form.imp, translateS0,
          NumTerm.evalLen, Nat.lt_add_one_iff])
        (gStarS0IffRefl (qBool (decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L))))
  | .basicLeIff t₁ t₂ => gStarBasicLeIff t₁ t₂ ρ L
  | .basicEqRefl _ => .topR (by simp [translateS0, qBool])
  | .basicEqSymm t₁ t₂ =>
      if h : t₁.evalLen ρ L = t₂.evalLen ρ L then
        .topR (by simp [translateS0, h.symm, qBool])
      else
        .botL (by simp [translateS0, h, qBool])
  | .basicEqTrans t₁ t₂ t₃ =>
      if h1 : t₁.evalLen ρ L = t₂.evalLen ρ L then
        if h2 : t₂.evalLen ρ L = t₃.evalLen ρ L then
          .topR (by simp [translateS0, h1.trans h2, qBool])
        else
          .botL (by simp [translateS0, h2, qBool])
      else
        .botL (by simp [translateS0, h1, qBool])
  | .basicMemLtLen t X =>
      if h : t.evalLen ρ L < L X then
        .topR (by simp [translateS0, NumTerm.evalLen, h, qBool])
      else
        .botL (by simp [translateS0, h])
  | .basicMemCong t₁ t₂ X =>
      if h : t₁.evalLen ρ L = t₂.evalLen ρ L then
        have hm : translateS0 ρ L (.mem t₁ X) = translateS0 ρ L (.mem t₂ X) := by
          dsimp only [translateS0]; rw [h]
        .ax (translateS0 ρ L (.mem t₂ X)) (by simp [hm]) List.mem_cons_self
      else
        .botL (by simp [translateS0, h, qBool])
  | .basicArith hatoms hvalid => gStarBasicArith hatoms hvalid ρ L
  | .ind (Γ := Γ₀) (Δ := Δ₀) x t φ hfresh πBase πStep =>
      let m := t.evalLen ρ L
      let Φ : Nat → QForm := fun k => translateS0 (updateEnv ρ x k) L φ
      have hSig : ∀ k ≤ m, IsSigmaQ 0 (Φ k) = true := fun k _ => by
        simp [Φ, isQFree_translateS0]
      have h0 : translateS0 ρ L (φ.substNum x .zero) = Φ 0 :=
        translateS0_substNum x .zero φ ρ L
      have hm : Φ m = translateS0 ρ L (φ.substNum x t) :=
        (translateS0_substNum x t φ ρ L).symm
      let dBase := gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) h0)
        (compileV0Proof πBase ρ L)
      let dStep : ∀ k < m, GStarProof 0 (Φ k :: Γ₀.map (translateS0 ρ L))
          (Φ (k + 1) :: Δ₀.map (translateS0 ρ L)) := fun k _ =>
        have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.1 (k := k) (ρ := ρ) (L := L)
        have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2 (k := k) (ρ := ρ) (L := L)
        have hsucc : translateS0 (updateEnv ρ x k) L (φ.substNum x (.add (.var x) .one)) =
            Φ (k + 1) := by
          rw [translateS0_substNum]
          simp [NumTerm.evalLen, updateEnv, SecondOrderPSpaceExpArith.updateEnv_idem, Φ]
        gStarCastL (congrArg (Φ k :: ·) hΓ_eq)
          (gStarCastR (by simp only [List.map_cons, hsucc, hΔ_eq])
            (compileV0Proof πStep (updateEnv ρ x k) L))
      gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) hm)
        (gStarCutChain Φ m hSig dBase dStep)

private theorem polyDom_rangeMap_aux (x : Nat) (b : NumTerm)
    {stepSz listSz seqSz outSz : (Nat → Nat) → (Nat → Nat) → Nat}
    (hpStep : PolyDom stepSz) (hpList : PolyDom listSz) (hpSeq : PolyDom seqSz)
    (hBound : ∀ (ρ L : Nat → Nat) (M : Nat),
      (∀ k < b.evalLen ρ L, stepSz (updateEnv ρ x k) L ≤ M) →
      outSz ρ L ≤ (b.evalLen ρ L + 1) * (M + 4 * listSz ρ L + 4 * seqSz ρ L + 16)) :
    PolyDom outSz := by
  obtain ⟨CS, ES, _, hbS⟩ := polyDom_updateNum_bound x b hpStep
  obtain ⟨CL, EL, _, hCL⟩ := hpList
  obtain ⟨CQ, EQ, _, hCQ⟩ := hpSeq
  obtain ⟨Cm, Em, _, hCm⟩ := polyDom_add (polyDom_evalLen b) (polyDom_const 1)
  let E := max ES (max EL EQ)
  refine ⟨Cm * (CS + 4 * CL + 4 * CQ + 16), Em + E, by nlinarith, fun ρ L B hB hρ hL => ?_⟩
  have h1 := hBound ρ L (CS * B ^ ES) fun k hk => hbS ρ L B hB hρ hL k (Nat.le_of_lt hk)
  have eS : B ^ ES ≤ B ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eL : B ^ EL ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left EL EQ) (Nat.le_max_right _ _))
  have eQ : B ^ EQ ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right EL EQ) (Nat.le_max_right _ _))
  have hpE : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have sL := Nat.le_trans (hCL ρ L B hB hρ hL) (Nat.mul_le_mul_left CL eL)
  have sQ := Nat.le_trans (hCQ ρ L B hB hρ hL) (Nat.mul_le_mul_left CQ eQ)
  have sS := Nat.mul_le_mul_left CS eS
  have sm := hCm ρ L B hB hρ hL
  dsimp only at sm
  have hinner : CS * B ^ ES + 4 * listSz ρ L + 4 * seqSz ρ L + 16 ≤
      (CS + 4 * CL + 4 * CQ + 16) * B ^ E := by nlinarith
  have hprod := Nat.mul_le_mul sm hinner
  have hpow : (Cm * B ^ Em) * ((CS + 4 * CL + 4 * CQ + 16) * B ^ E) =
      (Cm * (CS + 4 * CL + 4 * CQ + 16)) * B ^ (Em + E) := by rw [Nat.pow_add]; ring
  rw [hpow] at hprod; omega

private theorem polyDom_ind_aux (x z : Nat) (t : NumTerm)
    {baseSz stepSz formSz seqSz outSz : (Nat → Nat) → (Nat → Nat) → Nat}
    (hpBase : PolyDom baseSz) (hpStep : PolyDom stepSz)
    (hpForm : PolyDom formSz) (hpSeq : PolyDom seqSz)
    (hBound : ∀ (ρ L : Nat → Nat) (BS MF : Nat),
      (∀ k < t.evalLen ρ L, stepSz (updateEnv ρ z k) L ≤ BS) →
      (∀ k ≤ t.evalLen ρ L, formSz (updateEnv ρ x k) L ≤ MF) →
      outSz ρ L ≤ baseSz ρ L + t.evalLen ρ L * (BS + 6 * seqSz ρ L + 10 * MF + 10)) :
    PolyDom outSz := by
  obtain ⟨CS, ES, _, hbS⟩ := polyDom_updateNum_bound z t hpStep
  obtain ⟨CF, EF, _, hbF⟩ := polyDom_updateNum_bound x t hpForm
  obtain ⟨CB, EB, _, hCB⟩ := hpBase
  obtain ⟨CQ, EQ, _, hCQ⟩ := hpSeq
  obtain ⟨Ct, Et, _, hCt⟩ := polyDom_evalLen t
  let E := max ES (max EF EQ)
  refine ⟨CB + Ct * (CS + 6 * CQ + 10 * CF + 10), max EB (Et + E), by omega,
    fun ρ L B hB hρ hL => ?_⟩
  have h1 := hBound ρ L (CS * B ^ ES) (CF * B ^ EF)
    (fun k hk => hbS ρ L B hB hρ hL k (Nat.le_of_lt hk))
    (fun k hk => hbF ρ L B hB hρ hL k hk)
  have eS : B ^ ES ≤ B ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eF : B ^ EF ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left EF EQ) (Nat.le_max_right _ _))
  have eQ : B ^ EQ ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right EF EQ) (Nat.le_max_right _ _))
  have hpE : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have sQ := Nat.le_trans (hCQ ρ L B hB hρ hL) (Nat.mul_le_mul_left CQ eQ)
  have sS := Nat.mul_le_mul_left CS eS
  have sF := Nat.mul_le_mul_left CF eF
  have st := hCt ρ L B hB hρ hL
  dsimp only at st
  have sb := Nat.le_trans (hCB ρ L B hB hρ hL)
    (Nat.mul_le_mul_left CB (Nat.pow_le_pow_right (by omega) (Nat.le_max_left EB (Et + E))))
  have hinner : CS * B ^ ES + 6 * seqSz ρ L + 10 * (CF * B ^ EF) + 10 ≤
      (CS + 6 * CQ + 10 * CF + 10) * B ^ E := by nlinarith
  have hprod := Nat.mul_le_mul st hinner
  have hpow : (Ct * B ^ Et) * ((CS + 6 * CQ + 10 * CF + 10) * B ^ E) =
      (Ct * (CS + 6 * CQ + 10 * CF + 10)) * B ^ (Et + E) := by rw [Nat.pow_add]; ring
  rw [hpow] at hprod
  have hprod' := Nat.le_trans hprod (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right EB (Et + E))))
  rw [Nat.add_mul]; omega

/-- Polynomial `gStarSize` bound for `compileV0Proof`. -/
theorem compileV0Proof_poly_size {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    PolyDom (fun ρ L => gStarSize (compileV0Proof π ρ L)) := by
  induction π with
  | ax φ =>
      exact polyDom_mono (polyDom_seqSizeS0 [φ] [φ]) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @weakL Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 (φ :: Γ₀) Δ₀)) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @weakR Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 Γ₀ (φ :: Δ₀))) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @contrL Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 (φ :: Γ₀) Δ₀)) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @contrR Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 Γ₀ (φ :: Δ₀))) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @exchL Γ₁ Γ₂ Δ₀ φ ψ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 (Γ₁ ++ ψ :: φ :: Γ₂) Δ₀))
        fun ρ L => by
          dsimp only [compileV0Proof]
          rw [gStarSize_castL]
          dsimp only [gStarSize]
          rw [gStarSize_castL]
          simp only [seqSize, List.map_append, List.map_cons, qListSize_append, qListSize]
          omega
  | @exchR Γ₀ Δ₁ Δ₂ φ ψ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 Γ₀ (Δ₁ ++ ψ :: φ :: Δ₂)))
        fun ρ L => by
          dsimp only [compileV0Proof]
          rw [gStarSize_castR]
          dsimp only [gStarSize]
          rw [gStarSize_castR]
          simp only [seqSize, List.map_append, List.map_cons, qListSize_append, qListSize]
          omega
  | @cut Γ₀ Δ₀ φ _ _ ih1 ih2 =>
      exact polyDom_mono (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 Γ₀ Δ₀))
        fun ρ L => by dsimp only [compileV0Proof, gStarSize]; omega
  | constFalseL =>
      exact polyDom_mono (polyDom_const 10) fun _ _ => by
        simp only [compileV0Proof, gStarSize, List.map, translateS0, qBool,
          seqSize, qListSize, qSize, ↓reduceIte, Bool.false_eq_true]; omega
  | constTrueR =>
      exact polyDom_mono (polyDom_const 10) fun _ _ => by
        simp only [compileV0Proof, gStarSize, List.map, translateS0, qBool,
          seqSize, qListSize, qSize, ↓reduceIte]; omega
  | @negL Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 (.neg φ :: Γ₀) Δ₀)) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @negR Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 Γ₀ (.neg φ :: Δ₀))) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize]; omega
  | @andL₁ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 4) (polyDom_seqSizeS0 (.and φ ψ :: Γ₀) Δ₀)))
        fun ρ L => by
          dsimp only [compileV0Proof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize, List.nil_append]; omega
  | @andL₂ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.and φ ψ :: Γ₀) Δ₀)))
        fun ρ L => by
          dsimp only [compileV0Proof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize]; omega
  | @andR Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      exact polyDom_mono
        (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 Γ₀ (.and φ ψ :: Δ₀)))
        fun ρ L => by dsimp only [compileV0Proof, gStarSize]; omega
  | @orL Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      exact polyDom_mono
        (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 (.or φ ψ :: Γ₀) Δ₀))
        fun ρ L => by dsimp only [compileV0Proof, gStarSize]; omega
  | @orR₁ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 4) (polyDom_seqSizeS0 Γ₀ (.or φ ψ :: Δ₀))))
        fun ρ L => by
          dsimp only [compileV0Proof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize, List.nil_append]; omega
  | @orR₂ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 Γ₀ (.or φ ψ :: Δ₀))))
        fun ρ L => by
          dsimp only [compileV0Proof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize]; omega
  | @bAllL Γ₀ Δ₀ x b s φ _ ih =>
      have hdom := polyDom_add ih
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.lt s b :: .bAll x b φ :: Γ₀) Δ₀))
            (polyDom_const 8)))
      refine polyDom_mono hdom fun ρ L => ?_
      dsimp only [compileV0Proof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQConjProj_size _ _ _ _) _) ?_
        rw [gStarSize_castL, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]; omega
        simp only [List.map_cons, translateS0, qSize_qBool, seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | @bAllR Γ₀ Δ₀ x b φ hfresh _ ih =>
      refine polyDom_rangeMap_aux x b ih (polyDom_qSizeS0 (.bAll x b φ))
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L M hM => ?_
      dsimp only [compileV0Proof]
      let stepB := M + 2 * qSize (translateS0 ρ L (.bAll x b φ)) +
        2 * seqSize (Γ₀.map (translateS0 ρ L)) (Δ₀.map (translateS0 ρ L)) + 4
      refine Nat.le_trans (gStarConjRMap_size (List.range (b.evalLen ρ L)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateS0 (updateEnv ρ x k) L φ ∈
            (List.range (b.evalLen ρ L)).map (fun j => translateS0 (updateEnv ρ x j) L φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateS0 (updateEnv ρ x k) L φ) ≤
            qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExL Γ₀ Δ₀ x b φ hfresh _ ih =>
      refine polyDom_rangeMap_aux x b ih (polyDom_qSizeS0 (.bEx x b φ))
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L M hM => ?_
      dsimp only [compileV0Proof]
      let stepB := M + 2 * qSize (translateS0 ρ L (.bEx x b φ)) +
        2 * seqSize (Γ₀.map (translateS0 ρ L)) (Δ₀.map (translateS0 ρ L)) + 4
      refine Nat.le_trans (gStarDisjLMap_size (List.range (b.evalLen ρ L)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateS0 (updateEnv ρ x k) L φ ∈
            (List.range (b.evalLen ρ L)).map (fun j => translateS0 (updateEnv ρ x j) L φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateS0 (updateEnv ρ x k) L φ) ≤
            qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExR Γ₀ Δ₀ x b s φ _ ih =>
      have hdom := polyDom_add ih
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)))
            (polyDom_const 8)))
      refine polyDom_mono hdom fun ρ L => ?_
      dsimp only [compileV0Proof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQDisjInj_size _ _ _ _) _) ?_
        rw [gStarSize_castR, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]; omega
        simp only [List.map_cons, translateS0, qSize_qBool, seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | basicAddZero _ | basicAddSucc _ _ | basicMulZero _ | basicMulSucc _ _
  | basicLtZero _ | basicEqRefl _ =>
      exact polyDom_mono (polyDom_const 10) fun ρ L => by
        dsimp only [compileV0Proof, gStarSize, List.map, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; omega
  | basicLtSucc t₁ t₂ =>
      exact polyDom_mono (polyDom_const 50) fun ρ L => by
        dsimp only [compileV0Proof]
        rw [gStarSize_castR]
        have hs := gStarS0IffRefl_size (r := 0) (qBool (decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L)))
        rw [qSize_qBool] at hs; omega
  | basicLeIff t₁ t₂ =>
      exact polyDom_mono (polyDom_const 160) fun ρ L =>
        Nat.le_trans (gStarBasicLeIff_size t₁ t₂ ρ L) (by omega)
  | basicEqSymm _ _ =>
      exact polyDom_mono (polyDom_const 15) fun ρ L => by
        dsimp only [compileV0Proof]
        split_ifs <;>
          (dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
           repeat rw [qSize_qBool]
           omega)
  | basicEqTrans _ _ _ =>
      exact polyDom_mono (polyDom_const 20) fun ρ L => by
        dsimp only [compileV0Proof]
        split_ifs <;>
          (dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
           repeat rw [qSize_qBool]
           omega)
  | basicMemLtLen t X =>
      exact polyDom_mono (polyDom_const 20) fun ρ L => by
        dsimp only [compileV0Proof]
        have hm : qSize (if t.evalLen ρ L < L X then QForm.fvar (strBitVar X (t.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        split_ifs <;>
          simp only [gStarSize, List.map, translateS0, qSize_qBool, seqSize, qListSize, hm] <;>
          omega
  | basicMemCong t₁ t₂ X =>
      exact polyDom_mono (polyDom_const 20) fun ρ L => by
        dsimp only [compileV0Proof]
        have hm1 : qSize (if t₁.evalLen ρ L < L X then QForm.fvar (strBitVar X (t₁.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        have hm2 : qSize (if t₂.evalLen ρ L < L X then QForm.fvar (strBitVar X (t₂.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        split_ifs <;>
          simp only [gStarSize, List.map, translateS0, qSize_qBool, seqSize, qListSize, hm1, hm2] <;>
          omega
  | @basicArith Γ₀ Δ₀ hatoms hvalid =>
      exact polyDom_mono (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L => by
        dsimp only [compileV0Proof]; rw [gStarBasicArith_size]
  | @ind Γ₀ Δ₀ x t φ hfresh _ _ ihBase ihStep =>
      refine polyDom_ind_aux x x t ihBase ihStep (polyDom_qSizeS0 φ)
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L BS MF hBS hMF => ?_
      dsimp only [compileV0Proof]
      rw [gStarSize_castR]
      refine Nat.le_trans (gStarCutChain_size _ (t.evalLen ρ L) BS MF _
        (fun k hk => hMF k hk) _ _ fun k hk => ?_) ?_
      · rw [gStarSize_castL, gStarSize_castR]; exact hBS k hk
      · rw [gStarSize_castR]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- Constructive choice-free compiler from Gentzen `V0ExtProof` into tree-like `GStarProof 0`. -/
def compileV0ExtProof :
    ∀ {Γ Δ : List SigmaB0Form}, V0ExtProof Γ Δ → (ρ L : Nat → Nat) →
      GStarProof 0 (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L))
  | _, _, .ofV0 π₀, ρ, L => compileV0Proof π₀ ρ L
  | _, _, .ax φ, ρ, L => .ax (translateS0 ρ L φ) List.mem_cons_self List.mem_cons_self
  | _, _, .struct hL hR π₀, ρ, L =>
      gStarStruct
        (fun f hf => by
          rcases List.mem_map.mp hf with ⟨γ, hγ, rfl⟩
          exact List.mem_map_of_mem (hL γ hγ))
        (fun g hg => by
          rcases List.mem_map.mp hg with ⟨δ, hδ, rfl⟩
          exact List.mem_map_of_mem (hR δ hδ))
        (compileV0ExtProof π₀ ρ L)
  | _, _, .cut φ p1 p2, ρ, L =>
      GStarProof.cut (translateS0 ρ L φ) (by simp [isQFree_translateS0])
        (compileV0ExtProof p1 ρ L) (compileV0ExtProof p2 ρ L)
  | _, _, .constFalseL, _, _ => .botL List.mem_cons_self
  | _, _, .constTrueR, _, _ => .topR List.mem_cons_self
  | _, _, .negL φ π₀, ρ, L => .negL (translateS0 ρ L φ) (compileV0ExtProof π₀ ρ L)
  | _, _, .negR φ π₀, ρ, L => .negR (translateS0 ρ L φ) (compileV0ExtProof π₀ ρ L)
  | _, _, .andL₁ φ ψ π₀, ρ, L =>
      .andL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.exchangeL (Γ₁ := []) (translateS0 ρ L ψ) (translateS0 ρ L φ)
          (.weakenL (translateS0 ρ L ψ) (compileV0ExtProof π₀ ρ L)))
  | _, _, .andL₂ φ ψ π₀, ρ, L =>
      .andL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.weakenL (translateS0 ρ L φ) (compileV0ExtProof π₀ ρ L))
  | _, _, .andR φ ψ p1 p2, ρ, L =>
      .andR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (compileV0ExtProof p1 ρ L) (compileV0ExtProof p2 ρ L)
  | _, _, .orL φ ψ p1 p2, ρ, L =>
      .orL (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (compileV0ExtProof p1 ρ L) (compileV0ExtProof p2 ρ L)
  | _, _, .orR₁ φ ψ π₀, ρ, L =>
      .orR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.exchangeR (Δ₁ := []) (translateS0 ρ L ψ) (translateS0 ρ L φ)
          (.weakenR (translateS0 ρ L ψ) (compileV0ExtProof π₀ ρ L)))
  | _, _, .orR₂ φ ψ π₀, ρ, L =>
      .orR (translateS0 ρ L φ) (translateS0 ρ L ψ)
        (.weakenR (translateS0 ρ L φ) (compileV0ExtProof π₀ ρ L))
  | _, _, .bAllL (Γ := Γ₀) x b s φ π₀, ρ, L =>
      if hlt : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ
        have hidx : s.evalLen ρ L < fs.length := by simp [fs, hlt]
        have hget : translateS0 ρ L (φ.substNum x s) = fs[s.evalLen ρ L] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateS0_substNum x s φ ρ L
        have hlt_top : translateS0 ρ L (.lt s b) = .top := by simp [translateS0, qBool, hlt]
        let d_proj := gStarQConjProj fs (s.evalLen ρ L) hidx
          (gStarCastL (congrArg (· :: Γ₀.map (translateS0 ρ L)) hget)
            (compileV0ExtProof π₀ ρ L))
        gStarCastL (by simp [List.map_cons, hlt_top]; rfl) (.weakenL .top d_proj)
      else
        have hlt_bot : translateS0 ρ L (.lt s b) = .bot := by simp [translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | _, _, .bAllR (Γ := Γ₀) (Δ := Δ₀) x z b φ hfresh π₀, ρ, L =>
      gStarConjRMap (List.range (b.evalLen ρ L))
        (fun k => translateS0 (updateEnv ρ x k) L φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
          have hb_eq : b.evalLen (updateEnv ρ z k) L = b.evalLen ρ L :=
            evalLen_update_above b ρ L z k hfresh.1
          have htop : translateS0 (updateEnv ρ z k) L (.lt (.var z) b) = .top := by
            simp [translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hφ_eq : translateS0 (updateEnv ρ z k) L (φ.substNum x (.var z)) =
              translateS0 (updateEnv ρ x k) L φ := by
            rw [translateS0_substNum]
            simp only [NumTerm.evalLen, updateEnv_same]
            refine translateS0_congr_num φ _ _ L fun y hy => ?_
            by_cases hyx : y = x
            · subst hyx; simp
            · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.2.1)
              simp [updateEnv, hyx, hyz]
          have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.2.2.1 (k := k) (ρ := ρ) (L := L)
          have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2.2.2 (k := k) (ρ := ρ) (L := L)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hΓ_eq])
            (gStarCastR (by simp [List.map_cons, hφ_eq, hΔ_eq])
              (compileV0ExtProof π₀ (updateEnv ρ z k) L)))
  | _, _, .bExL (Γ := Γ₀) (Δ := Δ₀) x z b φ hfresh π₀, ρ, L =>
      gStarDisjLMap (List.range (b.evalLen ρ L))
        (fun k => translateS0 (updateEnv ρ x k) L φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
          have hb_eq : b.evalLen (updateEnv ρ z k) L = b.evalLen ρ L :=
            evalLen_update_above b ρ L z k hfresh.1
          have htop : translateS0 (updateEnv ρ z k) L (.lt (.var z) b) = .top := by
            simp [translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hφ_eq : translateS0 (updateEnv ρ z k) L (φ.substNum x (.var z)) =
              translateS0 (updateEnv ρ x k) L φ := by
            rw [translateS0_substNum]
            simp only [NumTerm.evalLen, updateEnv_same]
            refine translateS0_congr_num φ _ _ L fun y hy => ?_
            by_cases hyx : y = x
            · subst hyx; simp
            · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.2.1)
              simp [updateEnv, hyx, hyz]
          have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.2.2.1 (k := k) (ρ := ρ) (L := L)
          have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2.2.2 (k := k) (ρ := ρ) (L := L)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hφ_eq, hΓ_eq])
            (gStarCastR hΔ_eq (compileV0ExtProof π₀ (updateEnv ρ z k) L)))
  | _, _, .bExR (Δ := Δ₀) x b s φ π₀, ρ, L =>
      if hlt : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ
        have hidx : s.evalLen ρ L < fs.length := by simp [fs, hlt]
        have hget : translateS0 ρ L (φ.substNum x s) = fs[s.evalLen ρ L] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateS0_substNum x s φ ρ L
        have hlt_top : translateS0 ρ L (.lt s b) = .top := by simp [translateS0, qBool, hlt]
        let d_inj := gStarQDisjInj fs (s.evalLen ρ L) hidx
          (gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) hget) (compileV0ExtProof π₀ ρ L))
        gStarCastL (by simp [List.map_cons, hlt_top]) (.weakenL .top d_inj)
      else
        have hlt_bot : translateS0 ρ L (.lt s b) = .bot := by simp [translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | _, _, .basicMemLtLen t X, ρ, L =>
      if h : t.evalLen ρ L < L X then
        .topR (by simp [translateS0, NumTerm.evalLen, h, qBool])
      else
        .botL (by simp [translateS0, h])
  | _, _, .basicMemCong t₁ t₂ X, ρ, L =>
      if h : t₁.evalLen ρ L = t₂.evalLen ρ L then
        have hm : translateS0 ρ L (.mem t₁ X) = translateS0 ρ L (.mem t₂ X) := by
          dsimp only [translateS0]; rw [h]
        .ax (translateS0 ρ L (.mem t₂ X)) (by simp [hm]) List.mem_cons_self
      else
        .botL (by simp [translateS0, h, qBool])
  | _, _, .basicArith hatoms hvalid, ρ, L => gStarBasicArith hatoms hvalid ρ L
  | _, _, .ind (Γ := Γ₀) (Δ := Δ₀) x z t φ hfresh πBase πStep, ρ, L =>
      let m := t.evalLen ρ L
      let Φ : Nat → QForm := fun k => translateS0 (updateEnv ρ x k) L φ
      have hSig : ∀ k ≤ m, IsSigmaQ 0 (Φ k) = true := fun k _ =>
        isSigmaQ_of_isQFree 0 (isQFree_translateS0 _ _ _)
      have h0 : translateS0 ρ L (φ.substNum x .zero) = Φ 0 :=
        translateS0_substNum x .zero φ ρ L
      have hm : Φ m = translateS0 ρ L (φ.substNum x t) :=
        (translateS0_substNum x t φ ρ L).symm
      gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) hm)
        (gStarCutChain Φ m hSig
          (gStarCastR (congrArg (· :: Δ₀.map (translateS0 ρ L)) h0)
            (compileV0ExtProof πBase ρ L))
          fun k _ =>
            have hΓ_eq := map_translateS0_update_fresh Γ₀ hfresh.2.1 (k := k) (ρ := ρ) (L := L)
            have hΔ_eq := map_translateS0_update_fresh Δ₀ hfresh.2.2 (k := k) (ρ := ρ) (L := L)
            have hk : translateS0 (updateEnv ρ z k) L (φ.substNum x (.var z)) = Φ k := by
              rw [translateS0_substNum]
              simp only [NumTerm.evalLen, updateEnv_same]
              refine translateS0_congr_num φ _ _ L fun y hy => ?_
              by_cases hyx : y = x
              · subst hyx; simp only [updateEnv_same]
              · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.1)
                simp only [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyz]
            have hsucc : translateS0 (updateEnv ρ z k) L (φ.substNum x (.add (.var z) .one)) =
                Φ (k + 1) := by
              rw [translateS0_substNum]
              simp only [NumTerm.evalLen, updateEnv_same]
              refine translateS0_congr_num φ _ _ L fun y hy => ?_
              by_cases hyx : y = x
              · subst hyx; simp only [updateEnv_same]
              · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.1)
                simp only [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyz]
            gStarCastL (by simp only [List.map_cons, hk, hΓ_eq])
              (gStarCastR (by simp only [List.map_cons, hsucc, hΔ_eq])
                (compileV0ExtProof πStep (updateEnv ρ z k) L)))

/-- Polynomial `gStarSize` bound for `compileV0ExtProof`. -/
theorem compileV0ExtProof_poly_size {Γ Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ) :
    PolyDom (fun ρ L => gStarSize (compileV0ExtProof π ρ L)) := by
  induction π with
  | ofV0 π₀ => exact compileV0Proof_poly_size π₀
  | ax φ =>
      exact polyDom_mono (polyDom_seqSizeS0 [φ] [φ]) fun ρ L => by
        dsimp only [compileV0ExtProof, gStarSize]; omega
  | @struct Γ₁ Γ₂ Δ₁ Δ₂ hL hR _ ih =>
      let K := 8 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 2) ^ 2
      have hdom := polyDom_add ih
        (polyDom_mul (polyDom_const K)
          (polyDom_add (polyDom_seqSizeS0 Γ₁ Δ₁)
            (polyDom_add (polyDom_seqSizeS0 Γ₂ Δ₂) (polyDom_const 2))))
      refine polyDom_mono hdom fun ρ L => ?_
      dsimp only [compileV0ExtProof]
      refine Nat.le_trans (gStarStruct_size _ _ _) ?_
      simp only [List.length_map]
      dsimp only [K]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  | @cut Γ₀ Δ₀ φ _ _ ih1 ih2 =>
      exact polyDom_mono (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 Γ₀ Δ₀))
        fun ρ L => by dsimp only [compileV0ExtProof, gStarSize]; omega
  | constFalseL =>
      exact polyDom_mono (polyDom_const 10) fun _ _ => by
        simp only [compileV0ExtProof, gStarSize, List.map, translateS0, qBool,
          seqSize, qListSize, qSize, ↓reduceIte, Bool.false_eq_true]; omega
  | constTrueR =>
      exact polyDom_mono (polyDom_const 10) fun _ _ => by
        simp only [compileV0ExtProof, gStarSize, List.map, translateS0, qBool,
          seqSize, qListSize, qSize, ↓reduceIte]; omega
  | @negL Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 (.neg φ :: Γ₀) Δ₀)) fun ρ L => by
        dsimp only [compileV0ExtProof, gStarSize]; omega
  | @negR Γ₀ Δ₀ φ _ ih =>
      exact polyDom_mono (polyDom_add ih (polyDom_seqSizeS0 Γ₀ (.neg φ :: Δ₀))) fun ρ L => by
        dsimp only [compileV0ExtProof, gStarSize]; omega
  | @andL₁ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 4) (polyDom_seqSizeS0 (.and φ ψ :: Γ₀) Δ₀)))
        fun ρ L => by
          dsimp only [compileV0ExtProof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize, List.nil_append]; omega
  | @andL₂ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.and φ ψ :: Γ₀) Δ₀)))
        fun ρ L => by
          dsimp only [compileV0ExtProof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize]; omega
  | @andR Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      exact polyDom_mono
        (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 Γ₀ (.and φ ψ :: Δ₀)))
        fun ρ L => by dsimp only [compileV0ExtProof, gStarSize]; omega
  | @orL Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      exact polyDom_mono
        (polyDom_add (polyDom_add ih1 ih2) (polyDom_seqSizeS0 (.or φ ψ :: Γ₀) Δ₀))
        fun ρ L => by dsimp only [compileV0ExtProof, gStarSize]; omega
  | @orR₁ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 4) (polyDom_seqSizeS0 Γ₀ (.or φ ψ :: Δ₀))))
        fun ρ L => by
          dsimp only [compileV0ExtProof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize, List.nil_append]; omega
  | @orR₂ Γ₀ Δ₀ φ ψ _ ih =>
      exact polyDom_mono
        (polyDom_add ih (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 Γ₀ (.or φ ψ :: Δ₀))))
        fun ρ L => by
          dsimp only [compileV0ExtProof, gStarSize, List.map, translateS0, seqSize, qListSize,
            qSize]; omega
  | @bAllL Γ₀ Δ₀ x b s φ _ ih =>
      have hdom := polyDom_add ih
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.lt s b :: .bAll x b φ :: Γ₀) Δ₀))
            (polyDom_const 8)))
      refine polyDom_mono hdom fun ρ L => ?_
      dsimp only [compileV0ExtProof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQConjProj_size _ _ _ _) _) ?_
        rw [gStarSize_castL, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]; omega
        simp only [List.map_cons, translateS0, qSize_qBool, seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | @bAllR Γ₀ Δ₀ x z b φ hfresh _ ih =>
      refine polyDom_rangeMap_aux z b ih (polyDom_qSizeS0 (.bAll x b φ))
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L M hM => ?_
      dsimp only [compileV0ExtProof]
      let stepB := M + 2 * qSize (translateS0 ρ L (.bAll x b φ)) +
        2 * seqSize (Γ₀.map (translateS0 ρ L)) (Δ₀.map (translateS0 ρ L)) + 4
      refine Nat.le_trans (gStarConjRMap_size (List.range (b.evalLen ρ L)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateS0 (updateEnv ρ x k) L φ ∈
            (List.range (b.evalLen ρ L)).map (fun j => translateS0 (updateEnv ρ x j) L φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateS0 (updateEnv ρ x k) L φ) ≤
            qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bAll x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qConj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExL Γ₀ Δ₀ x z b φ hfresh _ ih =>
      refine polyDom_rangeMap_aux z b ih (polyDom_qSizeS0 (.bEx x b φ))
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L M hM => ?_
      dsimp only [compileV0ExtProof]
      let stepB := M + 2 * qSize (translateS0 ρ L (.bEx x b φ)) +
        2 * seqSize (Γ₀.map (translateS0 ρ L)) (Δ₀.map (translateS0 ρ L)) + 4
      refine Nat.le_trans (gStarDisjLMap_size (List.range (b.evalLen ρ L)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ L := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateS0 (updateEnv ρ x k) L φ ∈
            (List.range (b.evalLen ρ L)).map (fun j => translateS0 (updateEnv ρ x j) L φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateS0 (updateEnv ρ x k) L φ) ≤
            qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExR Γ₀ Δ₀ x b s φ _ ih =>
      have hdom := polyDom_add ih
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3) (polyDom_seqSizeS0 (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)))
            (polyDom_const 8)))
      refine polyDom_mono hdom fun ρ L => ?_
      dsimp only [compileV0ExtProof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQDisjInj_size _ _ _ _) _) ?_
        rw [gStarSize_castR, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
            translateS0 (updateEnv ρ x k) L φ) ≤ qSize (translateS0 ρ L (.bEx x b φ)) := by
          dsimp only [translateS0]; rw [qSize_qDisj]; omega
        simp only [List.map_cons, translateS0, qSize_qBool, seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | basicMemLtLen t X =>
      exact polyDom_mono (polyDom_const 20) fun ρ L => by
        dsimp only [compileV0ExtProof]
        have hm : qSize (if t.evalLen ρ L < L X then QForm.fvar (strBitVar X (t.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        split_ifs <;>
          simp only [gStarSize, List.map, translateS0, qSize_qBool, seqSize, qListSize, hm] <;>
          omega
  | basicMemCong t₁ t₂ X =>
      exact polyDom_mono (polyDom_const 20) fun ρ L => by
        dsimp only [compileV0ExtProof]
        have hm1 : qSize (if t₁.evalLen ρ L < L X then QForm.fvar (strBitVar X (t₁.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        have hm2 : qSize (if t₂.evalLen ρ L < L X then QForm.fvar (strBitVar X (t₂.evalLen ρ L))
            else QForm.bot) = 1 := by split <;> rfl
        split_ifs <;>
          simp only [gStarSize, List.map, translateS0, qSize_qBool, seqSize, qListSize, hm1, hm2] <;>
          omega
  | @basicArith Γ₀ Δ₀ hatoms hvalid =>
      exact polyDom_mono (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L => by
        dsimp only [compileV0ExtProof]; rw [gStarBasicArith_size]
  | @ind Γ₀ Δ₀ x z t φ hfresh _ _ ihBase ihStep =>
      refine polyDom_ind_aux x z t ihBase ihStep (polyDom_qSizeS0 φ)
        (polyDom_seqSizeS0 Γ₀ Δ₀) fun ρ L BS MF hBS hMF => ?_
      dsimp only [compileV0ExtProof]
      rw [gStarSize_castR]
      refine Nat.le_trans (gStarCutChain_size _ (t.evalLen ρ L) BS MF _
        (fun k hk => hMF k hk) _ _ fun k hk => ?_) ?_
      · rw [gStarSize_castL, gStarSize_castR]; exact hBS k hk
      · rw [gStarSize_castR]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-! ## Section 2: Constructive `V^i → G_i^*` Compiler (`compileViProof`) -/

/-- Compatibility of a propositional length environment `Lenv` with an anchored string-length
context `L : List (Nat × NumTerm)` under number assignment `ρ`. -/
def ValidLenEnv (L : List (Nat × NumTerm)) (ρ Lenv : Nat → Nat) : Prop :=
  ∀ p ∈ L, Lenv p.1 = p.2.evalLen ρ Lenv

/-- The empty string-length context `[]` is satisfied by every `(ρ, Lenv)`. -/
theorem validLenEnv_nil (ρ Lenv : Nat → Nat) : ValidLenEnv [] ρ Lenv :=
  fun _ hp => False.elim (List.not_mem_nil hp)

private theorem validLenEnv_tail {p : Nat × NumTerm} {L : List (Nat × NumTerm)}
    {ρ Lenv : Nat → Nat} (h : ValidLenEnv (p :: L) ρ Lenv) :
    ValidLenEnv L ρ Lenv :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem validLenEnv_updateNum_fresh {L : List (Nat × NumTerm)} {ρ Lenv : Nat → Nat}
    {z : Nat} (hLen : ValidLenEnv L ρ Lenv) (hz : ∀ p ∈ L, p.2.maxVar < z) (k : Nat) :
    ValidLenEnv L (updateEnv ρ z k) Lenv :=
  fun p hp => by
    rw [evalLen_update_above p.2 ρ Lenv z k (hz p hp)]
    exact hLen p hp

private theorem numTerm_evalLen_updateStr_unused (Z m : Nat) (ρ Lenv : Nat → Nat) :
    ∀ (t : NumTerm), t.hasStrVar Z = false → t.evalLen ρ (updateEnv Lenv Z m) = t.evalLen ρ Lenv
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [NumTerm.evalLen, updateEnv, h]
  | .add a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv a h.1,
          numTerm_evalLen_updateStr_unused Z m ρ Lenv b h.2]
  | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv a h.1,
          numTerm_evalLen_updateStr_unused Z m ρ Lenv b h.2]

private theorem validLenEnv_cons_fresh {L : List (Nat × NumTerm)} {ρ Lenv : Nat → Nat}
    {Z : Nat} {t : NumTerm} (hLen : ValidLenEnv L ρ Lenv)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false) (hZt : t.hasStrVar Z = false) :
    ValidLenEnv ((Z, t) :: L) ρ (updateEnv Lenv Z (t.evalLen ρ Lenv)) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hrest
  · simp only [updateEnv_same]
    exact (numTerm_evalLen_updateStr_unused Z _ ρ Lenv t hZt).symm
  · obtain ⟨hne, hhas⟩ := hZL p hrest
    rw [updateEnv_ne _ _ hne, numTerm_evalLen_updateStr_unused Z _ ρ Lenv p.2 hhas]
    exact hLen p hrest

/-- Updating length environment `Lenv` at a string variable `Z` that does not occur free in `φ`
leaves `translateSOForm ρ Lenv φ` unchanged. -/
theorem translateSOForm_updateLen_of_hasFreeStrVar_false (Z m : Nat) :
    ∀ (φ : SOFormula) (ρ Lenv : Nat → Nat),
      φ.hasFreeStrVar Z = false →
      translateSOForm ρ (updateEnv Lenv Z m) φ = translateSOForm ρ Lenv φ
  | .s0 φ₀, ρ, Lenv, h => translateS0_updateLen_unused Z m φ₀ ρ Lenv h
  | .neg φ, ρ, Lenv, h =>
      congrArg QForm.neg (translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ Lenv h)
  | .and φ ψ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.and
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ Lenv h.1)
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m ψ ρ Lenv h.2)
  | .or φ ψ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.or
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ Lenv h.1)
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m ψ ρ Lenv h.2)
  | .imp φ ψ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.imp
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ Lenv h.1)
        (translateSOForm_updateLen_of_hasFreeStrVar_false Z m ψ ρ Lenv h.2)
  | .bAll x b φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ (updateEnv ρ x k) Lenv h.2
  | .bEx x b φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ (updateEnv ρ x k) Lenv h.2
  | .exStr W t φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv t h.1]
      by_cases hWZ : W = Z
      · subst hWZ; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hWZ, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm Lenv m _ (Ne.symm hWZ),
          translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ _ h.2]
  | .allStr W t φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateStr_unused Z m ρ Lenv t h.1]
      by_cases hWZ : W = Z
      · subst hWZ; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hWZ, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm Lenv m _ (Ne.symm hWZ),
          translateSOForm_updateLen_of_hasFreeStrVar_false Z m φ ρ _ h.2]

/-- If string variable `Z` does not occur free in `φ`, no propositional bit variable `strBitVar Z k`
occurs free in `translateSOForm ρ Lenv φ`. -/
theorem usesVarQ_translateSOForm_of_hasFreeStrVar_false (Z k : Nat) :
    ∀ (φ : SOFormula) (ρ Lenv : Nat → Nat),
      φ.hasFreeStrVar Z = false →
      usesVarQ (strBitVar Z k) (translateSOForm ρ Lenv φ) = false
  | .s0 φ₀, ρ, Lenv, h => usesVarQ_translateS0_false Z k φ₀ ρ Lenv h
  | .neg φ, ρ, Lenv, h => usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ ρ Lenv h
  | .and φ ψ, ρ, Lenv, h | .or φ ψ, ρ, Lenv, h | .imp φ ψ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      simp [translateSOForm, usesVarQ,
        usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ ρ Lenv h.1,
        usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k ψ ρ Lenv h.2]
  | .bAll x b φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ Lenv) = js
      induction js with
      | nil => rfl
      | cons j rest ih =>
          simp [List.map_cons, qConj, usesVarQ,
            usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ (updateEnv ρ x j) Lenv h.2, ih]
  | .bEx x b φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ Lenv) = js
      induction js with
      | nil => rfl
      | cons j rest ih =>
          simp [List.map_cons, qDisj, usesVarQ,
            usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ (updateEnv ρ x j) Lenv h.2, ih]
  | .exStr W t φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [usesVarQ_exBlockQ]
      by_cases hex : ∃ j, j < t.evalLen ρ Lenv ∧ strBitVar Z k = strBitVar W j
      · simp [hex]
      · simp only [hex, ↓reduceIte]
        by_cases hWZ : W = Z
        · subst hWZ
          have hge : t.evalLen ρ Lenv ≤ k := by
            by_contra hlt; exact hex ⟨k, by omega, rfl⟩
          exact usesVarQ_translateSOForm_ge_len W k φ ρ (updateEnv Lenv W (t.evalLen ρ Lenv))
            (by simp [updateEnv, hge])
        · simp only [hWZ, ↓reduceIte] at h
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ ρ _ h.2
  | .allStr W t φ, ρ, Lenv, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [usesVarQ_allBlockQ]
      by_cases hex : ∃ j, j < t.evalLen ρ Lenv ∧ strBitVar Z k = strBitVar W j
      · simp [hex]
      · simp only [hex, ↓reduceIte]
        by_cases hWZ : W = Z
        · subst hWZ
          have hge : t.evalLen ρ Lenv ≤ k := by
            by_contra hlt; exact hex ⟨k, by omega, rfl⟩
          exact usesVarQ_translateSOForm_ge_len W k φ ρ (updateEnv Lenv W (t.evalLen ρ Lenv))
            (by simp [updateEnv, hge])
        · simp only [hWZ, ↓reduceIte] at h
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k φ ρ _ h.2

private theorem hasBoundStrVar_false_of_hasStrVar_false {Z : Nat} :
    ∀ φ : SOFormula, φ.hasStrVar Z = false → φ.hasBoundStrVar Z = false
  | .s0 _, _ => rfl
  | .neg φ, h => hasBoundStrVar_false_of_hasStrVar_false φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp [SOFormula.hasBoundStrVar, hasBoundStrVar_false_of_hasStrVar_false φ h.1,
        hasBoundStrVar_false_of_hasStrVar_false ψ h.2]
  | .bAll _ _ φ, h | .bEx _ _ φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact hasBoundStrVar_false_of_hasStrVar_false φ h.2
  | .exStr W _ φ, h | .allStr W _ φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp [SOFormula.hasBoundStrVar, h.1, hasBoundStrVar_false_of_hasStrVar_false φ h.2.2]

private theorem exBlockQ_translate_renameStr_fresh (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (ρ Lenv : Nat → Nat) (hZφ : Z = Y ∨ φ.hasStrVar Z = false) :
    exBlockQ Z (t.evalLen ρ Lenv)
      (translateSOForm ρ (updateEnv Lenv Z (t.evalLen ρ Lenv)) (φ.renameStr Y Z)) =
    translateSOForm ρ Lenv (.exStr Y t φ) := by
  let m := t.evalLen ρ Lenv
  dsimp only [translateSOForm]
  by_cases hZY : Z = Y
  · subst hZY
    have hr := translateSOForm_renameStr Z Z φ ρ (updateEnv Lenv Z m) (Or.inl rfl)
    simp only [updateEnv_same, SecondOrderPSpaceExpArith.updateEnv_idem] at hr
    have hid : substFVar (substBlockMap Z m fun j => .fvar (strBitVar Z j))
        (translateSOForm ρ (updateEnv Lenv Z m) φ) =
        translateSOForm ρ (updateEnv Lenv Z m) φ := by
      calc
        _ = substFVar QForm.fvar (translateSOForm ρ (updateEnv Lenv Z m) φ) :=
          substFVar_congr _ fun q _ => by
            by_cases hex : ∃ j, j < m ∧ q = strBitVar Z j
            · rcases hex with ⟨j, hj, rfl⟩
              exact substBlockMap_same Z m (fun j => QForm.fvar (strBitVar Z j)) j hj
            · exact substBlockMap_other Z m (fun j => QForm.fvar (strBitVar Z j)) q
                fun j hj h => hex ⟨j, hj, h⟩
        _ = _ := substFVar_id _
    rw [hr, hid]
  · have hZ : φ.hasStrVar Z = false := hZφ.resolve_left hZY
    have hnb : φ.hasBoundStrVar Z = false := hasBoundStrVar_false_of_hasStrVar_false φ hZ
    have hZf : φ.hasFreeStrVar Z = false := SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hZ
    have hr := translateSOForm_renameStr Y Z φ ρ (updateEnv Lenv Z m) (Or.inr hnb)
    simp only [updateEnv_same] at hr
    have hcomm : updateEnv (updateEnv Lenv Z m) Y m = updateEnv (updateEnv Lenv Y m) Z m :=
      SecondOrderPSpaceExpArith.updateEnv_comm Lenv m m hZY
    have hunused : translateSOForm ρ (updateEnv (updateEnv Lenv Z m) Y m) φ =
        translateSOForm ρ (updateEnv Lenv Y m) φ := by
      rw [hcomm]; exact translateSOForm_updateLen_unused Z m φ ρ (updateEnv Lenv Y m) hZf
    rw [hr, hunused]
    exact exBlockQ_rename_eq Y Z (Ne.symm hZY) m (translateSOForm ρ (updateEnv Lenv Y m) φ)
      fun j _ => usesVarQ_translateSOForm_false Z j φ ρ (updateEnv Lenv Y m) hZf

private theorem allBlockQ_translate_renameStr_fresh (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (ρ Lenv : Nat → Nat) (hZφ : Z = Y ∨ φ.hasStrVar Z = false) :
    allBlockQ Z (t.evalLen ρ Lenv)
      (translateSOForm ρ (updateEnv Lenv Z (t.evalLen ρ Lenv)) (φ.renameStr Y Z)) =
    translateSOForm ρ Lenv (.allStr Y t φ) := by
  let m := t.evalLen ρ Lenv
  dsimp only [translateSOForm]
  by_cases hZY : Z = Y
  · subst hZY
    have hr := translateSOForm_renameStr Z Z φ ρ (updateEnv Lenv Z m) (Or.inl rfl)
    simp only [updateEnv_same, SecondOrderPSpaceExpArith.updateEnv_idem] at hr
    have hid : substFVar (substBlockMap Z m fun j => .fvar (strBitVar Z j))
        (translateSOForm ρ (updateEnv Lenv Z m) φ) =
        translateSOForm ρ (updateEnv Lenv Z m) φ := by
      calc
        _ = substFVar QForm.fvar (translateSOForm ρ (updateEnv Lenv Z m) φ) :=
          substFVar_congr _ fun q _ => by
            by_cases hex : ∃ j, j < m ∧ q = strBitVar Z j
            · rcases hex with ⟨j, hj, rfl⟩
              exact substBlockMap_same Z m (fun j => QForm.fvar (strBitVar Z j)) j hj
            · exact substBlockMap_other Z m (fun j => QForm.fvar (strBitVar Z j)) q
                fun j hj h => hex ⟨j, hj, h⟩
        _ = _ := substFVar_id _
    rw [hr, hid]
  · have hZ : φ.hasStrVar Z = false := hZφ.resolve_left hZY
    have hnb : φ.hasBoundStrVar Z = false := hasBoundStrVar_false_of_hasStrVar_false φ hZ
    have hZf : φ.hasFreeStrVar Z = false := SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hZ
    have hr := translateSOForm_renameStr Y Z φ ρ (updateEnv Lenv Z m) (Or.inr hnb)
    simp only [updateEnv_same] at hr
    have hcomm : updateEnv (updateEnv Lenv Z m) Y m = updateEnv (updateEnv Lenv Y m) Z m :=
      SecondOrderPSpaceExpArith.updateEnv_comm Lenv m m hZY
    have hunused : translateSOForm ρ (updateEnv (updateEnv Lenv Z m) Y m) φ =
        translateSOForm ρ (updateEnv Lenv Y m) φ := by
      rw [hcomm]; exact translateSOForm_updateLen_unused Z m φ ρ (updateEnv Lenv Y m) hZf
    rw [hr, hunused]
    exact allBlockQ_rename_eq Y Z (Ne.symm hZY) m (translateSOForm ρ (updateEnv Lenv Y m) φ)
      fun j _ => usesVarQ_translateSOForm_false Z j φ ρ (updateEnv Lenv Y m) hZf

private theorem map_s0_translateSOForm (ρ Lenv : Nat → Nat) :
    ∀ (Γ : List SigmaB0Form),
      (Γ.map SOFormula.s0).map (translateSOForm ρ Lenv) = Γ.map (translateS0 ρ Lenv)
  | [] => rfl
  | φ :: rest => congrArg (translateS0 ρ Lenv φ :: ·) (map_s0_translateSOForm ρ Lenv rest)

private theorem map_translateSOForm_updateNum_fresh {z k : Nat} {ρ Lenv : Nat → Nat} :
    ∀ (Γ : List SOFormula), (∀ γ ∈ Γ, γ.maxNumVar < z) →
      Γ.map (translateSOForm (updateEnv ρ z k) Lenv) = Γ.map (translateSOForm ρ Lenv)
  | [], _ => rfl
  | γ :: rest, h => by
      have h1 : translateSOForm (updateEnv ρ z k) Lenv γ = translateSOForm ρ Lenv γ :=
        translateSOForm_congr_num γ _ _ Lenv fun u hu => by
          have huz : u ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hu (h γ List.mem_cons_self))
          simp [updateEnv, huz]
      simp only [List.map_cons, h1,
        map_translateSOForm_updateNum_fresh rest fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)]

private theorem map_translateSOForm_updateLen_fresh {Z m : Nat} {ρ Lenv : Nat → Nat} :
    ∀ (Γ : List SOFormula), (∀ γ ∈ Γ, γ.hasFreeStrVar Z = false) →
      Γ.map (translateSOForm ρ (updateEnv Lenv Z m)) = Γ.map (translateSOForm ρ Lenv)
  | [], _ => rfl
  | γ :: rest, h => by
      have h1 := translateSOForm_updateLen_of_hasFreeStrVar_false Z m γ ρ Lenv
        (h γ List.mem_cons_self)
      simp only [List.map_cons, h1,
        map_translateSOForm_updateLen_fresh rest fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)]

private def gStarChainR {r : Nat} {Γ Δ : List QForm} {A A' : QForm}
    (hA : isSigOrPi r A = true)
    (d₁ : GStarProof r Γ (A :: Δ))
    (d₂ : GStarProof 0 [A] [A']) :
    GStarProof r Γ (A' :: Δ) :=
  let d₁' : GStarProof r Γ (A :: A' :: Δ) :=
    .exchangeR (Δ₁ := []) A' A (.weakenR A' d₁)
  let d₂' : GStarProof r (A :: Γ) (A' :: Δ) :=
    gStarStruct
      (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (gStarMonoRank (Nat.zero_le r) d₂)
  gStarSigOrPiCut A hA d₁' d₂'

private theorem gStarChainR_size {r : Nat} {Γ Δ : List QForm} {A A' : QForm}
    (hA : isSigOrPi r A = true)
    (d₁ : GStarProof r Γ (A :: Δ))
    (d₂ : GStarProof 0 [A] [A']) :
    gStarSize (gStarChainR hA d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ +
        24 * (Γ.length + Δ.length + 6) ^ 2 * (qSize A + qSize A' + seqSize Γ Δ + 4) := by
  dsimp only [gStarChainR]
  have hcut := gStarSigOrPiCut_size A hA
    (.exchangeR (Δ₁ := []) A' A (.weakenR A' d₁))
    (gStarStruct
      (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (gStarMonoRank (Nat.zero_le r) d₂))
  have hst := gStarStruct_size
    (Γ := [A]) (Γ' := A :: Γ) (Δ := [A']) (Δ' := A' :: Δ)
    (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
    (gStarMonoRank (Nat.zero_le r) d₂)
  rw [gStar_mono_rank] at hst
  simp only [gStarSize, seqSize, qListSize, List.nil_append, List.length_cons,
    List.length_nil] at hcut hst ⊢
  have hsq : (1 + (Γ.length + 1) + 1 + (Δ.length + 1) + 2) ^ 2 =
      (Γ.length + Δ.length + 6) ^ 2 := by congr 1; omega
  rw [hsq] at hst
  set M := (Γ.length + Δ.length + 6) ^ 2
  have h1 : 1 ≤ M := Nat.pow_pos (by omega)
  nlinarith

private def gStarChainL {r : Nat} {Γ Δ : List QForm} {A A' : QForm}
    (hA : isSigOrPi r A = true)
    (d₁ : GStarProof 0 [A'] [A])
    (d₂ : GStarProof r (A :: Γ) Δ) :
    GStarProof r (A' :: Γ) Δ :=
  let d₁' : GStarProof r (A' :: Γ) (A :: Δ) :=
    gStarStruct
      (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (gStarMonoRank (Nat.zero_le r) d₁)
  let d₂' : GStarProof r (A :: A' :: Γ) Δ :=
    .exchangeL (Γ₁ := []) A' A (.weakenL A' d₂)
  gStarSigOrPiCut A hA d₁' d₂'

private theorem gStarChainL_size {r : Nat} {Γ Δ : List QForm} {A A' : QForm}
    (hA : isSigOrPi r A = true)
    (d₁ : GStarProof 0 [A'] [A])
    (d₂ : GStarProof r (A :: Γ) Δ) :
    gStarSize (gStarChainL hA d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ +
        24 * (Γ.length + Δ.length + 6) ^ 2 * (qSize A + qSize A' + seqSize Γ Δ + 4) := by
  dsimp only [gStarChainL]
  have hcut := gStarSigOrPiCut_size A hA
    (gStarStruct
      (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (gStarMonoRank (Nat.zero_le r) d₁))
    (.exchangeL (Γ₁ := []) A' A (.weakenL A' d₂))
  have hst := gStarStruct_size
    (Γ := [A']) (Γ' := A' :: Γ) (Δ := [A]) (Δ' := A :: Δ)
    (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact List.mem_cons_self)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
    (gStarMonoRank (Nat.zero_le r) d₁)
  rw [gStar_mono_rank] at hst
  simp only [gStarSize, seqSize, qListSize, List.nil_append, List.length_cons,
    List.length_nil] at hcut hst ⊢
  have hsq : (1 + (Γ.length + 1) + 1 + (Δ.length + 1) + 2) ^ 2 =
      (Γ.length + Δ.length + 6) ^ 2 := by congr 1; omega
  rw [hsq] at hst
  set M := (Γ.length + Δ.length + 6) ^ 2
  have h1 : 1 ≤ M := Nat.pow_pos (by omega)
  nlinarith

private theorem allSigmaOrPiB_head {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : IsSigmaOrPiB r φ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h; exact h.1

private theorem allSigmaOrPiB_tail {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : AllSigmaOrPiB r Γ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h; exact h.2

private theorem allSigmaOrPiB_cons_mpr {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h1 : IsSigmaOrPiB r φ = true) (h2 : AllSigmaOrPiB r Γ = true) :
    AllSigmaOrPiB r (φ :: Γ) = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true]; exact ⟨h1, h2⟩

private theorem allSigmaOrPiB_swap {r : Nat} {Γ₁ Γ₂ : List SOFormula} {φ ψ : SOFormula}
    (h : AllSigmaOrPiB r (Γ₁ ++ ψ :: φ :: Γ₂) = true) :
    AllSigmaOrPiB r (Γ₁ ++ φ :: ψ :: Γ₂) = true := by
  simp only [AllSigmaOrPiB, List.all_append, List.all_cons, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- **Constructive `V^i → G_r^*` Sequent Compiler (`compileViProof`, `[propext, Quot.sound]`):**
Compiles any `π : ViProof i L Γ Δ` whose formulas lie in `Σ^B_r ∪ Π^B_r` (`max 1 i ≤ r`) into an
explicit tree-like quantified propositional derivation `GStarProof r` under any compatible
first-order and length environments `(ρ, Lenv)`. -/
def compileViProof {i r : Nat} (hr : max 1 i ≤ r)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : ViProof i L Γ Δ)
    (hΓ : AllSigmaOrPiB r Γ = true) (hΔ : AllSigmaOrPiB r Δ = true)
    (ρ Lenv : Nat → Nat) (hLen : ValidLenEnv L ρ Lenv) :
    GStarProof r (Γ.map (translateSOForm ρ Lenv)) (Δ.map (translateSOForm ρ Lenv)) :=
  match π with
  | .ofV0 (Γ := Γ₀) (Δ := Δ₀) π₀ =>
      gStarCastL (map_s0_translateSOForm ρ Lenv Γ₀).symm
        (gStarCastR (map_s0_translateSOForm ρ Lenv Δ₀).symm
          (gStarMonoRank (Nat.zero_le r) (compileV0Proof π₀ ρ Lenv)))
  | .ofV0Ext (Γ := Γ₀) (Δ := Δ₀) π₀ =>
      gStarCastL (map_s0_translateSOForm ρ Lenv Γ₀).symm
        (gStarCastR (map_s0_translateSOForm ρ Lenv Δ₀).symm
          (gStarMonoRank (Nat.zero_le r) (compileV0ExtProof π₀ ρ Lenv)))
  | .ax φ => .ax (translateSOForm ρ Lenv φ) List.mem_cons_self List.mem_cons_self
  | .lenAx X t hL =>
      have heq : Lenv X = t.evalLen ρ Lenv := hLen (X, t) hL
      .topR (by simp [translateSOForm, translateS0, NumTerm.evalLen, heq, qBool])
  | .weakLen _ π₀ => compileViProof hr π₀ hΓ hΔ ρ Lenv (validLenEnv_tail hLen)
  | .weakL φ π₀ =>
      .weakenL (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ (allSigmaOrPiB_tail hΓ) hΔ ρ Lenv hLen)
  | .weakR φ π₀ =>
      .weakenR (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ hΓ (allSigmaOrPiB_tail hΔ) ρ Lenv hLen)
  | .contrL φ π₀ =>
      .contractL (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ (allSigmaOrPiB_cons_mpr (allSigmaOrPiB_head hΓ) hΓ) hΔ ρ Lenv hLen)
  | .contrR φ π₀ =>
      .contractR (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ hΓ (allSigmaOrPiB_cons_mpr (allSigmaOrPiB_head hΔ) hΔ) ρ Lenv hLen)
  | .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ π₀ =>
      have h1 : ((Γ₁ ++ φ :: ψ :: Γ₂).map (translateSOForm ρ Lenv)) =
          Γ₁.map (translateSOForm ρ Lenv) ++ translateSOForm ρ Lenv φ ::
            translateSOForm ρ Lenv ψ :: Γ₂.map (translateSOForm ρ Lenv) := by simp
      have h2 : (Γ₁.map (translateSOForm ρ Lenv) ++ translateSOForm ρ Lenv ψ ::
          translateSOForm ρ Lenv φ :: Γ₂.map (translateSOForm ρ Lenv)) =
          ((Γ₁ ++ ψ :: φ :: Γ₂).map (translateSOForm ρ Lenv)) := by simp
      gStarCastL h2 (.exchangeL _ _
        (gStarCastL h1 (compileViProof hr π₀ (allSigmaOrPiB_swap hΓ) hΔ ρ Lenv hLen)))
  | .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) φ ψ π₀ =>
      have h1 : ((Δ₁ ++ φ :: ψ :: Δ₂).map (translateSOForm ρ Lenv)) =
          Δ₁.map (translateSOForm ρ Lenv) ++ translateSOForm ρ Lenv φ ::
            translateSOForm ρ Lenv ψ :: Δ₂.map (translateSOForm ρ Lenv) := by simp
      have h2 : (Δ₁.map (translateSOForm ρ Lenv) ++ translateSOForm ρ Lenv ψ ::
          translateSOForm ρ Lenv φ :: Δ₂.map (translateSOForm ρ Lenv)) =
          ((Δ₁ ++ ψ :: φ :: Δ₂).map (translateSOForm ρ Lenv)) := by simp
      gStarCastR h2 (.exchangeR _ _
        (gStarCastR h1 (compileViProof hr π₀ hΓ (allSigmaOrPiB_swap hΔ) ρ Lenv hLen)))
  | .s0LiftL (Γ := Γ₀) hl π₀ =>
      gStarCastL (congrArg (· :: Γ₀.map (translateSOForm ρ Lenv))
        (translateSOForm_s0Lift hl ρ Lenv).symm)
        (compileViProof hr π₀
          (allSigmaOrPiB_cons_mpr (hl.isSigmaOrPiB r) (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen)
  | .s0UnliftL (Γ := Γ₀) (φ := φ₀) hl π₀ =>
      gStarCastL (congrArg (· :: Γ₀.map (translateSOForm ρ Lenv))
        (translateSOForm_s0Lift hl ρ Lenv))
        (compileViProof hr π₀
          (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen)
  | .s0LiftR (Δ := Δ₀) hl π₀ =>
      gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv))
        (translateSOForm_s0Lift hl ρ Lenv).symm)
        (compileViProof hr π₀ hΓ
          (allSigmaOrPiB_cons_mpr (hl.isSigmaOrPiB r) (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
  | .s0UnliftR (Δ := Δ₀) hl π₀ =>
      gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv))
        (translateSOForm_s0Lift hl ρ Lenv))
        (compileViProof hr π₀ hΓ
          (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
  | .negL φ π₀ =>
      have hφ : IsSigmaOrPiB r φ = true := by
        have h0 := allSigmaOrPiB_head hΓ; rwa [isSigmaOrPiB_neg] at h0
      .negL (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons_mpr hφ hΔ) ρ Lenv hLen)
  | .negR φ π₀ =>
      have hφ : IsSigmaOrPiB r φ = true := by
        have h0 := allSigmaOrPiB_head hΔ; rwa [isSigmaOrPiB_neg] at h0
      .negR (translateSOForm ρ Lenv φ)
        (compileViProof hr π₀ (allSigmaOrPiB_cons_mpr hφ hΓ) (allSigmaOrPiB_tail hΔ) ρ Lenv hLen)
  | .andL φ ψ π₀ =>
      have hp := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΓ)
      .andL (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr π₀
          (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ)))
          hΔ ρ Lenv hLen)
  | .andR φ ψ p1 p2 =>
      have hp := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΔ)
      .andR (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr p1 hΓ (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
        (compileViProof hr p2 hΓ (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
  | .orL φ ψ p1 p2 =>
      have hp := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΓ)
      .orL (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr p1 (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen)
        (compileViProof hr p2 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen)
  | .orR φ ψ π₀ =>
      have hp := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΔ)
      .orR (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr π₀ hΓ
          (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ)))
          ρ Lenv hLen)
  | .impL φ ψ p1 p2 =>
      have hp := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΓ)
      .impL (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr p1 (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons_mpr hp.1 hΔ) ρ Lenv hLen)
        (compileViProof hr p2 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen)
  | .impR φ ψ π₀ =>
      have hp := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΔ)
      .impR (translateSOForm ρ Lenv φ) (translateSOForm ρ Lenv ψ)
        (compileViProof hr π₀ (allSigmaOrPiB_cons_mpr hp.1 hΓ)
          (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
  | .bAllL (Γ := Γ₀) x b s φ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substNum x s) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head (allSigmaOrPiB_tail hΓ))
      let d_sub := compileViProof hr π₀
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail (allSigmaOrPiB_tail hΓ))) hΔ ρ Lenv hLen
      if hlt : s.evalLen ρ Lenv < b.evalLen ρ Lenv then
        let fs := (List.range (b.evalLen ρ Lenv)).map fun k =>
          translateSOForm (updateEnv ρ x k) Lenv φ
        have hidx : s.evalLen ρ Lenv < fs.length := by simp [fs, hlt]
        have hget : translateSOForm ρ Lenv (φ.substNum x s) = fs[s.evalLen ρ Lenv] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateSOForm_substNum x s φ ρ Lenv
        have hlt_top : translateSOForm ρ Lenv (.s0 (.lt s b)) = .top := by
          simp [translateSOForm, translateS0, qBool, hlt]
        let d_proj := gStarQConjProj fs (s.evalLen ρ Lenv) hidx
          (gStarCastL (congrArg (· :: Γ₀.map (translateSOForm ρ Lenv)) hget) d_sub)
        gStarCastL (by simp [List.map_cons, hlt_top]; rfl) (.weakenL .top d_proj)
      else
        have hlt_bot : translateSOForm ρ Lenv (.s0 (.lt s b)) = .bot := by
          simp [translateSOForm, translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | .bAllR (Γ := Γ₀) (Δ := Δ₀) x z b φ _ _ hfresh π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substNum x (.var z)) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head hΔ)
      have hΓ' : AllSigmaOrPiB r (.s0 (.lt (.var z) b) :: Γ₀) = true :=
        allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) hΓ
      have hΔ' : AllSigmaOrPiB r (φ.substNum x (.var z) :: Δ₀) = true :=
        allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)
      gStarConjRMap (List.range (b.evalLen ρ Lenv))
        (fun k => translateSOForm (updateEnv ρ x k) Lenv φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ Lenv := List.mem_range.mp hk
          have hLen' := validLenEnv_updateNum_fresh hLen hfresh.1 k
          have hb_eq : b.evalLen (updateEnv ρ z k) Lenv = b.evalLen ρ Lenv :=
            evalLen_update_above b ρ Lenv z k hfresh.2.1
          have htop : translateSOForm (updateEnv ρ z k) Lenv (.s0 (.lt (.var z) b)) = .top := by
            simp [translateSOForm, translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hφ_eq : translateSOForm (updateEnv ρ z k) Lenv (φ.substNum x (.var z)) =
              translateSOForm (updateEnv ρ x k) Lenv φ := by
            rw [translateSOForm_substNum]
            simp only [NumTerm.evalLen, updateEnv_same]
            refine translateSOForm_congr_num φ _ _ Lenv fun y hy => ?_
            by_cases hyx : y = x
            · subst hyx; simp
            · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.2.2.1)
              simp [updateEnv, hyx, hyz]
          have hΓ_eq := map_translateSOForm_updateNum_fresh Γ₀ hfresh.2.2.2.1
            (k := k) (ρ := ρ) (Lenv := Lenv)
          have hΔ_eq := map_translateSOForm_updateNum_fresh Δ₀ hfresh.2.2.2.2
            (k := k) (ρ := ρ) (Lenv := Lenv)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hΓ_eq])
            (gStarCastR (by simp [List.map_cons, hφ_eq, hΔ_eq])
              (compileViProof hr π₀ hΓ' hΔ' (updateEnv ρ z k) Lenv hLen')))
  | .bExL (Γ := Γ₀) (Δ := Δ₀) x z b φ _ _ hfresh π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substNum x (.var z)) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΓ)
      have hΓ' : AllSigmaOrPiB r (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ₀) = true :=
        allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB])
          (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ))
      gStarDisjLMap (List.range (b.evalLen ρ Lenv))
        (fun k => translateSOForm (updateEnv ρ x k) Lenv φ)
        fun k hk =>
          have hk_lt : k < b.evalLen ρ Lenv := List.mem_range.mp hk
          have hLen' := validLenEnv_updateNum_fresh hLen hfresh.1 k
          have hb_eq : b.evalLen (updateEnv ρ z k) Lenv = b.evalLen ρ Lenv :=
            evalLen_update_above b ρ Lenv z k hfresh.2.1
          have htop : translateSOForm (updateEnv ρ z k) Lenv (.s0 (.lt (.var z) b)) = .top := by
            simp [translateSOForm, translateS0, NumTerm.evalLen, updateEnv, hb_eq, qBool, hk_lt]
          have hφ_eq : translateSOForm (updateEnv ρ z k) Lenv (φ.substNum x (.var z)) =
              translateSOForm (updateEnv ρ x k) Lenv φ := by
            rw [translateSOForm_substNum]
            simp only [NumTerm.evalLen, updateEnv_same]
            refine translateSOForm_congr_num φ _ _ Lenv fun y hy => ?_
            by_cases hyx : y = x
            · subst hyx; simp
            · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hfresh.2.2.1)
              simp [updateEnv, hyx, hyz]
          have hΓ_eq := map_translateSOForm_updateNum_fresh Γ₀ hfresh.2.2.2.1
            (k := k) (ρ := ρ) (Lenv := Lenv)
          have hΔ_eq := map_translateSOForm_updateNum_fresh Δ₀ hfresh.2.2.2.2
            (k := k) (ρ := ρ) (Lenv := Lenv)
          gStarCutTopL (gStarCastL (by simp [List.map_cons, htop, hφ_eq, hΓ_eq])
            (gStarCastR hΔ_eq (compileViProof hr π₀ hΓ' hΔ (updateEnv ρ z k) Lenv hLen')))
  | .bExR (Δ := Δ₀) x b s φ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substNum x s) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΔ)
      let d_sub := compileViProof hr π₀ (allSigmaOrPiB_tail hΓ)
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen
      if hlt : s.evalLen ρ Lenv < b.evalLen ρ Lenv then
        let fs := (List.range (b.evalLen ρ Lenv)).map fun k =>
          translateSOForm (updateEnv ρ x k) Lenv φ
        have hidx : s.evalLen ρ Lenv < fs.length := by simp [fs, hlt]
        have hget : translateSOForm ρ Lenv (φ.substNum x s) = fs[s.evalLen ρ Lenv] := by
          dsimp only [fs]
          rw [List.getElem_map, List.getElem_range]
          exact translateSOForm_substNum x s φ ρ Lenv
        have hlt_top : translateSOForm ρ Lenv (.s0 (.lt s b)) = .top := by
          simp [translateSOForm, translateS0, qBool, hlt]
        let d_inj := gStarQDisjInj fs (s.evalLen ρ Lenv) hidx
          (gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv)) hget) d_sub)
        gStarCastL (by simp [List.map_cons, hlt_top]) (.weakenL .top d_inj)
      else
        have hlt_bot : translateSOForm ρ Lenv (.s0 (.lt s b)) = .bot := by
          simp [translateSOForm, translateS0, qBool, hlt]
        .botL (by simp [List.map_cons, hlt_bot])
  | .exStrR (Δ := Δ₀) Y t φ F hlen π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substStr Y F) = true := by
        rw [isSigmaOrPiB_substStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      have hA : isSigOrPi r (translateSOForm ρ Lenv (φ.substStr Y F)) = true :=
        isSigOrPi_translateSOForm hφ ρ Lenv
      let d_sub := compileViProof hr π₀ hΓ
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen
      let m := F.lenTerm.evalLen ρ Lenv
      let d_blk := gStarExBlockR Y m (strDefBitQ F ρ Lenv)
        (translateSOForm ρ (updateEnv Lenv Y m) φ)
        (lcQ_translateSOForm _ _ _) (fun j _ => isQFree_translateS0 _ _ _)
        (gStarChainR hA d_sub (gStarSubstStrEquiv Y F φ ρ Lenv).1)
      gStarCastR (by dsimp only [List.map, translateSOForm, m]; rw [hlen]) d_blk
  | .exStrRename (Δ := Δ₀) Y Z t φ hL hZφ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      let d_sub := compileViProof hr π₀ hΓ
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen
      have hm : Lenv Z = t.evalLen ρ Lenv := hLen (Z, t) hL
      have htr : translateSOForm ρ Lenv (φ.renameStr Y Z) =
          substFVar (substBlockMap Y (t.evalLen ρ Lenv) fun j => .fvar (strBitVar Z j))
            (translateSOForm ρ (updateEnv Lenv Y (t.evalLen ρ Lenv)) φ) := by
        rw [translateSOForm_renameStr Y Z φ ρ Lenv hZφ, hm]
      gStarExBlockR Y (t.evalLen ρ Lenv) (fun j => .fvar (strBitVar Z j))
        (translateSOForm ρ (updateEnv Lenv Y (t.evalLen ρ Lenv)) φ)
        (lcQ_translateSOForm _ _ _) (fun _ _ => rfl)
        (gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv)) htr) d_sub)
  | .exStrL (Γ := Γ₀) (Δ := Δ₀) Y Z t φ hZL hZt hZΓ hZΔ hZφ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΓ)
      let m := t.evalLen ρ Lenv
      let Lenv' := updateEnv Lenv Z m
      have hLen' := validLenEnv_cons_fresh hLen hZL hZt
      let d_sub := compileViProof hr π₀
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv' hLen'
      have hΓ_eq := map_translateSOForm_updateLen_fresh Γ₀ hZΓ (m := m) (ρ := ρ) (Lenv := Lenv)
      have hΔ_eq := map_translateSOForm_updateLen_fresh Δ₀ hZΔ (m := m) (ρ := ρ) (Lenv := Lenv)
      let d_blk := gStarExBlockL Z m (translateSOForm ρ Lenv' (φ.renameStr Y Z))
        (lcQ_translateSOForm _ _ _)
        (fun k _ γ' hγ' => by
          rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k γ ρ Lenv (hZΓ γ hγ))
        (fun k _ δ' hδ' => by
          rcases List.mem_map.mp hδ' with ⟨δ, hδ, rfl⟩
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k δ ρ Lenv (hZΔ δ hδ))
        (gStarCastL (congrArg (translateSOForm ρ Lenv' (φ.renameStr Y Z) :: ·) hΓ_eq)
          (gStarCastR hΔ_eq d_sub))
      gStarCastL (congrArg (· :: Γ₀.map (translateSOForm ρ Lenv))
        (exBlockQ_translate_renameStr_fresh Y Z t φ ρ Lenv hZφ)) d_blk
  | .allStrL (Γ := Γ₀) Y t φ F hlen π₀ =>
      have hφ : IsSigmaOrPiB r (φ.substStr Y F) = true := by
        rw [isSigmaOrPiB_substStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      have hA : isSigOrPi r (translateSOForm ρ Lenv (φ.substStr Y F)) = true :=
        isSigOrPi_translateSOForm hφ ρ Lenv
      let d_sub := compileViProof hr π₀
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen
      let m := F.lenTerm.evalLen ρ Lenv
      let d_blk := gStarAllBlockL Y m (strDefBitQ F ρ Lenv)
        (translateSOForm ρ (updateEnv Lenv Y m) φ)
        (lcQ_translateSOForm _ _ _) (fun j _ => isQFree_translateS0 _ _ _)
        (gStarChainL hA (gStarSubstStrEquiv Y F φ ρ Lenv).2 d_sub)
      gStarCastL (by dsimp only [List.map, translateSOForm, m]; rw [hlen]) d_blk
  | .allStrRename (Γ := Γ₀) Y Z t φ hL hZφ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      let d_sub := compileViProof hr π₀
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ ρ Lenv hLen
      have hm : Lenv Z = t.evalLen ρ Lenv := hLen (Z, t) hL
      have htr : translateSOForm ρ Lenv (φ.renameStr Y Z) =
          substFVar (substBlockMap Y (t.evalLen ρ Lenv) fun j => .fvar (strBitVar Z j))
            (translateSOForm ρ (updateEnv Lenv Y (t.evalLen ρ Lenv)) φ) := by
        rw [translateSOForm_renameStr Y Z φ ρ Lenv hZφ, hm]
      gStarAllBlockL Y (t.evalLen ρ Lenv) (fun j => .fvar (strBitVar Z j))
        (translateSOForm ρ (updateEnv Lenv Y (t.evalLen ρ Lenv)) φ)
        (lcQ_translateSOForm _ _ _) (fun _ _ => rfl)
        (gStarCastL (congrArg (· :: Γ₀.map (translateSOForm ρ Lenv)) htr) d_sub)
  | .allStrR (Γ := Γ₀) (Δ := Δ₀) Y Z t φ hZL hZt hZΓ hZΔ hZφ π₀ =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΔ)
      let m := t.evalLen ρ Lenv
      let Lenv' := updateEnv Lenv Z m
      have hLen' := validLenEnv_cons_fresh hLen hZL hZt
      let d_sub := compileViProof hr π₀ hΓ
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)) ρ Lenv' hLen'
      have hΓ_eq := map_translateSOForm_updateLen_fresh Γ₀ hZΓ (m := m) (ρ := ρ) (Lenv := Lenv)
      have hΔ_eq := map_translateSOForm_updateLen_fresh Δ₀ hZΔ (m := m) (ρ := ρ) (Lenv := Lenv)
      let d_blk := gStarAllBlockR Z m (translateSOForm ρ Lenv' (φ.renameStr Y Z))
        (lcQ_translateSOForm _ _ _)
        (fun k _ γ' hγ' => by
          rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k γ ρ Lenv (hZΓ γ hγ))
        (fun k _ δ' hδ' => by
          rcases List.mem_map.mp hδ' with ⟨δ, hδ, rfl⟩
          exact usesVarQ_translateSOForm_of_hasFreeStrVar_false Z k δ ρ Lenv (hZΔ δ hδ))
        (gStarCastL hΓ_eq
          (gStarCastR (congrArg (translateSOForm ρ Lenv' (φ.renameStr Y Z) :: ·) hΔ_eq) d_sub))
      gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv))
        (allBlockQ_translate_renameStr_fresh Y Z t φ ρ Lenv hZφ)) d_blk
  | .comp Y t ψ x hx hYt hYψ =>
      gStarMonoRank (Nat.zero_le r) (gStarCompAxiom Y t ψ x hx hYt hYψ ρ Lenv)
  | ViProof.cut φ hcut p1 p2 =>
      have hφ : IsSigmaOrPiB r φ = true := isSigmaOrPiB_mono hr hcut
      gStarSigOrPiCut (translateSOForm ρ Lenv φ) (isSigOrPi_translateSOForm hφ ρ Lenv)
        (compileViProof hr p1 hΓ (allSigmaOrPiB_cons_mpr hφ hΔ) ρ Lenv hLen)
        (compileViProof hr p2 (allSigmaOrPiB_cons_mpr hφ hΓ) hΔ ρ Lenv hLen)
  | .ind (Γ := Γ₀) (Δ := Δ₀) x t φ hφrank _ _ hfresh πBase πStep =>
      have hφ_sig : IsSigmaB r φ = true :=
        isSigmaB_mono (Nat.le_trans (Nat.le_max_right 1 i) hr) φ hφrank
      have hφ_sp : IsSigmaOrPiB r φ = true := by
        simp only [IsSigmaOrPiB, Bool.or_eq_true]; exact Or.inl hφ_sig
      let m := t.evalLen ρ Lenv
      let Φ : Nat → QForm := fun k => translateSOForm (updateEnv ρ x k) Lenv φ
      have hSig : ∀ k ≤ m, IsSigmaQ r (Φ k) = true := fun k _ =>
        isSigmaQ_translateSOForm hφ_sig (updateEnv ρ x k) Lenv
      have h0 : translateSOForm ρ Lenv (φ.substNum x .zero) = Φ 0 :=
        translateSOForm_substNum x .zero φ ρ Lenv
      have hm : Φ m = translateSOForm ρ Lenv (φ.substNum x t) :=
        (translateSOForm_substNum x t φ ρ Lenv).symm
      let dBase := gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv)) h0)
        (compileViProof hr πBase hΓ
          (allSigmaOrPiB_cons_mpr (by rw [isSigmaOrPiB_substNum]; exact hφ_sp)
            (allSigmaOrPiB_tail hΔ)) ρ Lenv hLen)
      let dStep : ∀ k < m, GStarProof r (Φ k :: Γ₀.map (translateSOForm ρ Lenv))
          (Φ (k + 1) :: Δ₀.map (translateSOForm ρ Lenv)) := fun k hk =>
        have hLen' := validLenEnv_updateNum_fresh hLen hfresh.1 k
        have ht_eq : t.evalLen (updateEnv ρ x k) Lenv = m :=
          evalLen_update_above t ρ Lenv x k hfresh.2.1
        have htop : translateSOForm (updateEnv ρ x k) Lenv (.s0 (.lt (.var x) t)) = .top := by
          simp [translateSOForm, translateS0, NumTerm.evalLen, updateEnv, ht_eq, qBool, hk]
        have hΓ_eq := map_translateSOForm_updateNum_fresh Γ₀ hfresh.2.2.1
          (k := k) (ρ := ρ) (Lenv := Lenv)
        have hΔ_eq := map_translateSOForm_updateNum_fresh Δ₀ hfresh.2.2.2
          (k := k) (ρ := ρ) (Lenv := Lenv)
        have hsucc : translateSOForm (updateEnv ρ x k) Lenv
            (φ.substNum x (.add (.var x) .one)) = Φ (k + 1) := by
          rw [translateSOForm_substNum]
          simp [NumTerm.evalLen, updateEnv, SecondOrderPSpaceExpArith.updateEnv_idem, Φ]
        let raw := compileViProof hr πStep
          (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_cons_mpr hφ_sp hΓ))
          (allSigmaOrPiB_cons_mpr (by rw [isSigmaOrPiB_substNum]; exact hφ_sp)
            (allSigmaOrPiB_tail hΔ))
          (updateEnv ρ x k) Lenv hLen'
        gStarCutTopL
          (gStarCastL (by simp [List.map_cons, htop, hΓ_eq]; rfl)
            (gStarCastR (by simp [List.map_cons, hsucc, hΔ_eq]) raw))
      gStarCastR (congrArg (· :: Δ₀.map (translateSOForm ρ Lenv)) hm)
        (gStarCutChain Φ m hSig dBase dStep)

/-- Context-aware polynomial upper bound over compatible `(ρ, Lenv)` satisfying `ValidLenEnv L`. -/
def PolyDomOn (L : List (Nat × NumTerm))
    (f : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat) : Prop :=
  ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat) (hLen : ValidLenEnv L ρ Lenv) (B : Nat),
    2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) → f ρ Lenv hLen ≤ C * B ^ E

private theorem polyDomOn_of_polyDom (L : List (Nat × NumTerm))
    {g : (Nat → Nat) → (Nat → Nat) → Nat} (hg : PolyDom g) :
    PolyDomOn L (fun ρ Lenv _ => g ρ Lenv) := by
  obtain ⟨C, E, hC, hb⟩ := hg
  exact ⟨C, E, hC, fun ρ Lenv _ B hB hρ hL => hb ρ Lenv B hB hρ hL⟩

private theorem polyDomOn_const (L : List (Nat × NumTerm)) (K : Nat) :
    PolyDomOn L (fun _ _ _ => K) :=
  polyDomOn_of_polyDom L (polyDom_const K)

private theorem polyDomOn_mono {L : List (Nat × NumTerm)}
    {f g : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    (hf : PolyDomOn L f) (hle : ∀ ρ Lenv hLen, g ρ Lenv hLen ≤ f ρ Lenv hLen) :
    PolyDomOn L g := by
  obtain ⟨C, E, hC, hb⟩ := hf
  exact ⟨C, E, hC, fun ρ Lenv hLen B hB hρ hL =>
    Nat.le_trans (hle ρ Lenv hLen) (hb ρ Lenv hLen B hB hρ hL)⟩

private theorem polyDomOn_add {L : List (Nat × NumTerm)}
    {f g : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    (hf : PolyDomOn L f) (hg : PolyDomOn L g) :
    PolyDomOn L (fun ρ Lenv hLen => f ρ Lenv hLen + g ρ Lenv hLen) := by
  obtain ⟨C₁, E₁, _, h1⟩ := hf
  obtain ⟨C₂, E₂, _, h2⟩ := hg
  refine ⟨C₁ + C₂, max E₁ E₂, by omega, fun ρ Lenv hLen B hB hρ hL => ?_⟩
  have a1 := Nat.le_trans (h1 ρ Lenv hLen B hB hρ hL)
    (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
  have a2 := Nat.le_trans (h2 ρ Lenv hLen B hB hρ hL)
    (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
  dsimp only
  rw [Nat.add_mul]; omega

private theorem polyDomOn_mul {L : List (Nat × NumTerm)}
    {f g : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    (hf : PolyDomOn L f) (hg : PolyDomOn L g) :
    PolyDomOn L (fun ρ Lenv hLen => f ρ Lenv hLen * g ρ Lenv hLen) := by
  obtain ⟨C₁, E₁, hC₁, h1⟩ := hf
  obtain ⟨C₂, E₂, hC₂, h2⟩ := hg
  refine ⟨C₁ * C₂, E₁ + E₂, Nat.mul_le_mul hC₁ hC₂, fun ρ Lenv hLen B hB hρ hL => ?_⟩
  have hm := Nat.mul_le_mul (h1 ρ Lenv hLen B hB hρ hL) (h2 ρ Lenv hLen B hB hρ hL)
  have heq : (C₁ * B ^ E₁) * (C₂ * B ^ E₂) = (C₁ * C₂) * B ^ (E₁ + E₂) := by
    rw [Nat.pow_add]; ring
  rwa [heq] at hm

private theorem polyDomOn_weakLen (p : Nat × NumTerm) {L : List (Nat × NumTerm)}
    {f : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    (hf : PolyDomOn L f) :
    PolyDomOn (p :: L) (fun ρ Lenv hLen => f ρ Lenv (validLenEnv_tail hLen)) := by
  obtain ⟨C, E, hC, hb⟩ := hf
  exact ⟨C, E, hC, fun ρ Lenv hLen B hB hρ hL => hb ρ Lenv (validLenEnv_tail hLen) B hB hρ hL⟩

private theorem polyDomOn_cons_len {L : List (Nat × NumTerm)} (Z : Nat) (t : NumTerm)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false) (hZt : t.hasStrVar Z = false)
    {f : (ρ Lenv : Nat → Nat) → ValidLenEnv ((Z, t) :: L) ρ Lenv → Nat}
    (hf : PolyDomOn ((Z, t) :: L) f) :
    PolyDomOn L (fun ρ Lenv hLen =>
      f ρ (updateEnv Lenv Z (t.evalLen ρ Lenv)) (validLenEnv_cons_fresh hLen hZL hZt)) := by
  obtain ⟨C, E, hC, hb⟩ := hf
  let et := max 1 t.polyExp
  refine ⟨C, et * E, hC, fun ρ Lenv hLen B hB hρ hL => ?_⟩
  have hte : t.evalLen ρ Lenv ≤ B ^ et :=
    Nat.le_trans (numTerm_evalLen_poly_bound t ρ Lenv B hB hρ hL)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 t.polyExp))
  have hB' : 2 ≤ B ^ et := Nat.le_trans hB (Nat.le_self_pow (by omega : et ≠ 0) B)
  have hρ' : ∀ y, ρ y ≤ B ^ et := fun y =>
    Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : et ≠ 0) B)
  have hL' : ∀ X, updateEnv Lenv Z (t.evalLen ρ Lenv) X ≤ B ^ et := fun X => by
    by_cases hXZ : X = Z
    · subst hXZ; simp only [updateEnv_same]; exact hte
    · simp only [updateEnv_ne _ _ hXZ]
      exact Nat.le_trans (hL X) (Nat.le_self_pow (by omega : et ≠ 0) B)
  have res := hb ρ _ (validLenEnv_cons_fresh hLen hZL hZt) (B ^ et) hB' hρ' hL'
  rwa [← Nat.pow_mul] at res

private theorem polyDomOn_updateNum_bound {L : List (Nat × NumTerm)} (z : Nat) (b : NumTerm)
    (hzL : ∀ p ∈ L, p.2.maxVar < z)
    {f : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    (hf : PolyDomOn L f) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat) (hLen : ValidLenEnv L ρ Lenv) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) →
      ∀ k ≤ b.evalLen ρ Lenv,
        f (updateEnv ρ z k) Lenv (validLenEnv_updateNum_fresh hLen hzL k) ≤ C * B ^ E := by
  obtain ⟨C, E, hC, hb⟩ := hf
  let eb := max 1 b.polyExp
  refine ⟨C, eb * E, hC, fun ρ Lenv hLen B hB hρ hL k hk => ?_⟩
  have hbe : b.evalLen ρ Lenv ≤ B ^ eb :=
    Nat.le_trans (numTerm_evalLen_poly_bound b ρ Lenv B hB hρ hL)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  have hB' : 2 ≤ B ^ eb := Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have hρ' : ∀ y, updateEnv ρ z k y ≤ B ^ eb := fun y => by
    by_cases hyz : y = z
    · subst hyz; simp only [updateEnv_same]; exact Nat.le_trans hk hbe
    · simp only [updateEnv_ne _ _ hyz]
      exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have hL' : ∀ X, Lenv X ≤ B ^ eb := fun X =>
    Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have res := hb (updateEnv ρ z k) Lenv (validLenEnv_updateNum_fresh hLen hzL k)
    (B ^ eb) hB' hρ' hL'
  rwa [← Nat.pow_mul] at res

private theorem polyDomOn_rangeMap_aux {L : List (Nat × NumTerm)} (z : Nat) (b : NumTerm)
    (hzL : ∀ p ∈ L, p.2.maxVar < z)
    {stepSz outSz : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    {listSz seqSz : (Nat → Nat) → (Nat → Nat) → Nat}
    (hpStep : PolyDomOn L stepSz) (hpList : PolyDom listSz) (hpSeq : PolyDom seqSz)
    (hBound : ∀ (ρ Lenv : Nat → Nat) (hLen : ValidLenEnv L ρ Lenv) (M : Nat),
      (∀ k < b.evalLen ρ Lenv,
        stepSz (updateEnv ρ z k) Lenv (validLenEnv_updateNum_fresh hLen hzL k) ≤ M) →
      outSz ρ Lenv hLen ≤ (b.evalLen ρ Lenv + 1) * (M + 4 * listSz ρ Lenv + 4 * seqSz ρ Lenv + 16)) :
    PolyDomOn L outSz := by
  obtain ⟨CS, ES, _, hbS⟩ := polyDomOn_updateNum_bound z b hzL hpStep
  obtain ⟨CL, EL, _, hCL⟩ := hpList
  obtain ⟨CQ, EQ, _, hCQ⟩ := hpSeq
  obtain ⟨Cm, Em, _, hCm⟩ := polyDom_add (polyDom_evalLen b) (polyDom_const 1)
  let E := max ES (max EL EQ)
  refine ⟨Cm * (CS + 4 * CL + 4 * CQ + 16), Em + E, by nlinarith,
    fun ρ Lenv hLen B hB hρ hL => ?_⟩
  have h1 := hBound ρ Lenv hLen (CS * B ^ ES)
    fun k hk => hbS ρ Lenv hLen B hB hρ hL k (Nat.le_of_lt hk)
  have eS : B ^ ES ≤ B ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eL : B ^ EL ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left EL EQ) (Nat.le_max_right _ _))
  have eQ : B ^ EQ ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right EL EQ) (Nat.le_max_right _ _))
  have hpE : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have sL := Nat.le_trans (hCL ρ Lenv B hB hρ hL) (Nat.mul_le_mul_left CL eL)
  have sQ := Nat.le_trans (hCQ ρ Lenv B hB hρ hL) (Nat.mul_le_mul_left CQ eQ)
  have sS := Nat.mul_le_mul_left CS eS
  have sm := hCm ρ Lenv B hB hρ hL
  dsimp only at sm
  have hinner : CS * B ^ ES + 4 * listSz ρ Lenv + 4 * seqSz ρ Lenv + 16 ≤
      (CS + 4 * CL + 4 * CQ + 16) * B ^ E := by nlinarith
  have hprod := Nat.mul_le_mul sm hinner
  have hpow : (Cm * B ^ Em) * ((CS + 4 * CL + 4 * CQ + 16) * B ^ E) =
      (Cm * (CS + 4 * CL + 4 * CQ + 16)) * B ^ (Em + E) := by rw [Nat.pow_add]; ring
  rw [hpow] at hprod; omega

private theorem polyDomOn_ind_aux {L : List (Nat × NumTerm)} (x : Nat) (t : NumTerm)
    (hxL : ∀ p ∈ L, p.2.maxVar < x)
    {baseSz stepSz outSz : (ρ Lenv : Nat → Nat) → ValidLenEnv L ρ Lenv → Nat}
    {formSz seqSz : (Nat → Nat) → (Nat → Nat) → Nat}
    (hpBase : PolyDomOn L baseSz) (hpStep : PolyDomOn L stepSz)
    (hpForm : PolyDom formSz) (hpSeq : PolyDom seqSz)
    (hBound : ∀ (ρ Lenv : Nat → Nat) (hLen : ValidLenEnv L ρ Lenv) (BS MF : Nat),
      (∀ k < t.evalLen ρ Lenv,
        stepSz (updateEnv ρ x k) Lenv (validLenEnv_updateNum_fresh hLen hxL k) ≤ BS) →
      (∀ k ≤ t.evalLen ρ Lenv, formSz (updateEnv ρ x k) Lenv ≤ MF) →
      outSz ρ Lenv hLen ≤
        baseSz ρ Lenv hLen + t.evalLen ρ Lenv * (BS + 6 * seqSz ρ Lenv + 10 * MF + 10)) :
    PolyDomOn L outSz := by
  obtain ⟨CS, ES, _, hbS⟩ := polyDomOn_updateNum_bound x t hxL hpStep
  obtain ⟨CF, EF, _, hbF⟩ := polyDom_updateNum_bound x t hpForm
  obtain ⟨CB, EB, _, hCB⟩ := hpBase
  obtain ⟨CQ, EQ, _, hCQ⟩ := hpSeq
  obtain ⟨Ct, Et, _, hCt⟩ := polyDom_evalLen t
  let E := max ES (max EF EQ)
  refine ⟨CB + Ct * (CS + 6 * CQ + 10 * CF + 10), max EB (Et + E), by omega,
    fun ρ Lenv hLen B hB hρ hL => ?_⟩
  have h1 := hBound ρ Lenv hLen (CS * B ^ ES) (CF * B ^ EF)
    (fun k hk => hbS ρ Lenv hLen B hB hρ hL k (Nat.le_of_lt hk))
    (fun k hk => hbF ρ Lenv B hB hρ hL k hk)
  have eS : B ^ ES ≤ B ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eF : B ^ EF ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left EF EQ) (Nat.le_max_right _ _))
  have eQ : B ^ EQ ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right EF EQ) (Nat.le_max_right _ _))
  have hpE : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have sQ := Nat.le_trans (hCQ ρ Lenv B hB hρ hL) (Nat.mul_le_mul_left CQ eQ)
  have sS := Nat.mul_le_mul_left CS eS
  have sF := Nat.mul_le_mul_left CF eF
  have st := hCt ρ Lenv B hB hρ hL
  dsimp only at st
  have sb := Nat.le_trans (hCB ρ Lenv hLen B hB hρ hL)
    (Nat.mul_le_mul_left CB (Nat.pow_le_pow_right (by omega) (Nat.le_max_left EB (Et + E))))
  have hinner : CS * B ^ ES + 6 * seqSz ρ Lenv + 10 * (CF * B ^ EF) + 10 ≤
      (CS + 6 * CQ + 10 * CF + 10) * B ^ E := by nlinarith
  have hprod := Nat.mul_le_mul st hinner
  have hpow : (Ct * B ^ Et) * ((CS + 6 * CQ + 10 * CF + 10) * B ^ E) =
      (Ct * (CS + 6 * CQ + 10 * CF + 10)) * B ^ (Et + E) := by rw [Nat.pow_add]; ring
  rw [hpow] at hprod
  have hprod' := Nat.le_trans hprod (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right EB (Et + E))))
  rw [Nat.add_mul]; omega

private theorem qSize_substFVar_le (M : Nat) (σ : Nat → QForm) :
    ∀ (φ : QForm), (∀ u, usesVarQ u φ = true → qSize (σ u) ≤ M + 1) →
      qSize (substFVar σ φ) ≤ qSize φ * (M + 1)
  | .bot, _ | .top, _ | .bvar _, _ => by simp [substFVar, qSize]
  | .fvar u, h => by simpa [substFVar, qSize] using h u (by simp [usesVarQ])
  | .neg φ, h => by
      have ih := qSize_substFVar_le M σ φ h
      dsimp only [substFVar, qSize]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      have ih1 := qSize_substFVar_le M σ φ fun u hu => h u (by simp [usesVarQ, hu])
      have ih2 := qSize_substFVar_le M σ ψ fun u hu => h u (by simp [usesVarQ, hu])
      dsimp only [substFVar, qSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .ex φ, h | .all φ, h => by
      have ih := qSize_substFVar_le M σ φ h
      dsimp only [substFVar, qSize]; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Polynomial `gStarSize` bound for `compileViProof` across all levels `i : Nat` (`max 1 i ≤ r`). -/
theorem compileViProof_poly_size {i r : Nat} (hr : max 1 i ≤ r)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : ViProof i L Γ Δ)
    (hΓ : AllSigmaOrPiB r Γ = true) (hΔ : AllSigmaOrPiB r Δ = true) :
    PolyDomOn L (fun ρ Lenv hLen => gStarSize (compileViProof hr π hΓ hΔ ρ Lenv hLen)) := by
  induction π with
  | @ofV0 L₀ Γ₀ Δ₀ π₀ =>
      refine polyDomOn_mono (polyDomOn_of_polyDom L₀ (compileV0Proof_poly_size π₀))
        fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castL, gStarSize_castR, gStar_mono_rank]
  | @ofV0Ext L₀ Γ₀ Δ₀ π₀ =>
      refine polyDomOn_mono (polyDomOn_of_polyDom L₀ (compileV0ExtProof_poly_size π₀))
        fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castL, gStarSize_castR, gStar_mono_rank]
  | @ax L₀ φ =>
      exact polyDomOn_mono (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO [φ] [φ]))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @lenAx L₀ Γ₀ Δ₀ X t _ =>
      exact polyDomOn_mono
        (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (.s0 (.eq (.len X) t) :: Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @weakLen L₀ Γ₀ Δ₀ p _ ih =>
      exact polyDomOn_weakLen p (ih hΓ hΔ)
  | @weakL L₀ Γ₀ Δ₀ φ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih (allSigmaOrPiB_tail hΓ) hΔ)
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (φ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @weakR L₀ Γ₀ Δ₀ φ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih hΓ (allSigmaOrPiB_tail hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (φ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @contrL L₀ Γ₀ Δ₀ φ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih (allSigmaOrPiB_cons_mpr (allSigmaOrPiB_head hΓ) hΓ) hΔ)
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (φ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @contrR L₀ Γ₀ Δ₀ φ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih hΓ (allSigmaOrPiB_cons_mpr (allSigmaOrPiB_head hΔ) hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (φ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @exchL L₀ Γ₁ Γ₂ Δ₀ φ ψ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih (allSigmaOrPiB_swap hΓ) hΔ)
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (Γ₁ ++ ψ :: φ :: Γ₂) Δ₀)))
        fun ρ Lenv _ => by
          dsimp only [compileViProof]
          rw [gStarSize_castL]; dsimp only [gStarSize]; rw [gStarSize_castL]
          simp only [seqSize, List.map_append, List.map_cons, qListSize_append, qListSize]
          omega
  | @exchR L₀ Γ₀ Δ₁ Δ₂ φ ψ _ ih =>
      exact polyDomOn_mono
        (polyDomOn_add (ih hΓ (allSigmaOrPiB_swap hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (Δ₁ ++ ψ :: φ :: Δ₂))))
        fun ρ Lenv _ => by
          dsimp only [compileViProof]
          rw [gStarSize_castR]; dsimp only [gStarSize]; rw [gStarSize_castR]
          simp only [seqSize, List.map_append, List.map_cons, qListSize_append, qListSize]
          omega
  | @s0LiftL L₀ Γ₀ Δ₀ _ _ hl _ ih =>
      exact polyDomOn_mono
        (ih (allSigmaOrPiB_cons_mpr (hl.isSigmaOrPiB r) (allSigmaOrPiB_tail hΓ)) hΔ)
        fun _ _ _ => by dsimp only [compileViProof]; rw [gStarSize_castL]
  | @s0UnliftL L₀ Γ₀ Δ₀ _ _ _ _ ih =>
      exact polyDomOn_mono
        (ih (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΓ)) hΔ)
        fun _ _ _ => by dsimp only [compileViProof]; rw [gStarSize_castL]
  | @s0LiftR L₀ Γ₀ Δ₀ _ _ hl _ ih =>
      exact polyDomOn_mono
        (ih hΓ (allSigmaOrPiB_cons_mpr (hl.isSigmaOrPiB r) (allSigmaOrPiB_tail hΔ)))
        fun _ _ _ => by dsimp only [compileViProof]; rw [gStarSize_castR]
  | @s0UnliftR L₀ Γ₀ Δ₀ _ _ _ _ ih =>
      exact polyDomOn_mono
        (ih hΓ (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΔ)))
        fun _ _ _ => by dsimp only [compileViProof]; rw [gStarSize_castR]
  | @negL L₀ Γ₀ Δ₀ φ _ ih =>
      have hφ : IsSigmaOrPiB r φ = true := by
        have h0 := allSigmaOrPiB_head hΓ; rwa [isSigmaOrPiB_neg] at h0
      exact polyDomOn_mono
        (polyDomOn_add (ih (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons_mpr hφ hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (.neg φ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @negR L₀ Γ₀ Δ₀ φ _ ih =>
      have hφ : IsSigmaOrPiB r φ = true := by
        have h0 := allSigmaOrPiB_head hΔ; rwa [isSigmaOrPiB_neg] at h0
      exact polyDomOn_mono
        (polyDomOn_add (ih (allSigmaOrPiB_cons_mpr hφ hΓ) (allSigmaOrPiB_tail hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (.neg φ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @andL L₀ Γ₀ Δ₀ φ ψ _ ih =>
      have hp := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΓ)
      exact polyDomOn_mono
        (polyDomOn_add
          (ih (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ))) hΔ)
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (.and φ ψ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @andR L₀ Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      have hp := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΔ)
      exact polyDomOn_mono
        (polyDomOn_add
          (polyDomOn_add
            (ih1 hΓ (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_tail hΔ)))
            (ih2 hΓ (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ))))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (.and φ ψ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @orL L₀ Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      have hp := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΓ)
      exact polyDomOn_mono
        (polyDomOn_add
          (polyDomOn_add
            (ih1 (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_tail hΓ)) hΔ)
            (ih2 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ)) hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (.or φ ψ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @orR L₀ Γ₀ Δ₀ φ ψ _ ih =>
      have hp := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΔ)
      exact polyDomOn_mono
        (polyDomOn_add
          (ih hΓ (allSigmaOrPiB_cons_mpr hp.1 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ))))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (.or φ ψ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @impL L₀ Γ₀ Δ₀ φ ψ _ _ ih1 ih2 =>
      have hp := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΓ)
      exact polyDomOn_mono
        (polyDomOn_add
          (polyDomOn_add
            (ih1 (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons_mpr hp.1 hΔ))
            (ih2 (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΓ)) hΔ))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO (.imp φ ψ :: Γ₀) Δ₀)))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @impR L₀ Γ₀ Δ₀ φ ψ _ ih =>
      have hp := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΔ)
      exact polyDomOn_mono
        (polyDomOn_add
          (ih (allSigmaOrPiB_cons_mpr hp.1 hΓ)
            (allSigmaOrPiB_cons_mpr hp.2 (allSigmaOrPiB_tail hΔ)))
          (polyDomOn_of_polyDom L₀ (polyDom_seqSizeSO Γ₀ (.imp φ ψ :: Δ₀))))
        fun _ _ _ => by dsimp only [compileViProof, gStarSize]; omega
  | @bAllL L₀ Γ₀ Δ₀ x b s φ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substNum x s) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head (allSigmaOrPiB_tail hΓ))
      have pSub := ih (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail (allSigmaOrPiB_tail hΓ))) hΔ
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3)
              (polyDom_seqSizeSO (.s0 (.lt s b) :: .bAll x b φ :: Γ₀) Δ₀))
            (polyDom_const 8)))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQConjProj_size _ _ _ _) _) ?_
        rw [gStarSize_castL, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ Lenv)).map fun k =>
            translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bAll x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qConj]; omega
        simp only [List.map_cons, translateSOForm, translateS0, qSize_qBool,
          seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateSOForm, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | @bAllR L₀ Γ₀ Δ₀ x z b φ _ _ hfresh _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substNum x (.var z)) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head hΔ)
      have hΓ' : AllSigmaOrPiB r (.s0 (.lt (.var z) b) :: Γ₀) = true :=
        allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) hΓ
      have hΔ' : AllSigmaOrPiB r (φ.substNum x (.var z) :: Δ₀) = true :=
        allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)
      refine polyDomOn_rangeMap_aux z b hfresh.1 (ih hΓ' hΔ')
        (polyDom_qSizeSO (.bAll x b φ)) (polyDom_seqSizeSO Γ₀ Δ₀)
        fun ρ Lenv _ M hM => ?_
      dsimp only [compileViProof]
      let stepB := M + 2 * qSize (translateSOForm ρ Lenv (.bAll x b φ)) +
        2 * seqSize (Γ₀.map (translateSOForm ρ Lenv)) (Δ₀.map (translateSOForm ρ Lenv)) + 4
      refine Nat.le_trans (gStarConjRMap_size (List.range (b.evalLen ρ Lenv)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ Lenv := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateSOForm (updateEnv ρ x k) Lenv φ ∈
            (List.range (b.evalLen ρ Lenv)).map
              (fun j => translateSOForm (updateEnv ρ x j) Lenv φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bAll x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qConj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ Lenv)).map fun k =>
            translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bAll x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qConj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExL L₀ Γ₀ Δ₀ x z b φ _ _ hfresh _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substNum x (.var z)) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΓ)
      have hΓ' : AllSigmaOrPiB r (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ₀) = true :=
        allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB])
          (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ))
      refine polyDomOn_rangeMap_aux z b hfresh.1 (ih hΓ' hΔ)
        (polyDom_qSizeSO (.bEx x b φ)) (polyDom_seqSizeSO Γ₀ Δ₀)
        fun ρ Lenv _ M hM => ?_
      dsimp only [compileViProof]
      let stepB := M + 2 * qSize (translateSOForm ρ Lenv (.bEx x b φ)) +
        2 * seqSize (Γ₀.map (translateSOForm ρ Lenv)) (Δ₀.map (translateSOForm ρ Lenv)) + 4
      refine Nat.le_trans (gStarDisjLMap_size (List.range (b.evalLen ρ Lenv)) _ stepB _ ?_) ?_
      · intro k hk
        have hk_lt : k < b.evalLen ρ Lenv := List.mem_range.mp hk
        refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hm := hM k hk_lt
        have hmem : translateSOForm (updateEnv ρ x k) Lenv φ ∈
            (List.range (b.evalLen ρ Lenv)).map
              (fun j => translateSOForm (updateEnv ρ x j) Lenv φ) :=
          List.mem_map_of_mem (List.mem_range.mpr hk_lt)
        have hφ_le : qSize (translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bEx x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qDisj]
          have hq := qSize_mem_qListSize hmem; omega
        dsimp only [stepB]
        simp only [seqSize, qListSize] at hφ_le ⊢; omega
      · simp only [List.length_range]
        have hql : qListSize ((List.range (b.evalLen ρ Lenv)).map fun k =>
            translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bEx x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qDisj]; omega
        dsimp only [stepB]
        exact Nat.mul_le_mul_left _ (by omega)
  | @bExR L₀ Γ₀ Δ₀ x b s φ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substNum x s) = true := by
        rw [isSigmaOrPiB_substNum]
        exact isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΔ)
      have pSub := ih (allSigmaOrPiB_tail hΓ)
        (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ))
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul
          (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_evalLen b) (polyDom_const 2)))
          (polyDom_add
            (polyDom_mul (polyDom_const 3)
              (polyDom_seqSizeSO (.s0 (.lt s b) :: Γ₀) (.bEx x b φ :: Δ₀)))
            (polyDom_const 8)))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      split_ifs with hlt
      · rw [gStarSize_castL]
        dsimp only [gStarSize]
        refine Nat.le_trans (Nat.add_le_add_left (gStarQDisjInj_size _ _ _ _) _) ?_
        rw [gStarSize_castR, List.length_map, List.length_range]
        have hq : qListSize ((List.range (b.evalLen ρ Lenv)).map fun k =>
            translateSOForm (updateEnv ρ x k) Lenv φ) ≤
            qSize (translateSOForm ρ Lenv (.bEx x b φ)) := by
          dsimp only [translateSOForm]; rw [qSize_qDisj]; omega
        simp only [List.map_cons, translateSOForm, translateS0, qSize_qBool,
          seqSize, qListSize, qSize] at hq ⊢
        nlinarith
      · dsimp only [gStarSize, List.map, translateSOForm, translateS0, seqSize, qListSize]
        rw [qSize_qBool]; nlinarith
  | @exStrR L₀ Γ₀ Δ₀ Y t φ F hlen _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substStr Y F) = true := by
        rw [isSigmaOrPiB_substStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      have pSub := ih hΓ (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ))
      have pEq := polyDomOn_of_polyDom L₀ (gStarSubstStrEquiv_poly_size Y F φ).1
      let K := 24 * (Γ₀.length + Δ₀.length + 6) ^ 2
      have pA := polyDom_qSizeSO (φ.substStr Y F)
      have pBody := polyDom_updateLen Y F.lenTerm (polyDom_qSizeSO φ)
      have pM := polyDom_maxStrDefBitSize F
      have pA' : PolyDom (fun ρ Lenv =>
          qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ Lenv) (strDefBitQ F ρ Lenv))
            (translateSOForm ρ (updateEnv Lenv Y (F.lenTerm.evalLen ρ Lenv)) φ))) :=
        polyDom_mono (polyDom_mul pBody (polyDom_add pM (polyDom_const 1)))
          fun ρ Lenv => qSize_substFVar_le (maxStrDefBitSize F ρ Lenv) _ _
            fun u _ => Nat.le_succ_of_le (qSize_substBlockMap_strDef_le Y F ρ Lenv u)
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pm := polyDom_evalLen F.lenTerm
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_add
          (polyDom_mul (polyDom_const K)
            (polyDom_add (polyDom_add pA pA') (polyDom_add pSeq (polyDom_const 4))))
          (polyDom_mul pm
            (polyDom_add (polyDom_mul pBody (polyDom_add pM (polyDom_const 2)))
              (polyDom_add pm (polyDom_add pSeq (polyDom_const 2))))))
      refine polyDomOn_mono (polyDomOn_add (polyDomOn_add pSub pEq) pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castR]
      refine Nat.le_trans (gStarExBlockR_size _ _ _ _ (maxStrDefBitSize F ρ Lenv)
        (fun j hj => by
          have := qSize_substBlockMap_strDef_le Y F ρ Lenv (strBitVar Y j)
          rwa [substBlockMap_same Y _ _ j hj] at this)
        _ _ _) ?_
      refine Nat.le_trans (Nat.add_le_add_right (gStarChainR_size _ _ _) _) ?_
      simp only [List.length_map]
      exact Nat.le_of_eq (by dsimp only [K]; ring)
  | @exStrRename L₀ Γ₀ Δ₀ Y Z t φ _ hZφ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      have pSub := ih hΓ (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ))
      have pm := polyDom_evalLen t
      have pBody := polyDom_updateLen Y t (polyDom_qSizeSO φ)
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul pm
          (polyDom_add (polyDom_mul (polyDom_const 3) pBody)
            (polyDom_add pm (polyDom_add pSeq (polyDom_const 2)))))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      refine Nat.le_trans (gStarExBlockR_size _ _ _ _ 1 (fun _ _ => by simp [qSize]) _ _ _) ?_
      rw [gStarSize_castR]
      exact Nat.le_of_eq (by ring)
  | @exStrL L₀ Γ₀ Δ₀ Y Z t φ hZL hZt hZΓ hZΔ hZφ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΓ)
      have pSub := polyDomOn_cons_len Z t hZL hZt
        (ih (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ)
      have pm := polyDom_evalLen t
      have pBody := polyDom_updateLen Z t (polyDom_qSizeSO (φ.renameStr Y Z))
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul pm
          (polyDom_add pBody (polyDom_add pm (polyDom_add pSeq (polyDom_const 2)))))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castL]
      refine Nat.le_trans (gStarExBlockL_size _ _ _ _ _ _ _) ?_
      rw [gStarSize_castL, gStarSize_castR]
      exact Nat.le_of_eq (by ring)
  | @allStrL L₀ Γ₀ Δ₀ Y t φ F hlen _ ih =>
      have hφ : IsSigmaOrPiB r (φ.substStr Y F) = true := by
        rw [isSigmaOrPiB_substStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      have pSub := ih (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ
      have pEq := polyDomOn_of_polyDom L₀ (gStarSubstStrEquiv_poly_size Y F φ).2
      let K := 24 * (Γ₀.length + Δ₀.length + 6) ^ 2
      have pA := polyDom_qSizeSO (φ.substStr Y F)
      have pBody := polyDom_updateLen Y F.lenTerm (polyDom_qSizeSO φ)
      have pM := polyDom_maxStrDefBitSize F
      have pA' : PolyDom (fun ρ Lenv =>
          qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ Lenv) (strDefBitQ F ρ Lenv))
            (translateSOForm ρ (updateEnv Lenv Y (F.lenTerm.evalLen ρ Lenv)) φ))) :=
        polyDom_mono (polyDom_mul pBody (polyDom_add pM (polyDom_const 1)))
          fun ρ Lenv => qSize_substFVar_le (maxStrDefBitSize F ρ Lenv) _ _
            fun u _ => Nat.le_succ_of_le (qSize_substBlockMap_strDef_le Y F ρ Lenv u)
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pm := polyDom_evalLen F.lenTerm
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_add
          (polyDom_mul (polyDom_const K)
            (polyDom_add (polyDom_add pA pA') (polyDom_add pSeq (polyDom_const 4))))
          (polyDom_mul pm
            (polyDom_add (polyDom_mul pBody (polyDom_add pM (polyDom_const 2)))
              (polyDom_add pm (polyDom_add pSeq (polyDom_const 2))))))
      refine polyDomOn_mono (polyDomOn_add (polyDomOn_add pEq pSub) pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castL]
      refine Nat.le_trans (gStarAllBlockL_size _ _ _ _ (maxStrDefBitSize F ρ Lenv)
        (fun j hj => by
          have := qSize_substBlockMap_strDef_le Y F ρ Lenv (strBitVar Y j)
          rwa [substBlockMap_same Y _ _ j hj] at this)
        _ _ _) ?_
      refine Nat.le_trans (Nat.add_le_add_right (gStarChainL_size _ _ _) _) ?_
      simp only [List.length_map]
      exact Nat.le_of_eq (by dsimp only [K]; ring)
  | @allStrRename L₀ Γ₀ Δ₀ Y Z t φ _ hZφ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      have pSub := ih (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΓ)) hΔ
      have pm := polyDom_evalLen t
      have pBody := polyDom_updateLen Y t (polyDom_qSizeSO φ)
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul pm
          (polyDom_add (polyDom_mul (polyDom_const 3) pBody)
            (polyDom_add pm (polyDom_add pSeq (polyDom_const 2)))))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      refine Nat.le_trans (gStarAllBlockL_size _ _ _ _ 1 (fun _ _ => by simp [qSize]) _ _ _) ?_
      rw [gStarSize_castL]
      exact Nat.le_of_eq (by ring)
  | @allStrR L₀ Γ₀ Δ₀ Y Z t φ hZL hZt hZΓ hZΔ hZφ _ ih =>
      have hφ : IsSigmaOrPiB r (φ.renameStr Y Z) = true := by
        rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΔ)
      have pSub := polyDomOn_cons_len Z t hZL hZt
        (ih hΓ (allSigmaOrPiB_cons_mpr hφ (allSigmaOrPiB_tail hΔ)))
      have pm := polyDom_evalLen t
      have pBody := polyDom_updateLen Z t (polyDom_qSizeSO (φ.renameStr Y Z))
      have pSeq := polyDom_seqSizeSO Γ₀ Δ₀
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_mul pm
          (polyDom_add pBody (polyDom_add pm (polyDom_add pSeq (polyDom_const 2)))))
      refine polyDomOn_mono (polyDomOn_add pSub pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castR]
      refine Nat.le_trans (gStarAllBlockR_size _ _ _ _ _ _ _) ?_
      rw [gStarSize_castL, gStarSize_castR]
      exact Nat.le_of_eq (by ring)
  | @comp L₀ Γ₀ Δ₀ Y t ψ x hx hYt hYψ =>
      refine polyDomOn_mono
        (polyDomOn_of_polyDom L₀ (gStarCompAxiom_poly_size Γ₀ Δ₀ Y t ψ x hx hYt hYψ))
        fun _ _ _ => ?_
      dsimp only [compileViProof]; rw [gStar_mono_rank]
  | @cut L₀ Γ₀ Δ₀ φ hcut _ _ ih1 ih2 =>
      have hφ : IsSigmaOrPiB r φ = true := isSigmaOrPiB_mono hr hcut
      have p1 := ih1 hΓ (allSigmaOrPiB_cons_mpr hφ hΔ)
      have p2 := ih2 (allSigmaOrPiB_cons_mpr hφ hΓ) hΔ
      have pExtra := polyDomOn_of_polyDom L₀
        (polyDom_add
          (polyDom_mul (polyDom_const 3) (polyDom_seqSizeSO Γ₀ Δ₀))
          (polyDom_add (polyDom_mul (polyDom_const 2) (polyDom_qSizeSO φ)) (polyDom_const 4)))
      refine polyDomOn_mono (polyDomOn_add (polyDomOn_add p1 p2) pExtra) fun ρ Lenv _ => ?_
      dsimp only [compileViProof]
      exact Nat.le_trans
        (gStarSigOrPiCut_size (translateSOForm ρ Lenv φ)
          (isSigOrPi_translateSOForm hφ ρ Lenv) _ _)
        (by omega)
  | @ind L₀ Γ₀ Δ₀ x t φ hφrank _ _ hfresh _ _ ihBase ihStep =>
      have hφ_sig : IsSigmaB r φ = true :=
        isSigmaB_mono (Nat.le_trans (Nat.le_max_right 1 i) hr) φ hφrank
      have hφ_sp : IsSigmaOrPiB r φ = true := by
        simp only [IsSigmaOrPiB, Bool.or_eq_true]; exact Or.inl hφ_sig
      have pBase := ihBase hΓ
        (allSigmaOrPiB_cons_mpr (by rw [isSigmaOrPiB_substNum]; exact hφ_sp)
          (allSigmaOrPiB_tail hΔ))
      have pStep := ihStep
        (allSigmaOrPiB_cons_mpr (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_cons_mpr hφ_sp hΓ))
        (allSigmaOrPiB_cons_mpr (by rw [isSigmaOrPiB_substNum]; exact hφ_sp)
          (allSigmaOrPiB_tail hΔ))
      refine polyDomOn_ind_aux x t hfresh.1 pBase pStep
        (polyDom_qSizeSO φ) (polyDom_seqSizeSO Γ₀ Δ₀)
        fun ρ Lenv _ BS MF hBS hMF => ?_
      dsimp only [compileViProof]
      rw [gStarSize_castR]
      let stepBound := BS + 2 * seqSize (Γ₀.map (translateSOForm ρ Lenv))
        (Δ₀.map (translateSOForm ρ Lenv)) + 4 * MF + 4
      refine Nat.le_trans (gStarCutChain_size _ (t.evalLen ρ Lenv) stepBound MF _
        (fun k hk => hMF k hk) _ _ fun k hk => ?_) ?_
      · refine Nat.le_trans (gStarCutTopL_size _) ?_
        rw [gStarSize_castL, gStarSize_castR]
        have hbs := hBS k hk
        have hm0 := hMF k (Nat.le_of_lt hk)
        have hm1 := hMF (k + 1) (by omega)
        dsimp only [stepBound]
        simp only [seqSize, qListSize] at hm0 hm1 ⊢; omega
      · rw [gStarSize_castR]
        dsimp only [stepBound]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-! ## Section 3: Main Propositional Translation Theorems (`V^i → G_i`, `V → G`) & Lower Bounds -/

/-- **`V⁰ → G_0` Polynomial Propositional Translation (`v0_proof_translates_to_poly_g0`):**
Every two-sorted `V0Proof Γ Δ` compiles constructively into a family of polynomial-size DAG
`G_0` (`GDAGProof 0`) derivations of `Γ.map (translateS0 ρ L) ⊢ Δ.map (translateS0 ρ L)`. -/
theorem v0_proof_translates_to_poly_g0 {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat),
      ∃ p : GDAGProof 0 (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L)),
        ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) → gDagSize p ≤ C * B ^ E := by
  obtain ⟨C, E, hC, hb⟩ := compileV0Proof_poly_size π
  refine ⟨C, E, hC, fun ρ L => ?_⟩
  have hΓ : allSigOrPi 0 (Γ.map (translateS0 ρ L)) = true := by
    rw [← map_s0_translateSOForm]
    exact allSigOrPi_map_translateSOForm
      (by simp [AllSigmaOrPiB, List.all_map, IsSigmaOrPiB]) ρ L
  have hΔ : allSigOrPi 0 (Δ.map (translateS0 ρ L)) = true := by
    rw [← map_s0_translateSOForm]
    exact allSigOrPi_map_translateSOForm
      (by simp [AllSigmaOrPiB, List.all_map, IsSigmaOrPiB]) ρ L
  let d := compileV0Proof π ρ L
  refine ⟨gStarToGDag d hΓ hΔ, fun B hB hρ hL => ?_⟩
  rw [(gStar_to_gDag_size d hΓ hΔ).1]
  exact hb ρ L B hB hρ hL

/-- **`V^i → G_i^*` Tree-Like Propositional Translation (`vi_proof_translates_to_poly_gStar`):**
For every `i ≥ 1` and every `ViProof i L Γ Δ` with `Γ, Δ ⊆ Σ^B_i ∪ Π^B_i`, `compileViProof`
produces explicit polynomial-size tree-like `GStarProof i` derivations under any compatible
`(ρ, Lenv)`. -/
theorem vi_proof_translates_to_poly_gStar {i : Nat} (hi : 1 ≤ i)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB i Γ = true) (hΔ : AllSigmaOrPiB i Δ = true)
    (π : ViProof i L Γ Δ) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat), ValidLenEnv L ρ Lenv →
      ∃ p : GStarProof i (Γ.map (translateSOForm ρ Lenv)) (Δ.map (translateSOForm ρ Lenv)),
        ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) → gStarSize p ≤ C * B ^ E := by
  have hr : max 1 i ≤ i := Nat.max_le.mpr ⟨hi, Nat.le_refl i⟩
  obtain ⟨C, E, hC, hb⟩ := compileViProof_poly_size hr π hΓ hΔ
  exact ⟨C, E, hC, fun ρ Lenv hLen =>
    ⟨compileViProof hr π hΓ hΔ ρ Lenv hLen, fun B hB hρ hL => hb ρ Lenv hLen B hB hρ hL⟩⟩

/-- **Main Propositional Translation Theorem (`vi_proof_translates_to_poly_gi`,
Krajíček–Pudlák 1990 / Cook–Nguyen 2010 Ch. IX §4):**
For every `i ≥ 1`, every `π : ViProof i L Γ Δ` whose conclusion formulas belong to `Σ^B_i ∪ Π^B_i`
compiles constructively into an explicit family of polynomial-size DAG **`G_i` (`GDAGProof i`)**
proofs of `Γ.map (translateSOForm ρ Lenv) ⊢ Δ.map (translateSOForm ρ Lenv)`. -/
theorem vi_proof_translates_to_poly_gi {i : Nat} (hi : 1 ≤ i)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB i Γ = true) (hΔ : AllSigmaOrPiB i Δ = true)
    (π : ViProof i L Γ Δ) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat), ValidLenEnv L ρ Lenv →
      ∃ p : GDAGProof i (Γ.map (translateSOForm ρ Lenv)) (Δ.map (translateSOForm ρ Lenv)),
        ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) → gDagSize p ≤ C * B ^ E := by
  have hr : max 1 i ≤ i := Nat.max_le.mpr ⟨hi, Nat.le_refl i⟩
  obtain ⟨C, E, hC, hb⟩ := compileViProof_poly_size hr π hΓ hΔ
  refine ⟨C, E, hC, fun ρ Lenv hLen => ?_⟩
  let d := compileViProof hr π hΓ hΔ ρ Lenv hLen
  have hΓq := allSigOrPi_map_translateSOForm hΓ ρ Lenv
  have hΔq := allSigOrPi_map_translateSOForm hΔ ρ Lenv
  refine ⟨gStarToGDag d hΓq hΔq, fun B hB hρ hL => ?_⟩
  rw [(gStar_to_gDag_size d hΓq hΔq).1]
  exact hb ρ Lenv hLen B hB hρ hL

/-- **`V^i → G_{i+1}^*` Translation on `Σ^B_{i+1} ∪ Π^B_{i+1}` End-Sequents
(`vi_proof_translates_to_poly_gNextStar`):**
Every `ViProof i L Γ Δ` whose conclusion formulas belong to `Σ^B_{i+1} ∪ Π^B_{i+1}` (including for
`i = 0`) compiles constructively into polynomial-size tree-like `GStarProof (i + 1)` derivations. -/
theorem vi_proof_translates_to_poly_gNextStar {i : Nat}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB (i + 1) Γ = true) (hΔ : AllSigmaOrPiB (i + 1) Δ = true)
    (π : ViProof i L Γ Δ) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat), ValidLenEnv L ρ Lenv →
      ∃ p : GStarProof (i + 1) (Γ.map (translateSOForm ρ Lenv)) (Δ.map (translateSOForm ρ Lenv)),
        ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) → gStarSize p ≤ C * B ^ E := by
  have hr : max 1 i ≤ i + 1 := Nat.max_le.mpr ⟨by omega, Nat.le_succ i⟩
  obtain ⟨C, E, hC, hb⟩ := compileViProof_poly_size hr π hΓ hΔ
  exact ⟨C, E, hC, fun ρ Lenv hLen =>
    ⟨compileViProof hr π hΓ hΔ ρ Lenv hLen, fun B hB hρ hL => hb ρ Lenv hLen B hB hρ hL⟩⟩

/-- Simultaneous upper rank bound on an `SOFormula` guaranteeing both `IsSigmaB` and `IsPiB`. -/
def soUpperRank : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ => soUpperRank φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => max (soUpperRank φ) (soUpperRank ψ)
  | .bAll _ _ φ | .bEx _ _ φ => soUpperRank φ
  | .exStr _ _ φ | .allStr _ _ φ => soUpperRank φ + 2

private theorem isSigmaAndPiB_soUpperRank : ∀ φ : SOFormula,
    IsSigmaB (soUpperRank φ) φ = true ∧ IsPiB (soUpperRank φ) φ = true
  | .s0 _ => ⟨rfl, rfl⟩
  | .neg φ =>
      let ⟨hs, hp⟩ := isSigmaAndPiB_soUpperRank φ
      ⟨by simpa [soUpperRank] using hp, by simpa [soUpperRank] using hs⟩
  | .and φ ψ => by
      obtain ⟨hs1, hp1⟩ := isSigmaAndPiB_soUpperRank φ
      obtain ⟨hs2, hp2⟩ := isSigmaAndPiB_soUpperRank ψ
      dsimp only [soUpperRank]
      have a1 := isSigmaB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hs1
      have a2 := isSigmaB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hs2
      have b1 := isPiB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hp1
      have b2 := isPiB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hp2
      rcases hm : max (soUpperRank φ) (soUpperRank ψ) with _ | k
      · simp_all [hasNoStrQuant]
      · simp_all
  | .or φ ψ => by
      obtain ⟨hs1, hp1⟩ := isSigmaAndPiB_soUpperRank φ
      obtain ⟨hs2, hp2⟩ := isSigmaAndPiB_soUpperRank ψ
      dsimp only [soUpperRank]
      have a1 := isSigmaB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hs1
      have a2 := isSigmaB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hs2
      have b1 := isPiB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hp1
      have b2 := isPiB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hp2
      rcases hm : max (soUpperRank φ) (soUpperRank ψ) with _ | k
      · simp_all [hasNoStrQuant]
      · simp_all
  | .imp φ ψ => by
      obtain ⟨hs1, hp1⟩ := isSigmaAndPiB_soUpperRank φ
      obtain ⟨hs2, hp2⟩ := isSigmaAndPiB_soUpperRank ψ
      dsimp only [soUpperRank]
      have a1 := isPiB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hp1
      have a2 := isSigmaB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hs2
      have b1 := isSigmaB_mono (Nat.le_max_left (soUpperRank φ) (soUpperRank ψ)) φ hs1
      have b2 := isPiB_mono (Nat.le_max_right (soUpperRank φ) (soUpperRank ψ)) ψ hp2
      rcases hm : max (soUpperRank φ) (soUpperRank ψ) with _ | k
      · simp_all [hasNoStrQuant]
      · simp_all
  | .bAll x b φ => by
      obtain ⟨hs, hp⟩ := isSigmaAndPiB_soUpperRank φ
      dsimp only [soUpperRank]
      rcases hm : soUpperRank φ with _ | k
      · simp_all [hasNoStrQuant]
      · simp_all
  | .bEx x b φ => by
      obtain ⟨hs, hp⟩ := isSigmaAndPiB_soUpperRank φ
      dsimp only [soUpperRank]
      rcases hm : soUpperRank φ with _ | k
      · simp_all [hasNoStrQuant]
      · simp_all
  | .exStr X t φ => by
      obtain ⟨hs, _⟩ := isSigmaAndPiB_soUpperRank φ
      dsimp only [soUpperRank]
      have hs1 : IsSigmaB (soUpperRank φ + 1) (.exStr X t φ) = true := by
        rw [isSigmaB_succ_exStr]; exact isSigmaB_mono (Nat.le_succ _) φ hs
      exact ⟨isSigmaB_mono (Nat.le_succ _) _ hs1, by rw [isPiB_succ_exStr]; exact hs1⟩
  | .allStr X t φ => by
      obtain ⟨_, hp⟩ := isSigmaAndPiB_soUpperRank φ
      dsimp only [soUpperRank]
      have hp1 : IsPiB (soUpperRank φ + 1) (.allStr X t φ) = true := by
        rw [isPiB_succ_allStr]; exact isPiB_mono (Nat.le_succ _) φ hp
      exact ⟨by rw [isSigmaB_succ_allStr]; exact hp1, isPiB_mono (Nat.le_succ _) _ hp1⟩

private def soListUpperRank : List SOFormula → Nat
  | [] => 0
  | φ :: rest => max (soUpperRank φ) (soListUpperRank rest)

private theorem allSigmaOrPiB_of_ge_listUpperRank (r : Nat) :
    ∀ (Γ : List SOFormula), soListUpperRank Γ ≤ r → AllSigmaOrPiB r Γ = true
  | [], _ => rfl
  | φ :: rest, h => by
      simp only [soListUpperRank, Nat.max_le] at h
      have hs := isSigmaB_mono h.1 φ (isSigmaAndPiB_soUpperRank φ).1
      exact allSigmaOrPiB_cons_mpr
        (by simp only [IsSigmaOrPiB, Bool.or_eq_true]; exact Or.inl hs)
        (allSigmaOrPiB_of_ge_listUpperRank r rest h.2)

/-- **`V = ⋃_i V^i → G` Full Second-Order Arithmetic to Quantified Frege Translation
(`vFull_translates_to_poly_fullG`):**
Every proof `π : VFullProof L Γ Δ` in full second-order bounded arithmetic `V = ⋃_i V^i`
(regardless of formula quantifier-alternation rank) compiles constructively into a family of
polynomial-size proofs in full quantified Frege `G` (`FullGProof`). -/
theorem vFull_translates_to_poly_fullG {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : VFullProof L Γ Δ) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat), ValidLenEnv L ρ Lenv →
      ∃ p : FullGProof (Γ.map (translateSOForm ρ Lenv)) (Δ.map (translateSOForm ρ Lenv)),
        ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) → gDagSize p ≤ C * B ^ E := by
  let r := max 1 (max π.level (max (soListUpperRank Γ) (soListUpperRank Δ)))
  have hr : max 1 π.level ≤ r :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩
  have hΓ : AllSigmaOrPiB r Γ = true :=
    allSigmaOrPiB_of_ge_listUpperRank r Γ
      (Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hΔ : AllSigmaOrPiB r Δ = true :=
    allSigmaOrPiB_of_ge_listUpperRank r Δ
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  obtain ⟨C, E, hC, hb⟩ := compileViProof_poly_size hr π.derivation hΓ hΔ
  refine ⟨C, E, hC, fun ρ Lenv hLen => ?_⟩
  let d := compileViProof hr π.derivation hΓ hΔ ρ Lenv hLen
  have hΓq := allSigOrPi_map_translateSOForm hΓ ρ Lenv
  have hΔq := allSigOrPi_map_translateSOForm hΔ ρ Lenv
  let dag := gStarToGDag d hΓq hΔq
  refine ⟨gDagToFullG dag, fun B hB hρ hL => ?_⟩
  rw [gDag_to_fullG, (gStar_to_gDag_size d hΓq hΔq).1]
  exact hb ρ Lenv hLen B hB hρ hL

/-- **Superpolynomial `G_i` Lower-Bound Transfer to `V^i` Independence
(`gi_superpoly_lb_implies_vi_unprovable`):**
For every `i ≥ 1`, if a `Σ^B_i ∪ Π^B_i` formula `φ` (under polynomially bounded parameter
environments `(ρ_n, L_n)` compatible with length context `L`) translates to a quantified
propositional family requiring superpolynomial `G_i` (`GDAGProof i`) proofs, then `φ` is
unprovable in `V^i`. -/
theorem gi_superpoly_lb_implies_vi_unprovable {i : Nat} (hi : 1 ≤ i)
    {L : List (Nat × NumTerm)} {φ : SOFormula} (hφ : IsSigmaOrPiB i φ = true)
    (ρ_fam L_fam : Nat → Nat → Nat) (d : Nat)
    (hCompat : ∀ n, ValidLenEnv L (ρ_fam n) (L_fam n))
    (hPolyρ : ∀ n y, ρ_fam n y ≤ (n + 2) ^ d)
    (hPolyL : ∀ n X, L_fam n X ≤ (n + 2) ^ d)
    (hSuperpoly : ∀ C E : Nat, ∃ n : Nat,
      ∀ p : GDAGProof i [] [translateSOForm (ρ_fam n) (L_fam n) φ],
        C * (n + 2) ^ E < gDagSize p) :
    ViProof i L [] [φ] → False := by
  intro π
  have hΔ : AllSigmaOrPiB i [φ] = true := allSigmaOrPiB_cons_mpr hφ rfl
  obtain ⟨C, E, _, htr⟩ := vi_proof_translates_to_poly_gi hi rfl hΔ π
  let d' := max 1 d
  obtain ⟨n, hn⟩ := hSuperpoly C (d' * E)
  obtain ⟨p, hp⟩ := htr (ρ_fam n) (L_fam n) (hCompat n)
  let B := (n + 2) ^ d'
  have hB : 2 ≤ B :=
    Nat.le_trans (by omega : 2 ≤ n + 2) (Nat.le_self_pow (by omega : d' ≠ 0) (n + 2))
  have hρ : ∀ y, ρ_fam n y ≤ B := fun y =>
    Nat.le_trans (hPolyρ n y) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 d))
  have hL : ∀ X, L_fam n X ≤ B := fun X =>
    Nat.le_trans (hPolyL n X) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 d))
  have hle : gDagSize p ≤ C * (n + 2) ^ (d' * E) := by
    have hb := hp B hB hρ hL
    dsimp only [B] at hb
    rwa [← Nat.pow_mul] at hb
  have hlt := hn p
  omega

/-- **`Σ^B_0` Superpolynomial `G_i` Lower-Bound Transfer
(`gi_superpoly_lb_sigmaB0_implies_vi_unprovable`):**
For every `i ≥ 1`, any `Σ^B_0` formula whose propositional translations require superpolynomial
`G_i` proofs is unprovable in `V^i`. -/
theorem gi_superpoly_lb_sigmaB0_implies_vi_unprovable {i : Nat} (hi : 1 ≤ i)
    {L : List (Nat × NumTerm)} {φ₀ : SigmaB0Form}
    (ρ_fam L_fam : Nat → Nat → Nat) (d : Nat)
    (hCompat : ∀ n, ValidLenEnv L (ρ_fam n) (L_fam n))
    (hPolyρ : ∀ n y, ρ_fam n y ≤ (n + 2) ^ d)
    (hPolyL : ∀ n X, L_fam n X ≤ (n + 2) ^ d)
    (hSuperpoly : ∀ C E : Nat, ∃ n : Nat,
      ∀ p : GDAGProof i [] [translateS0 (ρ_fam n) (L_fam n) φ₀],
        C * (n + 2) ^ E < gDagSize p) :
    ViProof i L [] [.s0 φ₀] → False :=
  gi_superpoly_lb_implies_vi_unprovable hi (by simp [IsSigmaOrPiB])
    ρ_fam L_fam d hCompat hPolyρ hPolyL hSuperpoly

/-- **`Π^B_1` Superpolynomial `G_i` Lower-Bound Transfer
(`gi_superpoly_lb_piB1_implies_vi_unprovable`):**
For every `i ≥ 1`, any `Π^B_1` universal string formula `∀X ≤ t, φ₀` (`φ₀ : SigmaB0Form`) whose
quantified propositional translations require superpolynomial `G_i` proofs is unprovable in `V^i`. -/
theorem gi_superpoly_lb_piB1_implies_vi_unprovable {i : Nat} (hi : 1 ≤ i)
    {L : List (Nat × NumTerm)} {X : Nat} {t : NumTerm} {φ₀ : SigmaB0Form}
    (ρ_fam L_fam : Nat → Nat → Nat) (d : Nat)
    (hCompat : ∀ n, ValidLenEnv L (ρ_fam n) (L_fam n))
    (hPolyρ : ∀ n y, ρ_fam n y ≤ (n + 2) ^ d)
    (hPolyL : ∀ n X', L_fam n X' ≤ (n + 2) ^ d)
    (hSuperpoly : ∀ C E : Nat, ∃ n : Nat,
      ∀ p : GDAGProof i [] [translateSOForm (ρ_fam n) (L_fam n) (.allStr X t (.s0 φ₀))],
        C * (n + 2) ^ E < gDagSize p) :
    ViProof i L [] [.allStr X t (.s0 φ₀)] → False := by
  have hpi1 : IsPiB 1 (.allStr X t (.s0 φ₀)) = true := by
    rw [isPiB_succ_allStr]; rfl
  have hsp : IsSigmaOrPiB i (.allStr X t (.s0 φ₀)) = true := by
    simp only [IsSigmaOrPiB, Bool.or_eq_true]
    exact Or.inr (isPiB_mono hi _ hpi1)
  exact gi_superpoly_lb_implies_vi_unprovable hi hsp ρ_fam L_fam d hCompat hPolyρ hPolyL hSuperpoly

end PNP.SecondOrderPHHierarchy

