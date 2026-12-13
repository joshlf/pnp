/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NC10STConnAndAC0Mod2FregeTheorem
import PNP.ModularBoundedArithSeparations
import PNP.ModularFregeHierarchy
import PNP.RossmanDistConnFormulaLowerBound
import PNP.BoundedDepthDistConnFormulaLB
import PNP.BIKPPWBijectivePHPAC0FregeLB
import PNP.CookNguyenSevenTierLatticeAtlas
import PNP.GrandBarrierSynthesis
import PNP.HeytingFPBinaryBridge

/-!
# Discrete Jordan Curve Theorem in `V⁰(2)` and `AC⁰[2]`-Frege (`NC10` Part I Atlas)

Formalizes **`NC10` Part I** of Nguyen & Cook, *The Complexity of Proving the Discrete Jordan Curve
Theorem* (`arXiv:1002.2954v1`, LICS '07 DOI `10.1109/LICS.2007.48`, ACM TOCL '12 DOI
`10.1145/2071368.2071377`):

1. **Completed `NC10` Part I Theorems & Witnesses Across `M1`–`M4`:**
   - **Grid Geometry, `[NC10-E1]`, & `V⁰(2)` (`PNP.NC10DiscreteGridAndParityV02Core`):**
     Cantor grid pairing (`nc10Pair_inj`, `v0_nc10Pair_inj`), finite edge sets (`GridEdgeSet`,
     `edgeSlot_inj`), the `[NC10-E1]` Lemma 3.4(b) counterexample (`nc10E1Witness`,
     `nc10_lemma3_4_erratum_refuted_by_e1`), sound parity-flip calculus (`V0Mod2Proof`,
     `v0Mod2_sound`), and midpoint / XOR degree-parity helpers.
   - **Sequence Encoding, `[NC10-E2]`, & `V⁰_α` (`PNP.NC10EdgeAlternationAndV0SeqCore`):**
     Directed sequence grids (`GridSeq`, `djctSeqForm`), `3×`-refinement (`refineCurve3`) and
     the `[NC10-E2]` pinched-curve witness (`pinchedCurve8`,
     `nc10_e2_pinchedCurve8_refined_witness`), capture-free `V⁰_α` automation (`V0AlphaProof`,
     `v0Alpha_sound`, `v0AlphaMinWitFun`, `v0AlphaMaxWitFun`, `v0AlphaDownIndFun`), and `SeqSpec`.
   - **`PathSpec`, Discrete IVT, & `[NC10-E3]`/`[NC10-E4]` (`PNP.NC10STConnAndAC0Mod2FregeTheorem`):**
     `SeqSpec` curve/path instantiations (`seqSpecOfIsSeqCurveB`, `seqSpecOfConnectsR`), symmetric
     `PathSpec`/`ClosedPathSpec` coordinate IVT (`seq_coord_ivt`), `STCONN`/`STSEQ` closed
     formulations (`stconnSetForm`, `stseqForm`, excluding `Hex → STCONN`), `[NC10-E3]` `n = 0`
     collision vs. `n ≥ 1` disjointness (`nc10_e3_fig14_n0_collision`,
     `nc10_fig14_disjoint_of_ge_one`), and `[NC10-E4]` `16n²` padding under `1 ≤ ℓ < n`
     (`nc10_e4_padding_identity`, `v0_nc10_e4_padding_identity`, `nc10_e4_padding_fails_ge_n`).
   - **Theorem 3.3 (`v0Mod2_proves_djctSet`, Section C):**
     Direct `V0Mod2Proof [] [toModP 2 djctSetForm]` proof via column-parity sweep without grid
     doubling, supported by bounded truth-table Gentzen engines (`gSem`, `m2Sem`, Sections A–B).
   - **Theorem 6.1 for `DJCT_set` (`ac0Mod2Frege_proves_djctSet`, Section D):**
     Complete uniform translation `compileV0Mod2Proof` (`v0Mod2_translates_to_ac0Mod2Frege`)
     yielding fixed depth `d` and polynomial size `≤ (n + 4) ^ k` `AC⁰[2]`-Frege proofs and
     propositional soundness (`ac0Mod2Frege_djctSet_theorem`, `ac0Mod2Frege_djctSet_sound`).
   - **Finite-Grid `BMPolyTimeFn` Builders & Atlas Capstones (Section E):**
     Physical `BinaryMachine` word builders (`bmPolyTimeFn_emptyGridEdgeSetWord`,
     `bmPolyTimeFn_emptyGridSeqWord`, `bmPolyTimeFn_nc10E1Word`), choice/Peano-free hierarchy
     synthesis (`nc10_part1_unconditional_hierarchy_bridge`), and four-barrier synthesis isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` on the final capstone
     (`nc10_part1_four_barrier_capstone`).

2. **Explicitly Deferred to `NC10` Part II (Not Proved in This Development):**
   - **Theorems 4.1 & 4.9 (`V⁰ ⊢ DJCT_seq`):** edge-alternation & `3×`-refinement proof of
     `djctSeqForm` in `V⁰` (beyond `seq_coord_ivt` and `[NC10-E2]`).
   - **Theorems 5.1 & 5.2 (`STCONN`/`STSEQ` Equivalences):** full `V⁰` / `V⁰(2)` equivalence proofs
     `DJCT_set ↔ STCONN` and `DJCT_seq ↔ STSEQ` (beyond `stconnSetForm`/`stseqForm` and
     `[NC10-E3]`/`[NC10-E4]`).
   - **Theorems 6.2 & 6.3 (`AC⁰`-Frege Lower Bounds for `DJCT_set` & `V⁰ ⊬ DJCT_set`):**
     dedicated `AC⁰`-Frege exponential lower-bound reduction onto `⟦DJCT_set⟧_n` and direct
     `V⁰ ⊬ DJCT_set` independence (whereas `AC⁰-Frege ⊊_p AC⁰[2]-Frege` and `V⁰ ⊊ V⁰[2]` hold
     unconditionally on Tseitin and `PARITY` in `nc10_part1_unconditional_hierarchy_bridge`).
-/

set_option autoImplicit false

namespace PNP.NC10DiscreteJordanCurveAtlas

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.NC10DiscreteGridAndParityV02Core

/-! ## Section A: Truth-Table Propositional Engine over `GentzenPropOps` -/

section GSem

variable {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]

/-- Three-valued conjunction on partial truth values. -/
def gAnd3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Three-valued disjunction on partial truth values. -/
def gOr3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Three-valued evaluation of a `GProp Nat`: atoms `< i` are assigned by `v`, atoms in `[i, k)` are
still undetermined, and atoms `≥ k` denote `⊥`. -/
def gEval3 (k i : Nat) (v : Nat → Bool) : GProp Nat → Option Bool
  | .atom a => cond (Nat.blt a i) (some (v a)) (cond (Nat.blt a k) none (some false))
  | .const b => some b
  | .neg p => (gEval3 k i v p).map not
  | .and p q => gAnd3 (gEval3 k i v p) (gEval3 k i v q)
  | .or p q => gOr3 (gEval3 k i v p) (gEval3 k i v q)

/-- Formula denoted by atom index `i` (out-of-range indices denote `⊥`). -/
def gAtomF (P : List F → List F → Type) [GentzenPropOps F P] (atoms : List F) (i : Nat) : F :=
  atoms.getD i (GentzenPropOps.fConst (F := F) (P := P) false)

/-- Formula denoted by a `GProp Nat` over the atom list `atoms`. -/
abbrev gForm (P : List F → List F → Type) [GentzenPropOps F P] (atoms : List F) (g : GProp Nat) : F :=
  g.evalOps P (gAtomF P atoms)

/-- Literal context: atoms `j < i` whose assigned value `v j` equals `pos`. -/
def gLits (P : List F → List F → Type) [GentzenPropOps F P] (atoms : List F) (v : Nat → Bool)
    (pos : Bool) (i : Nat) : List F :=
  (List.range i).filterMap fun j => if v j = pos then some (gAtomF P atoms j) else none

private theorem mem_gLits {atoms : List F} {v : Nat → Bool} {pos : Bool} {i a : Nat}
    (ha : a < i) (hv : v a = pos) : gAtomF P atoms a ∈ gLits P atoms v pos i :=
  List.mem_filterMap.mpr ⟨a, List.mem_range.mpr ha, by simp [hv]⟩

/-- Point update of an assignment at atom `i`. -/
def gUpd (v : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool := fun j => cond (Nat.beq j i) b (v j)

private theorem mem_gLits_upd {atoms : List F} {v : Nat → Bool} {b pos : Bool} {i : Nat} {x : F}
    (hx : x ∈ gLits P atoms (gUpd v i b) pos (i + 1)) :
    (pos = b ∧ x = gAtomF P atoms i) ∨ x ∈ gLits P atoms v pos i := by
  obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
  have hj' : j < i + 1 := List.mem_range.mp hj
  by_cases hji : j = i
  · subst hji
    have hb : gUpd v j b j = b := by simp [gUpd]
    rw [hb] at hjx
    by_cases hbp : b = pos
    · simp [hbp] at hjx; exact Or.inl ⟨hbp.symm, hjx.symm⟩
    · simp [hbp] at hjx
  · have hb : gUpd v i b j = v j := by
      have : Nat.beq j i = false := by
        cases hbe : Nat.beq j i with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hbe) hji
      simp [gUpd, this]
    rw [hb] at hjx
    exact Or.inr (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), hjx⟩)

private theorem gAnd3_true : ∀ {x y : Option Bool}, gAnd3 x y = some true → x = some true ∧ y = some true := by
  decide

private theorem gAnd3_false : ∀ {x y : Option Bool}, gAnd3 x y = some false → x = some false ∨ y = some false := by
  decide

private theorem gOr3_true : ∀ {x y : Option Bool}, gOr3 x y = some true → x = some true ∨ y = some true := by
  decide

private theorem gOr3_false : ∀ {x y : Option Bool}, gOr3 x y = some false → x = some false ∧ y = some false := by
  decide

private theorem gNot3 : ∀ {x : Option Bool} {b : Bool}, x.map not = some b → x = some (!b) := by decide

/-- Kalmár's lemma for partial assignments: a `GProp` that already evaluates to `true` (resp.
`false`) under the atoms `< i` is derivable on the right (resp. refutable on the left) from the
literal context of those atoms. -/
def gKalmar (atoms : List F) (i : Nat) (hi : i ≤ atoms.length) (v : Nat → Bool) : (g : GProp Nat) →
    (gEval3 atoms.length i v g = some true →
      P (gLits P atoms v true i) (gForm P atoms g :: gLits P atoms v false i)) ×
    (gEval3 atoms.length i v g = some false →
      P (gForm P atoms g :: gLits P atoms v true i) (gLits P atoms v false i))
  | .atom a =>
      ⟨fun h => by
        have hai : Nat.blt a i = true := by
          cases ha : Nat.blt a i with
          | true => rfl
          | false =>
              cases hk : Nat.blt a atoms.length with
              | true => simp [gEval3, ha, hk] at h
              | false => simp [gEval3, ha, hk] at h
        have hv : v a = true := by simpa [gEval3, hai] using h
        exact gAxIn (gAtomF P atoms a) (mem_gLits (Nat.blt_eq.mp hai) hv) List.mem_cons_self,
       fun h => by
        cases ha : Nat.blt a i with
        | true =>
            have hv : v a = false := by simpa [gEval3, ha] using h
            exact gAxIn (gAtomF P atoms a) List.mem_cons_self (mem_gLits (Nat.blt_eq.mp ha) hv)
        | false =>
            have hge : atoms.length ≤ a := by
              rcases Nat.lt_or_ge a atoms.length with hlt | hge
              · have hk : Nat.blt a atoms.length = true := Nat.blt_eq.mpr hlt
                simp [gEval3, ha, hk] at h
              · exact hge
            have hd : gForm P atoms (.atom a) = GentzenPropOps.fConst (F := F) (P := P) false :=
              List.getD_eq_default _ _ hge
            rw [hd]
            exact gSubsetSeq
              (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
              (fun _ hx => by cases hx) (GentzenPropOps.constFalseL (F := F) (P := P))⟩
  | .const b =>
      ⟨fun h => by
        have hb : b = true := Option.some.inj h
        subst hb
        exact gSubsetSeq (fun _ hx => by cases hx)
          (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
          (GentzenPropOps.constTrueR (F := F) (P := P)),
       fun h => by
        have hb : b = false := Option.some.inj h
        subst hb
        exact gSubsetSeq (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
          (fun _ hx => by cases hx) (GentzenPropOps.constFalseL (F := F) (P := P))⟩
  | .neg p =>
      ⟨fun h => GentzenPropOps.negR _ ((gKalmar atoms i hi v p).2 (gNot3 h)),
       fun h => GentzenPropOps.negL _ ((gKalmar atoms i hi v p).1 (gNot3 h))⟩
  | .and p q =>
      ⟨fun h => GentzenPropOps.andR _ _ ((gKalmar atoms i hi v p).1 (gAnd3_true h).1)
          ((gKalmar atoms i hi v q).1 (gAnd3_true h).2),
       fun h => by
        by_cases hp : gEval3 atoms.length i v p = some false
        · exact GentzenPropOps.andL₁ _ _ ((gKalmar atoms i hi v p).2 hp)
        · exact GentzenPropOps.andL₂ _ _ ((gKalmar atoms i hi v q).2 ((gAnd3_false h).resolve_left hp))⟩
  | .or p q =>
      ⟨fun h => by
        by_cases hp : gEval3 atoms.length i v p = some true
        · exact GentzenPropOps.orR₁ _ _ ((gKalmar atoms i hi v p).1 hp)
        · exact GentzenPropOps.orR₂ _ _ ((gKalmar atoms i hi v q).1 ((gOr3_true h).resolve_left hp)),
       fun h => GentzenPropOps.orL _ _ ((gKalmar atoms i hi v p).2 (gOr3_false h).1)
          ((gKalmar atoms i hi v q).2 (gOr3_false h).2)⟩

/-- Heterogeneous list of auxiliary lemma sequents `as ⇒ bs` over atom indices (used for
arithmetic side facts inside truth-table reasoning). -/
inductive GLemmas (P : List F → List F → Type) [GentzenPropOps F P] (atoms : List F) :
    List (List Nat × List Nat) → Type where
  | nil : GLemmas P atoms []
  | cons {as bs : List Nat} {rest : List (List Nat × List Nat)} :
      P (as.map (gAtomF P atoms)) (bs.map (gAtomF P atoms)) → GLemmas P atoms rest →
      GLemmas P atoms ((as, bs) :: rest)

/-- A lemma sequent `as ⇒ bs` closes a node when all `as` are assigned true and all `bs` false. -/
def gLemOk (i : Nat) (v : Nat → Bool) (L : List Nat × List Nat) : Bool :=
  L.1.all (fun a => Nat.blt a i && v a) && L.2.all (fun b => Nat.blt b i && !v b)

/-- Hypothesis-refuted test for one formula under a partial assignment. -/
def gIsF (k i : Nat) (v : Nat → Bool) (g : GProp Nat) : Bool := gEval3 k i v g == some false

/-- Conclusion-established test for one formula under a partial assignment. -/
def gIsT (k i : Nat) (v : Nat → Bool) (g : GProp Nat) : Bool := gEval3 k i v g == some true

/-- Closure check for the partial assignment of atoms `< i`. -/
def gLeafOk (k i : Nat) (Γ Δ : List (GProp Nat)) (sigs : List (List Nat × List Nat)) (v : Nat → Bool) : Bool :=
  Γ.any (gIsF k i v) || (Δ.any (gIsT k i v) || sigs.any (gLemOk i v))

/-- Pruned truth-table validity check: closes the current partial assignment when possible and
otherwise splits on atom `i` (for at most `r` more rounds). -/
def gSemCheck (k : Nat) (Γ Δ : List (GProp Nat)) (sigs : List (List Nat × List Nat)) :
    Nat → Nat → (Nat → Bool) → Bool
  | 0, i, v => gLeafOk k i Γ Δ sigs v
  | r + 1, i, v => gLeafOk k i Γ Δ sigs v ||
      (gSemCheck k Γ Δ sigs r (i + 1) (gUpd v i true) && gSemCheck k Γ Δ sigs r (i + 1) (gUpd v i false))

private def gLeafΓ (atoms : List F) (i : Nat) (hi : i ≤ atoms.length) (v : Nat → Bool) (Γ Δ : List (GProp Nat)) :
    (Γ' : List (GProp Nat)) → (∀ g ∈ Γ', g ∈ Γ) → Γ'.any (gIsF atoms.length i v) = true →
    P (Γ.map (gForm P atoms) ++ gLits P atoms v true i) (Δ.map (gForm P atoms) ++ gLits P atoms v false i)
  | [], _, h => absurd h (by simp)
  | g :: rest, hs, h =>
      if hg : gEval3 atoms.length i v g = some false then
        gSubsetSeq (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hs g List.mem_cons_self, rfl⟩)
            · exact List.mem_append_right _ hx)
          (fun x hx => List.mem_append_right _ hx) ((gKalmar atoms i hi v g).2 hg)
      else gLeafΓ atoms i hi v Γ Δ rest (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (by
        have hg' : gIsF atoms.length i v g = false := by simpa [gIsF] using hg
        simpa [hg'] using h)

private def gLeafΔ (atoms : List F) (i : Nat) (hi : i ≤ atoms.length) (v : Nat → Bool) (Γ Δ : List (GProp Nat)) :
    (Δ' : List (GProp Nat)) → (∀ g ∈ Δ', g ∈ Δ) → Δ'.any (gIsT atoms.length i v) = true →
    P (Γ.map (gForm P atoms) ++ gLits P atoms v true i) (Δ.map (gForm P atoms) ++ gLits P atoms v false i)
  | [], _, h => absurd h (by simp)
  | g :: rest, hs, h =>
      if hg : gEval3 atoms.length i v g = some true then
        gSubsetSeq (fun x hx => List.mem_append_right _ hx) (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hs g List.mem_cons_self, rfl⟩)
            · exact List.mem_append_right _ hx) ((gKalmar atoms i hi v g).1 hg)
      else gLeafΔ atoms i hi v Γ Δ rest (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (by
        have hg' : gIsT atoms.length i v g = false := by simpa [gIsT] using hg
        simpa [hg'] using h)

private def gLeafL (atoms : List F) (i : Nat) (v : Nat → Bool) (Γ Δ : List (GProp Nat)) :
    {sigs : List (List Nat × List Nat)} → GLemmas P atoms sigs → sigs.any (gLemOk i v) = true →
    P (Γ.map (gForm P atoms) ++ gLits P atoms v true i) (Δ.map (gForm P atoms) ++ gLits P atoms v false i)
  | _, .nil, h => absurd h (by simp)
  | _, .cons (as := as) (bs := bs) p rest, h =>
      if hL : gLemOk i v (as, bs) = true then
        have hL' := (Bool.and_eq_true _ _).mp hL
        gSubsetSeq (fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hL'.1 a ha)
            exact List.mem_append_right _ (mem_gLits (Nat.blt_eq.mp h1.1) h1.2))
          (fun x hx => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hL'.2 b hb)
            exact List.mem_append_right _ (mem_gLits (Nat.blt_eq.mp h1.1) (by simpa using h1.2))) p
      else gLeafL atoms i v Γ Δ rest (by
        have hL'' : gLemOk i v (as, bs) = false := by simpa using hL
        simpa [hL''] using h)

private def gLeaf (atoms : List F) (i : Nat) (hi : i ≤ atoms.length) (v : Nat → Bool) (Γ Δ : List (GProp Nat))
    {sigs : List (List Nat × List Nat)} (lems : GLemmas P atoms sigs)
    (h : gLeafOk atoms.length i Γ Δ sigs v = true) :
    P (Γ.map (gForm P atoms) ++ gLits P atoms v true i) (Δ.map (gForm P atoms) ++ gLits P atoms v false i) :=
  if h1 : Γ.any (gIsF atoms.length i v) = true then gLeafΓ atoms i hi v Γ Δ Γ (fun _ hg => hg) h1
  else if h2 : Δ.any (gIsT atoms.length i v) = true then gLeafΔ atoms i hi v Γ Δ Δ (fun _ hg => hg) h2
  else gLeafL atoms i v Γ Δ lems (by
    have h1' : Γ.any (gIsF atoms.length i v) = false := by simpa using h1
    have h2' : Δ.any (gIsT atoms.length i v) = false := by simpa using h2
    simpa [gLeafOk, h1', h2'] using h)

private def gSemBuild (atoms : List F) (Γ Δ : List (GProp Nat)) {sigs : List (List Nat × List Nat)}
    (lems : GLemmas P atoms sigs) : (r i : Nat) → (v : Nat → Bool) → i + r = atoms.length →
    gSemCheck atoms.length Γ Δ sigs r i v = true →
    P (Γ.map (gForm P atoms) ++ gLits P atoms v true i) (Δ.map (gForm P atoms) ++ gLits P atoms v false i)
  | 0, i, v, hi, h => gLeaf atoms i (by omega) v Γ Δ lems h
  | r + 1, i, v, hi, h =>
      if h0 : gLeafOk atoms.length i Γ Δ sigs v = true then gLeaf atoms i (by omega) v Γ Δ lems h0
      else
        have hh : gSemCheck atoms.length Γ Δ sigs r (i + 1) (gUpd v i true) = true ∧
            gSemCheck atoms.length Γ Δ sigs r (i + 1) (gUpd v i false) = true := by
          have h0' : gLeafOk atoms.length i Γ Δ sigs v = false := by simpa using h0
          simpa [gSemCheck, h0'] using h
        let pT := gSemBuild atoms Γ Δ lems r (i + 1) (gUpd v i true) (by omega) hh.1
        let pF := gSemBuild atoms Γ Δ lems r (i + 1) (gUpd v i false) (by omega) hh.2
        GentzenPropOps.cut (gAtomF P atoms i)
          (gSubsetSeq (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ hx
              · rcases mem_gLits_upd hx with ⟨hb, _⟩ | hx
                · cases hb
                · exact List.mem_append_right _ hx)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
              · rcases mem_gLits_upd hx with ⟨_, rfl⟩ | hx
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)) pF)
          (gSubsetSeq (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
              · rcases mem_gLits_upd hx with ⟨_, rfl⟩ | hx
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ hx
              · rcases mem_gLits_upd hx with ⟨hb, _⟩ | hx
                · cases hb
                · exact List.mem_append_right _ hx) pT)

/-- **Truth-table propositional completeness with lemma sequents:** if the pruned truth-table
search closes every branch (some hypothesis refuted, some conclusion established, or some auxiliary
lemma sequent violated), then `Γ ⇒ Δ` is derivable. -/
def gSem (atoms : List F) {sigs : List (List Nat × List Nat)} (lems : GLemmas P atoms sigs)
    (Γ Δ : List (GProp Nat))
    (h : gSemCheck atoms.length Γ Δ sigs atoms.length 0 (fun _ => false) = true) :
    P (Γ.map (gForm P atoms)) (Δ.map (gForm P atoms)) := by
  have h1 := gSemBuild atoms Γ Δ lems atoms.length 0 (fun _ => false) (by omega) h
  simpa [gLits] using h1

/-- Heterogeneous list of derived facts `Γ ⇒ [a]`, one per formula of a hypothesis list. -/
inductive GFacts (P : List F → List F → Type) [GentzenPropOps F P] (Γ : List F) : List F → Type where
  | nil : GFacts P Γ []
  | cons {a : F} {as : List F} : P Γ [a] → GFacts P Γ as → GFacts P Γ (a :: as)

private def gDeriveAux {Γ Δ : List F} : {As : List F} → GFacts P Γ As → P (As ++ Γ) Δ → P Γ Δ
  | _, .nil, h => h
  | _, .cons (a := a) p ps, h =>
      gDeriveAux ps (GentzenPropOps.cut a
        (gSubsetSeq (fun _ hx => List.mem_append_right _ hx)
          (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self) p) h)

/-- Multi-cut: from facts `Γ ⇒ [aᵢ]` and an entailment `[a₁, …, a_m] ⇒ Δ`, derive `Γ ⇒ Δ`. -/
def gDerive {Γ Δ As : List F} (fs : GFacts P Γ As) (t : P As Δ) : P Γ Δ :=
  gDeriveAux fs (gSubsetSeq (fun _ hx => List.mem_append_left _ hx) (fun _ hx => hx) t)

end GSem

/-! ## Section B: Formula Reification and Arithmetic Helpers for `V0Mod2Proof` -/

/-- Shorthand for `Σ^B_0[2]` formulas. -/
abbrev M2Form := SigmaB0ModPForm 2

/-- Position (offset by `i`) of the first occurrence of `φ` in an atom list. -/
def m2FindAtom (φ : M2Form) : List M2Form → Nat → Option Nat
  | [], _ => none
  | a :: as, i => if a = φ then some i else m2FindAtom φ as (i + 1)

private theorem m2FindAtom_spec (φ d : M2Form) : ∀ (as : List M2Form) (i j : Nat),
    m2FindAtom φ as i = some j → i ≤ j ∧ as.getD (j - i) d = φ
  | [], _, _, h => by cases h
  | a :: as, i, j, h => by
      dsimp only [m2FindAtom] at h
      by_cases ha : a = φ
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨Nat.le_refl _, by simp [ha]⟩
      · simp only [ha, ↓reduceIte] at h
        have ih := m2FindAtom_spec φ d as (i + 1) j h
        refine ⟨by omega, ?_⟩
        have hji : j - i = (j - (i + 1)) + 1 := by omega
        rw [hji, List.getD_cons_succ]; exact ih.2

/-- Use the atom index of `φ` when it is listed in `atoms`, else the alternative reification. -/
def m2AtomOr (atoms : List M2Form) (φ : M2Form) (alt : Option (GProp Nat)) : Option (GProp Nat) :=
  match m2FindAtom φ atoms 0 with
  | some i => some (.atom i)
  | none => alt

/-- Reify a formula as a `GProp Nat` over the given atom list: listed (sub)formulas become atoms,
other formulas are decomposed along `¬`, `∧`, `∨`, and constants. -/
def m2Reify (atoms : List M2Form) : M2Form → Option (GProp Nat)
  | .const b => m2AtomOr atoms (.const b) (some (.const b))
  | .neg a => m2AtomOr atoms (.neg a) ((m2Reify atoms a).map GProp.neg)
  | .and a b => m2AtomOr atoms (.and a b)
      (match m2Reify atoms a, m2Reify atoms b with
        | some x, some y => some (.and x y)
        | _, _ => none)
  | .or a b => m2AtomOr atoms (.or a b)
      (match m2Reify atoms a, m2Reify atoms b with
        | some x, some y => some (.or x y)
        | _, _ => none)
  | φ => m2AtomOr atoms φ none

private theorem m2AtomOr_spec {atoms : List M2Form} {φ : M2Form} {alt : Option (GProp Nat)} {g : GProp Nat}
    (h : m2AtomOr atoms φ alt = some g) (halt : alt = some g → gForm V0Mod2Proof atoms g = φ) :
    gForm V0Mod2Proof atoms g = φ := by
  dsimp only [m2AtomOr] at h
  cases hf : m2FindAtom φ atoms 0 with
  | some i =>
      rw [hf] at h; cases h
      exact (m2FindAtom_spec φ _ atoms 0 i hf).2
  | none => rw [hf] at h; exact halt h

private theorem m2Reify_spec (atoms : List M2Form) : ∀ (φ : M2Form) (g : GProp Nat),
    m2Reify atoms φ = some g → gForm V0Mod2Proof atoms g = φ
  | .const b, g, h => m2AtomOr_spec h fun h' => by cases h'; rfl
  | .neg a, g, h => m2AtomOr_spec h fun h' => by
      cases ha : m2Reify atoms a with
      | none => rw [ha] at h'; cases h'
      | some x => rw [ha] at h'; cases h'; exact congrArg SigmaB0ModPForm.neg (m2Reify_spec atoms a x ha)
  | .and a b, g, h => m2AtomOr_spec h fun h' => by
      cases ha : m2Reify atoms a with
      | none => rw [ha] at h'; cases h'
      | some x =>
          cases hb : m2Reify atoms b with
          | none => rw [ha, hb] at h'; cases h'
          | some y =>
              rw [ha, hb] at h'; cases h'
              exact congrArg₂ SigmaB0ModPForm.and (m2Reify_spec atoms a x ha) (m2Reify_spec atoms b y hb)
  | .or a b, g, h => m2AtomOr_spec h fun h' => by
      cases ha : m2Reify atoms a with
      | none => rw [ha] at h'; cases h'
      | some x =>
          cases hb : m2Reify atoms b with
          | none => rw [ha, hb] at h'; cases h'
          | some y =>
              rw [ha, hb] at h'; cases h'
              exact congrArg₂ SigmaB0ModPForm.or (m2Reify_spec atoms a x ha) (m2Reify_spec atoms b y hb)
  | .eq _ _, g, h | .le _ _, g, h | .lt _ _, g, h | .mem _ _, g, h | .bAll _ _ _, g, h | .bEx _ _ _, g, h
  | .modP_zero _ _ _, g, h => m2AtomOr_spec h fun h' => by cases h'

/-- Reify a list of formulas. -/
def m2ReifyList (atoms : List M2Form) : List M2Form → Option (List (GProp Nat))
  | [] => some []
  | φ :: φs =>
      match m2Reify atoms φ, m2ReifyList atoms φs with
      | some g, some gs => some (g :: gs)
      | _, _ => none

private theorem m2ReifyList_spec (atoms : List M2Form) : ∀ (φs : List M2Form) (gs : List (GProp Nat)),
    m2ReifyList atoms φs = some gs → gs.map (gForm V0Mod2Proof atoms) = φs
  | [], gs, h => by cases h; rfl
  | φ :: φs, gs, h => by
      dsimp only [m2ReifyList] at h
      cases hg : m2Reify atoms φ with
      | none => rw [hg] at h; cases h
      | some g =>
          cases hgs : m2ReifyList atoms φs with
          | none => rw [hg, hgs] at h; cases h
          | some gs' =>
              rw [hg, hgs] at h; cases h
              rw [List.map_cons, m2Reify_spec atoms φ g hg, m2ReifyList_spec atoms φs gs' hgs]

/-- Combined reification and truth-table check for a `V0Mod2Proof` sequent. -/
def m2SemCheck (atoms : List M2Form) (sigs : List (List Nat × List Nat)) (Γ Δ : List M2Form) : Bool :=
  match m2ReifyList atoms Γ, m2ReifyList atoms Δ with
  | some Γ', some Δ' => gSemCheck atoms.length Γ' Δ' sigs atoms.length 0 (fun _ => false)
  | _, _ => false

/-- **Propositional automation for `V0Mod2Proof`:** derives `Γ ⇒ Δ` whenever the sequent is a
truth-table consequence of the auxiliary lemma sequents over the listed atoms. -/
def m2Sem (atoms : List M2Form) {sigs : List (List Nat × List Nat)} (lems : GLemmas V0Mod2Proof atoms sigs)
    (Γ Δ : List M2Form) (h : m2SemCheck atoms sigs Γ Δ = true) : V0Mod2Proof Γ Δ := by
  dsimp only [m2SemCheck] at h
  cases hΓ : m2ReifyList atoms Γ with
  | none => rw [hΓ] at h; cases h
  | some Γ' =>
      cases hΔ : m2ReifyList atoms Δ with
      | none => rw [hΓ, hΔ] at h; cases h
      | some Δ' =>
          rw [hΓ, hΔ] at h
          have p := gSem (P := V0Mod2Proof) atoms lems Γ' Δ' h
          rwa [m2ReifyList_spec atoms Γ Γ' hΓ, m2ReifyList_spec atoms Δ Δ' hΔ] at p

/-! ## Section C: `V⁰(2) ⊢ DJCT_set` (Theorem 3.3) via a Direct Column-Parity Sweep -/

-- Closes the semantic side goal of an arithmetic-atom sequent with `omega`.
local macro "m2_arith" : tactic =>
  `(tactic| (
    intro ρ L h
    simp only [gAtomF, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.mem_cons, List.not_mem_nil, or_false, false_and, exists_false,
      or_imp, forall_and, forall_eq, false_implies, implies_true,
      or_and_right, exists_or, exists_eq_left, satModPArithAtom, decide_eq_true_eq, numConst,
      NumTerm.evalLen.eq_1, NumTerm.evalLen.eq_2, NumTerm.evalLen.eq_3,
      NumTerm.evalLen.eq_4, NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_6] at h ⊢
    all_goals omega))

-- Arithmetic lemma sequent over atom indices, for use inside `GLemmas`.
local macro "arL" : term => `(v0Mod2Arith _ _ (by decide +kernel) (by m2_arith))

private def m2Hyp {Γ : List M2Form} (φ : M2Form) (h : φ ∈ Γ) : V0Mod2Proof Γ [φ] :=
  gAxIn φ h List.mem_cons_self

private def m2ImpI {Γ : List M2Form} {A B : M2Form} (p : V0Mod2Proof (A :: Γ) [B]) : V0Mod2Proof Γ [A.imp B] :=
  gOrRBoth (P := V0Mod2Proof) (SigmaB0ModPForm.neg A) B (V0Mod2Proof.negR A p)

private def m2And1 {Γ : List M2Form} {A B : M2Form} (h : V0Mod2Proof Γ [.and A B]) : V0Mod2Proof Γ [A] :=
  mod2Cut1 h (V0Mod2Proof.andL₁ A B (V0Mod2Proof.ofV0ModP (V0ModPProof.ax A)))

private def m2And2 {Γ : List M2Form} {A B : M2Form} (h : V0Mod2Proof Γ [.and A B]) : V0Mod2Proof Γ [B] :=
  mod2Cut1 h (V0Mod2Proof.andL₂ A B (V0Mod2Proof.ofV0ModP (V0ModPProof.ax B)))

private def m2Cast {Γ : List M2Form} {A B : M2Form} (e : A = B) (h : V0Mod2Proof Γ [A]) : V0Mod2Proof Γ [B] :=
  e ▸ h

private def m2CastL {Γ : List M2Form} {A B C : M2Form} (e : A = B) (h : V0Mod2Proof (A :: Γ) [C]) :
    V0Mod2Proof (B :: Γ) [C] := e ▸ h

private def m2W {Γ : List M2Form} {A : M2Form} (h : V0Mod2Proof [] [A]) : V0Mod2Proof Γ [A] := gWeakL Γ h

private def m2Up {Γ Γ' : List M2Form} {A : M2Form} (hs : ∀ a ∈ Γ, a ∈ Γ') (h : V0Mod2Proof Γ [A]) :
    V0Mod2Proof Γ' [A] := gSubsetSeq hs (fun _ hb => hb) h

/-- Congruence fact `a = a' → (T[a] ↔ T[a'])` for the template slot variable `41`. -/
private def m2Cong (T : M2Form) (a a' : NumTerm) (A B : M2Form)
    (h : modPNoBind 41 a T = true ∧ modPNoBind 41 a' T = true)
    (eA : T.substNumRaw 41 a = A) (eB : T.substNumRaw 41 a' = B) :
    V0Mod2Proof [] [(SigmaB0ModPForm.eq a a').imp (A.iff B)] :=
  eA ▸ eB ▸ m2ImpI (mod2_eq_iff 41 a a' T h)

private abbrev nT : NumTerm := .var 1
private abbrev bN : NumTerm := .add (.var 1) .one
private abbrev x1 : NumTerm := .var 2
private abbrev y1 : NumTerm := .var 3
private abbrev x2 : NumTerm := .var 4
private abbrev y2 : NumTerm := .var 5
private abbrev cT : NumTerm := .var 30
private abbrev jT : NumTerm := .var 31
private abbrev sc (t : NumTerm) : NumTerm := .add t .one

private def eH (k : Nat) (x y : NumTerm) : M2Form := toModP 2 (hasHorizAt k nT x y)
private def eW (k : Nat) (x y : NumTerm) : M2Form := toModP 2 (hasHorizWestWith 8 k nT x y)
private def eV (k : Nat) (x y : NumTerm) : M2Form := toModP 2 (hasVertAt k nT x y)
private def eS (k : Nat) (x y : NumTerm) : M2Form := toModP 2 (hasVertSouthWith 8 k nT x y)
private def mW (x y : NumTerm) : M2Form := .modP_zero 21 y (eW 0 x (.var 21))
private def mE (x y : NumTerm) : M2Form := .modP_zero 21 y (eH 0 x (.var 21))
private def bW (x y : NumTerm) : M2Form := .modP_zero 20 y (.and (eW 1 x (.var 20)) (.neg (mW x (.var 20))))
private def bE (x y : NumTerm) : M2Form := .modP_zero 20 y (.and (eH 1 x (.var 20)) (.neg (mE x (.var 20))))

-- South-edge step `S_k(c, j + 1) ↔ V_k(c, j)`.
local macro "southStepPf" k:num j:term : term => `(
  (mod2IffOfImp
    (mod2BExLFresh 8 40 nT (.and (.eq (sc (.var 8)) (sc $j)) (eV $k cT (.var 8))) (by decide +kernel)
      (gDerive (.cons (m2Hyp _ (.tail _ (.head _)))
          (.cons (m2W (m2Cong (eV $k cT (.var 41)) (.var 40) $j _ _ (by decide +kernel) rfl rfl)) .nil))
        (m2Sem [.eq (sc (.var 40)) (sc $j), .eq (.var 40) $j, eV $k cT (.var 40), eV $k cT $j]
          (.cons (as := [0]) (bs := [1]) arL .nil) _ _ (by decide +kernel))))
    (mod2BExR 8 nT $j (.and (.eq (sc (.var 8)) (sc $j)) (eV $k cT (.var 8))) (by decide +kernel)
      (m2Sem [.le cT nT, .lt $j nT, .mem (edgeSlotTerm $k 1 nT cT $j) 0] .nil _ _ (by decide +kernel))
      (m2Sem [.eq (sc $j) (sc $j), eV $k cT $j] (.cons (as := []) (bs := [0]) arL .nil) _ _ (by decide +kernel))) :
    V0Mod2Proof [] [(eS $k cT (sc $j)).iff (eV $k cT $j)]))

-- West/east edge correspondence `W_k(c + 1, z) ↔ H_k(c, z)`.
local macro "westStepPf" k:num z:term : term => `(
  (mod2IffOfImp
    (mod2BExLFresh 8 40 nT (.and (.eq (sc (.var 8)) (sc cT)) (eH $k (.var 8) $z)) (by decide +kernel)
      (gDerive (.cons (m2Hyp _ (.tail _ (.head _)))
          (.cons (m2W (m2Cong (eH $k (.var 41) $z) (.var 40) cT _ _ (by decide +kernel) rfl rfl)) .nil))
        (m2Sem [.eq (sc (.var 40)) (sc cT), .eq (.var 40) cT, eH $k (.var 40) $z, eH $k cT $z]
          (.cons (as := [0]) (bs := [1]) arL .nil) _ _ (by decide +kernel))))
    (mod2BExR 8 nT cT (.and (.eq (sc (.var 8)) (sc cT)) (eH $k (.var 8) $z)) (by decide +kernel)
      (m2Sem [.lt cT nT, .le $z nT, .mem (edgeSlotTerm $k 0 nT cT $z) 0] .nil _ _ (by decide +kernel))
      (m2Sem [.eq (sc cT) (sc cT), eH $k cT $z] (.cons (as := []) (bs := [0]) arL .nil) _ _ (by decide +kernel))) :
    V0Mod2Proof [] [(eW $k (sc cT) $z).iff (eH $k cT $z)]))

-- `MOD₂` step for the blue east prefix parity at `(c, j)`.
local macro "stepMEPf" c:term:max j:term:max : term => `(
  (m2Cast (by decide +kernel) (mod2StepRaw 21 $j (eH 0 $c (.var 21)) (by decide +kernel)) :
    V0Mod2Proof [] [(mE $c (sc $j)).iff ((mE $c $j).xorForm (eH 0 $c $j))]))

private def southStep0 : V0Mod2Proof [] [(eS 0 cT (sc jT)).iff (eV 0 cT jT)] := southStepPf 0 jT
private def southStep1 : V0Mod2Proof [] [(eS 1 cT (sc jT)).iff (eV 1 cT jT)] := southStepPf 1 jT
private def southStepN : V0Mod2Proof [] [(eS 1 cT bN).iff (eV 1 cT nT)] := southStepPf 1 nT
private def stepME : V0Mod2Proof [] [(mE cT (sc jT)).iff ((mE cT jT).xorForm (eH 0 cT jT))] := stepMEPf cT jT

private def stepMW : V0Mod2Proof [] [(mW cT (sc jT)).iff ((mW cT jT).xorForm (eW 0 cT jT))] :=
  m2Cast (by decide +kernel) (mod2StepRaw 21 jT (eW 0 cT (.var 21)) (by decide +kernel))

private def stepBE : V0Mod2Proof []
    [(bE cT (sc jT)).iff ((bE cT jT).xorForm (.and (eH 1 cT jT) (.neg (mE cT jT))))] :=
  m2Cast (by decide +kernel)
    (mod2StepRaw 20 jT (.and (eH 1 cT (.var 20)) (.neg (mE cT (.var 20)))) (by decide +kernel))

private def stepBW : V0Mod2Proof []
    [(bW cT (sc jT)).iff ((bW cT jT).xorForm (.and (eW 1 cT jT) (.neg (mW cT jT))))] :=
  m2Cast (by decide +kernel)
    (mod2StepRaw 20 jT (.and (eW 1 cT (.var 20)) (.neg (mW cT (.var 20)))) (by decide +kernel))

/-- No south edge enters row `0`. -/
private def southZero : V0Mod2Proof [] [.neg (eS 0 cT .zero)] :=
  V0Mod2Proof.negR _ (gCutSelf (.const false)
    (mod2BExLFresh 8 40 nT (.and (.eq (sc (.var 8)) .zero) (eV 0 cT (.var 8))) (by decide +kernel)
      (gDerive (.cons (m2Hyp _ (.tail _ (.head _))) .nil)
        (m2Sem [.eq (sc (.var 40)) .zero, eV 0 cT (.var 40)] (.cons (as := [0]) (bs := []) arL .nil) _ _
          (by decide +kernel))))
    (gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h) (V0Mod2Proof.ofV0ModP V0ModPProof.constFalseL)))

/-- `MOD₂` of the constantly false predicate holds below `n + 1`. -/
private def modFalseBN : V0Mod2Proof [] [.modP_zero 20 bN (.const false)] :=
  m2Cast (by decide +kernel) (mod2Ind 41 bN (.modP_zero 20 (.var 41) (.const false)) (fun _ h => by cases h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m2Cast (by decide +kernel) (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroEmpty 20 (.const false))))
    (m2Cast (by decide +kernel) (gDerive
      (.cons (m2Hyp (.modP_zero 20 (.var 41) (.const false)) (.head _))
        (.cons (mod2Cut1 (m2Sem [.modP_zero 20 (.var 41) (.const false)] .nil _
            [.neg ((SigmaB0ModPForm.const false).substNum 20 (.var 41))]
            (by decide +kernel))
          (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroStepFalse 20 (.var 41) (.const false)))) .nil))
      (m2Sem [.modP_zero 20 (.var 41) (.const false), .modP_zero 20 (sc (.var 41)) (.const false)] .nil _
        [.modP_zero 20 (sc (.var 41)) (.const false)] (by decide +kernel)))))

/-- No red east edge leaves the last vertex column: the east odd-edge parity at `x = n` is even. -/
private def bEn : V0Mod2Proof [] [bE nT bN] :=
  gDerive (.cons modFalseBN (.cons (v0Mod2_modPZeroExt_iff (x := 20) (b := bN)
      (φ := .and (eH 1 nT (.var 20)) (.neg (mE nT (.var 20)))) (ψ := .const false)
      ⟨by decide +kernel, fun _ h => by cases h⟩
      (m2Sem [.lt (.var 20) bN, .lt nT nT, .le (.var 20) nT, .mem (edgeSlotTerm 1 0 nT nT (.var 20)) 0,
          mE nT (.var 20)] (.cons (as := [1]) (bs := []) arL .nil) _ _ (by decide +kernel))) .nil))
    (m2Sem [bE nT bN, .modP_zero 20 bN (.const false)] .nil _ _ (by decide +kernel))

/-- No red west edge enters the first vertex column: the west odd-edge parity at `x = 0` is even. -/
private def bW0 : V0Mod2Proof [] [bW .zero bN] :=
  gDerive (.cons modFalseBN (.cons (v0Mod2_modPZeroExt_iff (x := 20) (b := bN)
      (φ := .and (eW 1 .zero (.var 20)) (.neg (mW .zero (.var 20)))) (ψ := .const false)
      ⟨by decide +kernel, fun _ h => by cases h⟩
      (gDerive (.cons (m2W (m2ImpI (mod2BExLFresh 8 40 nT
          (.and (.eq (sc (.var 8)) .zero) (eH 1 (.var 8) (.var 20))) (Δ := [.const false]) (by decide +kernel)
          (gDerive (.cons (m2Hyp _ (.tail _ (.head _))) .nil)
            (m2Sem [.eq (sc (.var 40)) .zero, eH 1 (.var 40) (.var 20)]
              (.cons (as := [0]) (bs := []) arL .nil) _ _ (by decide +kernel)))))) .nil)
        (m2Sem [eW 1 .zero (.var 20), mW .zero (.var 20)] .nil _ _ (by decide +kernel)))) .nil))
    (m2Sem [bW .zero bN, .modP_zero 20 bN (.const false)] .nil _ _ (by decide +kernel))

/-- The west odd-edge parity of vertex column `c + 1` equals the east odd-edge parity of column `c`. -/
private def extWE : V0Mod2Proof [] [(bW (sc cT) bN).iff (bE cT bN)] :=
  v0Mod2_modPZeroExt_iff (x := 20) (b := bN)
    (φ := .and (eW 1 (sc cT) (.var 20)) (.neg (mW (sc cT) (.var 20))))
    (ψ := .and (eH 1 cT (.var 20)) (.neg (mE cT (.var 20)))) ⟨by decide +kernel, fun _ h => by cases h⟩
    (gDerive (.cons (m2W (westStepPf 1 (.var 20)))
        (.cons (v0Mod2_modPZeroExt_iff (x := 21) (b := .var 20) (φ := eW 0 (sc cT) (.var 21))
          (ψ := eH 0 cT (.var 21)) ⟨by decide +kernel, by decide +kernel⟩ (m2W (westStepPf 0 (.var 21)))) .nil))
      (m2Sem [eW 1 (sc cT) (.var 20), eH 1 cT (.var 20), mW (sc cT) (.var 20), mE cT (.var 20)] .nil _ _
        (by decide +kernel)))

-- Structural `modPNoBind` helpers to avoid exponentially expanding `iff`/`xorForm` inside `decide`.
private theorem modPNoBind_neg_val (x : Nat) (s : NumTerm) (a : M2Form) :
    modPNoBind x s (.neg a) = modPNoBind x s a := rfl

private theorem modPNoBind_and_of {x : Nat} {s : NumTerm} {a b : M2Form}
    (ha : modPNoBind x s a = true) (hb : modPNoBind x s b = true) :
    modPNoBind x s (.and a b) = true := by
  simp only [modPNoBind, ha, hb, Bool.and_self]

private theorem modPNoBind_or_of {x : Nat} {s : NumTerm} {a b : M2Form}
    (ha : modPNoBind x s a = true) (hb : modPNoBind x s b = true) :
    modPNoBind x s (.or a b) = true := by
  simp only [modPNoBind, ha, hb, Bool.and_self]

private theorem modPNoBind_imp_of {x : Nat} {s : NumTerm} {a b : M2Form}
    (ha : modPNoBind x s a = true) (hb : modPNoBind x s b = true) :
    modPNoBind x s (a.imp b) = true :=
  modPNoBind_or_of ha hb

private theorem modPNoBind_iff_of {x : Nat} {s : NumTerm} {a b : M2Form}
    (ha : modPNoBind x s a = true) (hb : modPNoBind x s b = true) :
    modPNoBind x s (a.iff b) = true :=
  modPNoBind_and_of (modPNoBind_imp_of ha hb) (modPNoBind_imp_of hb ha)

private theorem modPNoBind_xor_of {x : Nat} {s : NumTerm} {a b : M2Form}
    (ha : modPNoBind x s a = true) (hb : modPNoBind x s b = true) :
    modPNoBind x s (a.xorForm b) = true :=
  modPNoBind_or_of (modPNoBind_and_of ha hb) (modPNoBind_and_of ha hb)

private theorem substNumRaw_imp {p v : Nat} (s : NumTerm) (a b : SigmaB0ModPForm p) :
    (a.imp b).substNumRaw v s = (a.substNumRaw v s).imp (b.substNumRaw v s) := rfl

private theorem substNumRaw_iff {p v : Nat} (s : NumTerm) (a b : SigmaB0ModPForm p) :
    (a.iff b).substNumRaw v s = (a.substNumRaw v s).iff (b.substNumRaw v s) := rfl

private theorem substNumRaw_xorForm {p v : Nat} (s : NumTerm) (a b : SigmaB0ModPForm p) :
    (a.xorForm b).substNumRaw v s = (a.substNumRaw v s).xorForm (b.substNumRaw v s) := rfl

private theorem modPAlphaEquiv_and_of {ps : List (Nat × Nat)} {a₁ a₂ b₁ b₂ : M2Form}
    (ha : modPAlphaEquiv ps a₁ a₂ = true) (hb : modPAlphaEquiv ps b₁ b₂ = true) :
    modPAlphaEquiv ps (a₁.and b₁) (a₂.and b₂) = true := by
  simp only [modPAlphaEquiv, ha, hb, Bool.and_self]

private theorem modPAlphaEquiv_or_of {ps : List (Nat × Nat)} {a₁ a₂ b₁ b₂ : M2Form}
    (ha : modPAlphaEquiv ps a₁ a₂ = true) (hb : modPAlphaEquiv ps b₁ b₂ = true) :
    modPAlphaEquiv ps (a₁.or b₁) (a₂.or b₂) = true := by
  simp only [modPAlphaEquiv, ha, hb, Bool.and_self]

private theorem modPAlphaEquiv_imp_of {ps : List (Nat × Nat)} {a₁ a₂ b₁ b₂ : M2Form}
    (ha : modPAlphaEquiv ps a₁ a₂ = true) (hb : modPAlphaEquiv ps b₁ b₂ = true) :
    modPAlphaEquiv ps (a₁.imp b₁) (a₂.imp b₂) = true :=
  modPAlphaEquiv_or_of ha hb

private theorem modPAlphaEquiv_iff_of {ps : List (Nat × Nat)} {a₁ a₂ b₁ b₂ : M2Form}
    (ha : modPAlphaEquiv ps a₁ a₂ = true) (hb : modPAlphaEquiv ps b₁ b₂ = true) :
    modPAlphaEquiv ps (a₁.iff b₁) (a₂.iff b₂) = true :=
  modPAlphaEquiv_and_of (modPAlphaEquiv_imp_of ha hb) (modPAlphaEquiv_imp_of hb ha)

private theorem modPAlphaEquiv_xor_of {ps : List (Nat × Nat)} {a₁ a₂ b₁ b₂ : M2Form}
    (ha : modPAlphaEquiv ps a₁ a₂ = true) (hb : modPAlphaEquiv ps b₁ b₂ = true) :
    modPAlphaEquiv ps (a₁.xorForm b₁) (a₂.xorForm b₂) = true :=
  modPAlphaEquiv_or_of (modPAlphaEquiv_and_of ha hb) (modPAlphaEquiv_and_of ha hb)

private def m2SemIdx (atoms : List M2Form) (Γ Δ : List (GProp Nat))
    (h : gSemCheck atoms.length Γ Δ [] atoms.length 0 (fun _ => false) = true) :
    V0Mod2Proof (Γ.map (gForm V0Mod2Proof atoms)) (Δ.map (gForm V0Mod2Proof atoms)) :=
  gSem (P := V0Mod2Proof) atoms .nil Γ Δ h

-- No red south edge enters row `0`.
private def southZero1 : V0Mod2Proof [] [.neg (eS 1 cT .zero)] :=
  V0Mod2Proof.negR _ (gCutSelf (.const false)
    (mod2BExLFresh 8 40 nT (.and (.eq (sc (.var 8)) .zero) (eV 1 cT (.var 8))) (by decide +kernel)
      (gDerive (.cons (m2Hyp _ (.tail _ (.head _))) .nil)
        (m2Sem [.eq (sc (.var 40)) .zero, eV 1 cT (.var 40)] (.cons (as := [0]) (bs := []) arL .nil)
          [(SigmaB0ModPForm.eq (sc (.var 40)) .zero).and (eV 1 cT (.var 40))] [.const false] (by decide +kernel))))
    (gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h) (V0Mod2Proof.ofV0ModP V0ModPProof.constFalseL)))

-- No red vertical edge exits row `n`: `¬ eV 1 cT nT`.
private def vertN : V0Mod2Proof [] [.neg (eV 1 cT nT)] :=
  V0Mod2Proof.negR (eV 1 cT nT)
    (m2Sem [SigmaB0ModPForm.le cT nT, SigmaB0ModPForm.lt nT nT,
        SigmaB0ModPForm.mem (edgeSlotTerm 1 1 nT cT nT) 0]
      (.cons (as := [1]) (bs := []) arL .nil) [eV 1 cT nT] [] (by decide +kernel))

private def m2AndImpI {Γ : List M2Form} {A B C : M2Form}
    (h : V0Mod2Proof (A :: B :: Γ) [C]) : V0Mod2Proof Γ [(SigmaB0ModPForm.and A B).imp C] :=
  m2ImpI (gAndLBoth A B h)

private abbrev curveBAll : M2Form :=
  toModP 2 (.bAll 6 bN (.bAll 7 bN (.or (degZeroAtWith 8 0 nT (.var 6) (.var 7))
    (degTwoAtWith 8 0 nT (.var 6) (.var 7)))))

private abbrev connRAll : M2Form :=
  toModP 2 (.bAll 6 bN (.bAll 7 bN (.or (.or (.and (.eq (.var 6) x1) (.eq (.var 7) y1))
    (.and (.eq (.var 6) x2) (.eq (.var 7) y2)))
    (.or (degZeroAtWith 8 1 nT (.var 6) (.var 7)) (degTwoAtWith 8 1 nT (.var 6) (.var 7))))))

private abbrev notInter : M2Form := toModP 2 (.neg (intersectsBRForm nT))
private abbrev neP12 : M2Form := toModP 2 (.neg (.and (.eq x1 x2) (.eq y1 y2)))
private def degOneR (x y : NumTerm) : M2Form := toModP 2 (degOneAtWith 8 1 nT x y)
private abbrev p1Here : M2Form := SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT x1) (SigmaB0ModPForm.eq jT y1)
private abbrev p2Here : M2Form := SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT x2) (SigmaB0ModPForm.eq jT y2)

-- Blue even-degree parity at `(cT, jT)` instantiated from `curveBAll`.
private def instCurveB :
    V0Mod2Proof [curveBAll, .lt cT bN, .lt jT bN]
      [((eH 0 cT jT).xorForm (eW 0 cT jT)).iff ((eV 0 cT jT).xorForm (eS 0 cT jT))] :=
  let bBody := toModP 2 (.bAll 7 bN (.or (degZeroAtWith 8 0 nT (.var 6) (.var 7))
    (degTwoAtWith 8 0 nT (.var 6) (.var 7))))
  let bBody2 := toModP 2 (.or (degZeroAtWith 8 0 nT cT (.var 7)) (degTwoAtWith 8 0 nT cT (.var 7)))
  let h1 : V0Mod2Proof [curveBAll, .lt cT bN, .lt jT bN] [.bAll 7 bN bBody2] :=
    m2Cast (by decide +kernel) (mod2BAllL 6 bN cT bBody (by decide +kernel)
      (m2Hyp (.lt cT bN) (.tail _ (.head _))) (m2Hyp curveBAll (.head _)))
  let bRes := toModP 2 (.or (degZeroAtWith 8 0 nT cT jT) (degTwoAtWith 8 0 nT cT jT))
  let h2 : V0Mod2Proof [curveBAll, .lt cT bN, .lt jT bN] [bRes] :=
    m2Cast (by decide +kernel) (mod2BAllL 7 bN jT bBody2 (by decide +kernel)
      (m2Hyp (.lt jT bN) (.tail _ (.tail _ (.head _)))) h1)
  mod2Cut1 h2 (mod2DegEvenParity (hasHorizAt 0 nT cT jT) (hasHorizWest 0 nT cT jT)
    (hasVertAt 0 nT cT jT) (hasVertSouth 0 nT cT jT))

-- Red degree `0` or `2` parity outside `{p1, p2}` at `(cT, jT)`.
private def instRedEven :
    V0Mod2Proof [connRAll, .lt cT bN, .lt jT bN]
      [.or (.or p1Here p2Here) (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff ((eV 1 cT jT).xorForm (eS 1 cT jT)))] :=
  let rBody := toModP 2 (.bAll 7 bN (.or (.or (.and (.eq (.var 6) x1) (.eq (.var 7) y1))
    (.and (.eq (.var 6) x2) (.eq (.var 7) y2)))
    (.or (degZeroAtWith 8 1 nT (.var 6) (.var 7)) (degTwoAtWith 8 1 nT (.var 6) (.var 7)))))
  let rBody2 := toModP 2 (.or (.or (.and (.eq cT x1) (.eq (.var 7) y1))
    (.and (.eq cT x2) (.eq (.var 7) y2)))
    (.or (degZeroAtWith 8 1 nT cT (.var 7)) (degTwoAtWith 8 1 nT cT (.var 7))))
  let h1 : V0Mod2Proof [connRAll, .lt cT bN, .lt jT bN] [.bAll 7 bN rBody2] :=
    m2Cast (by decide +kernel) (mod2BAllL 6 bN cT rBody (by decide +kernel)
      (m2Hyp (.lt cT bN) (.tail _ (.head _))) (m2Hyp connRAll (.head _)))
  let deg02 := toModP 2 (.or (degZeroAtWith 8 1 nT cT jT) (degTwoAtWith 8 1 nT cT jT))
  let h2 : V0Mod2Proof [connRAll, .lt cT bN, .lt jT bN] [.or (.or p1Here p2Here) deg02] :=
    m2Cast (by decide +kernel) (mod2BAllL 7 bN jT rBody2 (by decide +kernel)
      (m2Hyp (.lt jT bN) (.tail _ (.tail _ (.head _)))) h1)
  let ev := mod2DegEvenParity (hasHorizAt 1 nT cT jT) (hasHorizWest 1 nT cT jT)
    (hasVertAt 1 nT cT jT) (hasVertSouth 1 nT cT jT)
  let rhs := ((eH 1 cT jT).xorForm (eW 1 cT jT)).iff ((eV 1 cT jT).xorForm (eS 1 cT jT))
  let hLeft : V0Mod2Proof [.or p1Here p2Here, connRAll, .lt cT bN, .lt jT bN] [.or (.or p1Here p2Here) rhs] :=
    V0Mod2Proof.orR₁ _ rhs (m2Hyp (SigmaB0ModPForm.or p1Here p2Here) (.head _))
  let hRight : V0Mod2Proof [deg02, connRAll, .lt cT bN, .lt jT bN] [.or (.or p1Here p2Here) rhs] :=
    V0Mod2Proof.orR₂ (.or p1Here p2Here) rhs (gSubsetSeq
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) (fun _ h => h) ev)
  gCutSelf ((SigmaB0ModPForm.or p1Here p2Here).or deg02) h2
    (V0Mod2Proof.orL (.or p1Here p2Here) deg02 hLeft hRight)

-- Red degree `1` parity at `(cT, jT)` when `(cT, jT) = (xa, ya)` (closed macro).
local macro "instRedEndMac" xa:term:max ya:term:max : term => `(
  let hX : V0Mod2Proof [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya, degOneR $xa $ya]
      [(SigmaB0ModPForm.eq cT $xa).imp ((degOneR cT jT).iff (degOneR $xa jT))] :=
    m2W (m2Cong (degOneR (.var 41) jT) cT $xa (degOneR cT jT) (degOneR $xa jT)
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)
  let hY : V0Mod2Proof [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya, degOneR $xa $ya]
      [(SigmaB0ModPForm.eq jT $ya).imp ((degOneR $xa jT).iff (degOneR $xa $ya))] :=
    m2W (m2Cong (degOneR $xa (.var 41)) jT $ya (degOneR $xa jT) (degOneR $xa $ya)
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)
  (m2AndImpI (mod2Cut1
    (gDerive (.cons (m2Hyp (SigmaB0ModPForm.eq cT $xa) (.head _))
        (.cons (m2Hyp (SigmaB0ModPForm.eq jT $ya) (.tail _ (.head _)))
          (.cons (m2Hyp (degOneR $xa $ya) (.tail _ (.tail _ (.head _))))
            (.cons hX (.cons hY .nil)))))
      (m2Sem [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya,
          degOneR $xa $ya, degOneR $xa jT, degOneR cT jT] .nil
        [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya, degOneR $xa $ya,
          (SigmaB0ModPForm.eq cT $xa).imp ((degOneR cT jT).iff (degOneR $xa jT)),
          (SigmaB0ModPForm.eq jT $ya).imp ((degOneR $xa jT).iff (degOneR $xa $ya))]
        [degOneR cT jT] (by decide +kernel)))
    (mod2DegOneParity (hasHorizAt 1 nT cT jT) (hasHorizWest 1 nT cT jT)
      (hasVertAt 1 nT cT jT) (hasVertSouth 1 nT cT jT))) :
    V0Mod2Proof [degOneR $xa $ya]
      [(SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT $xa) (SigmaB0ModPForm.eq jT $ya)).imp
        (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff (.neg ((eV 1 cT jT).xorForm (eS 1 cT jT))))]))

private def instRedEnd1 :
    V0Mod2Proof [degOneR x1 y1]
      [p1Here.imp (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff (.neg ((eV 1 cT jT).xorForm (eS 1 cT jT))))] :=
  instRedEndMac x1 y1

private def instRedEnd2 :
    V0Mod2Proof [degOneR x2 y2]
      [p2Here.imp (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff (.neg ((eV 1 cT jT).xorForm (eS 1 cT jT))))] :=
  instRedEndMac x2 y2

-- Blue prefix parity congruence `(cT = xa ∧ jT = ya) → (mE cT jT ↔ mE xa ya)` (closed macro).
local macro "instCongMEMac" xa:term:max ya:term:max : term => `(
  let hX : V0Mod2Proof [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya]
      [(SigmaB0ModPForm.eq cT $xa).imp ((mE cT jT).iff (mE $xa jT))] :=
    m2W (m2Cong (mE (.var 41) jT) cT $xa (mE cT jT) (mE $xa jT) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)
  let hY : V0Mod2Proof [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya]
      [(SigmaB0ModPForm.eq jT $ya).imp ((mE $xa jT).iff (mE $xa $ya))] :=
    m2W (m2Cong (mE $xa (.var 41)) jT $ya (mE $xa jT) (mE $xa $ya) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)
  (m2AndImpI (gDerive (.cons (m2Hyp (SigmaB0ModPForm.eq cT $xa) (.head _))
      (.cons (m2Hyp (SigmaB0ModPForm.eq jT $ya) (.tail _ (.head _))) (.cons hX (.cons hY .nil))))
    (m2Sem [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya, mE cT jT, mE $xa jT, mE $xa $ya] .nil
      [SigmaB0ModPForm.eq cT $xa, SigmaB0ModPForm.eq jT $ya,
        (SigmaB0ModPForm.eq cT $xa).imp ((mE cT jT).iff (mE $xa jT)),
        (SigmaB0ModPForm.eq jT $ya).imp ((mE $xa jT).iff (mE $xa $ya))]
      [(mE cT jT).iff (mE $xa $ya)] (by decide +kernel))) :
    V0Mod2Proof []
      [(SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT $xa) (SigmaB0ModPForm.eq jT $ya)).imp
        ((mE cT jT).iff (mE $xa $ya))]))

-- Disjointness at `(cT, jT)` instantiated from `notInter`.
private def instNI :
    V0Mod2Proof [notInter, .lt cT bN, .lt jT bN]
      [.neg (.and (toModP 2 (degGeOneAtWith 8 0 nT cT jT)) (toModP 2 (degGeOneAtWith 8 1 nT cT jT)))] :=
  let ge0 := toModP 2 (degGeOneAtWith 8 0 nT cT jT)
  let ge1 := toModP 2 (degGeOneAtWith 8 1 nT cT jT)
  let body67 := toModP 2 (.and (degGeOneAtWith 8 0 nT (.var 6) (.var 7))
    (degGeOneAtWith 8 1 nT (.var 6) (.var 7)))
  let body7 := toModP 2 (.and (degGeOneAtWith 8 0 nT cT (.var 7))
    (degGeOneAtWith 8 1 nT cT (.var 7)))
  let inter := toModP 2 (intersectsBRForm nT)
  let h7 : V0Mod2Proof [.and ge0 ge1, notInter, .lt cT bN, .lt jT bN] [.bEx 7 bN body7] :=
    mod2BExR 7 bN jT body7 (by decide +kernel) (m2Hyp (.lt jT bN) (.tail _ (.tail _ (.tail _ (.head _)))))
      (m2Cast (by decide +kernel) (m2Hyp (.and ge0 ge1) (.head _)) :
        V0Mod2Proof _ [body7.substNumRaw 7 jT])
  let h6 : V0Mod2Proof [.and ge0 ge1, notInter, .lt cT bN, .lt jT bN] [inter] :=
    mod2BExR 6 bN cT (.bEx 7 bN body67) (by decide +kernel) (m2Hyp (.lt cT bN) (.tail _ (.tail _ (.head _))))
      (m2Cast (by decide +kernel) h7 :
        V0Mod2Proof _ [(SigmaB0ModPForm.bEx 7 bN body67).substNumRaw 6 cT])
  let hNeg : V0Mod2Proof [inter, .and ge0 ge1, notInter, .lt cT bN, .lt jT bN] [] :=
    gSubsetSeq (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self)
      (fun _ h => h) (V0Mod2Proof.negL inter (V0Mod2Proof.ofV0ModP (V0ModPProof.ax inter)))
  V0Mod2Proof.negR (.and ge0 ge1) (V0Mod2Proof.cut inter h6 hNeg)

private def invF (c j : NumTerm) : M2Form :=
  (SigmaB0ModPForm.and (SigmaB0ModPForm.and (SigmaB0ModPForm.eq c x1) (SigmaB0ModPForm.lt y1 j))
      (SigmaB0ModPForm.neg (mE x1 y1))).xorForm
    (SigmaB0ModPForm.and (SigmaB0ModPForm.and (SigmaB0ModPForm.eq c x2) (SigmaB0ModPForm.lt y2 j))
      (SigmaB0ModPForm.neg (mE x2 y2)))

private def invI1 (c j : NumTerm) : M2Form :=
  ((mE c j).xorForm (mW c j)).iff (eS 0 c j)

private def invI2LHS (c j : NumTerm) : M2Form :=
  ((bE c j).xorForm (bW c j)).xorForm (.and (eS 1 c j) (.neg (mE c j)))

private def invI2 (c j : NumTerm) : M2Form :=
  (invI2LHS c j).iff (invF c j)

private def innerInv (j : NumTerm) : M2Form :=
  .imp (.le j bN) (.and (invI1 cT j) (invI2 cT j))

private theorem innerInv_noBind (s : NumTerm)
    (h1 : modPNoBind 31 s (mE cT jT) = true) (h2 : modPNoBind 31 s (mW cT jT) = true)
    (h3 : modPNoBind 31 s (eS 0 cT jT) = true) (h4 : modPNoBind 31 s (eS 1 cT jT) = true)
    (h5 : modPNoBind 31 s (bE cT jT) = true) (h6 : modPNoBind 31 s (bW cT jT) = true)
    (h7 : modPNoBind 31 s (mE x1 y1) = true) (h8 : modPNoBind 31 s (mE x2 y2) = true) :
    modPNoBind 31 s (innerInv jT) = true :=
  modPNoBind_imp_of rfl (modPNoBind_and_of
    (modPNoBind_iff_of (modPNoBind_xor_of h1 h2) h3)
    (modPNoBind_iff_of (modPNoBind_xor_of (modPNoBind_xor_of h5 h6) (modPNoBind_and_of h4 h1))
      (modPNoBind_xor_of (modPNoBind_and_of (modPNoBind_and_of rfl rfl) h7)
        (modPNoBind_and_of (modPNoBind_and_of rfl rfl) h8))))

private theorem innerInv_subst (t : NumTerm)
    (h1 : (mE cT jT).substNumRaw 31 t = mE cT t) (h2 : (mW cT jT).substNumRaw 31 t = mW cT t)
    (h3 : (eS 0 cT jT).substNumRaw 31 t = eS 0 cT t) (h4 : (eS 1 cT jT).substNumRaw 31 t = eS 1 cT t)
    (h5 : (bE cT jT).substNumRaw 31 t = bE cT t) (h6 : (bW cT jT).substNumRaw 31 t = bW cT t)
    (h7 : (mE x1 y1).substNumRaw 31 t = mE x1 y1) (h8 : (mE x2 y2).substNumRaw 31 t = mE x2 y2) :
    (innerInv jT).substNumRaw 31 t = innerInv t := by
  have hLe : (SigmaB0ModPForm.le (p := 2) jT bN).substNumRaw 31 t = SigmaB0ModPForm.le t bN := rfl
  have hC1 : (SigmaB0ModPForm.and (p := 2) (SigmaB0ModPForm.eq cT x1) (SigmaB0ModPForm.lt y1 jT)).substNumRaw 31 t =
      SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT x1) (SigmaB0ModPForm.lt y1 t) := rfl
  have hC2 : (SigmaB0ModPForm.and (p := 2) (SigmaB0ModPForm.eq cT x2) (SigmaB0ModPForm.lt y2 jT)).substNumRaw 31 t =
      SigmaB0ModPForm.and (SigmaB0ModPForm.eq cT x2) (SigmaB0ModPForm.lt y2 t) := rfl
  have hn1 : (SigmaB0ModPForm.neg (mE x1 y1)).substNumRaw 31 t = SigmaB0ModPForm.neg (mE x1 y1) := by
    dsimp only [SigmaB0ModPForm.substNumRaw]; rw [h7]
  have hn2 : (SigmaB0ModPForm.neg (mE x2 y2)).substNumRaw 31 t = SigmaB0ModPForm.neg (mE x2 y2) := by
    dsimp only [SigmaB0ModPForm.substNumRaw]; rw [h8]
  have hnE : (SigmaB0ModPForm.neg (mE cT jT)).substNumRaw 31 t = SigmaB0ModPForm.neg (mE cT t) := by
    dsimp only [SigmaB0ModPForm.substNumRaw]; rw [h1]
  dsimp only [innerInv, invI1, invI2, invI2LHS, invF]
  rw [substNumRaw_imp, hLe, SigmaB0ModPForm.substNumRaw, substNumRaw_iff, substNumRaw_xorForm,
    h1, h2, h3, substNumRaw_iff, substNumRaw_xorForm, substNumRaw_xorForm, h5, h6,
    SigmaB0ModPForm.substNumRaw, h4, hnE, substNumRaw_xorForm, SigmaB0ModPForm.substNumRaw, hC1, hn1,
    SigmaB0ModPForm.substNumRaw, hC2, hn2]

private abbrev innerCtx : List M2Form :=
  [curveBAll, connRAll, notInter, neP12, degOneR x1 y1, degOneR x2 y2, .lt cT bN]

-- Base case `j = 0` of inner column-parity sweep.
private def innerBase : V0Mod2Proof innerCtx [innerInv .zero] :=
  let m0 : V0Mod2Proof innerCtx [mE cT .zero] :=
    m2W (m2Cast (by decide +kernel) (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroEmpty 21 (eH 0 cT (.var 21)))))
  let w0 : V0Mod2Proof innerCtx [mW cT .zero] :=
    m2W (m2Cast (by decide +kernel) (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroEmpty 21 (eW 0 cT (.var 21)))))
  let b0 : V0Mod2Proof innerCtx [bE cT .zero] :=
    m2W (m2Cast (by decide +kernel) (V0Mod2Proof.ofV0ModP
      (V0ModPProof.modPZeroEmpty 20 (.and (eH 1 cT (.var 20)) (.neg (mE cT (.var 20)))))))
  let bw0 : V0Mod2Proof innerCtx [bW cT .zero] :=
    m2W (m2Cast (by decide +kernel) (V0Mod2Proof.ofV0ModP
      (V0ModPProof.modPZeroEmpty 20 (.and (eW 1 cT (.var 20)) (.neg (mW cT (.var 20)))))))
  let ny1 : V0Mod2Proof innerCtx [.neg (.lt y1 .zero)] :=
    m2W (V0Mod2Proof.negR _ (v0Mod2Arith [.lt y1 .zero] [] (by decide +kernel) (by m2_arith)))
  let ny2 : V0Mod2Proof innerCtx [.neg (.lt y2 .zero)] :=
    m2W (V0Mod2Proof.negR _ (v0Mod2Arith [.lt y2 .zero] [] (by decide +kernel) (by m2_arith)))
  let atoms : List M2Form :=
    [mE cT .zero, mW cT .zero, bE cT .zero, bW cT .zero, eS 0 cT .zero, eS 1 cT .zero,
      .lt y1 .zero, .lt y2 .zero, .le .zero bN, .eq cT x1, mE x1 y1, .eq cT x2, mE x2 y2]
  let gI1 : GProp Nat := GProp.iff (GProp.xorG (.atom 0) (.atom 1)) (.atom 4)
  let gI2L : GProp Nat :=
    GProp.xorG (GProp.xorG (.atom 2) (.atom 3)) (.and (.atom 5) (.neg (.atom 0)))
  let gI2R : GProp Nat := GProp.xorG
    (.and (.and (.atom 9) (.atom 6)) (.neg (.atom 10))) (.and (.and (.atom 11) (.atom 7)) (.neg (.atom 12)))
  let gGoal : GProp Nat := GProp.imp (.atom 8) (.and gI1 (GProp.iff gI2L gI2R))
  gDerive (.cons m0 (.cons w0 (.cons b0 (.cons bw0
      (.cons (m2W southZero) (.cons (m2W southZero1) (.cons ny1 (.cons ny2 .nil))))))))
    (m2SemIdx atoms [.atom 0, .atom 1, .atom 2, .atom 3, .neg (.atom 4), .neg (.atom 5),
        .neg (.atom 6), .neg (.atom 7)]
      [gGoal] (by decide +kernel))

-- Inner step A: `I1(cT, jT + 1)`.
private def innerStepI1 :
    V0Mod2Proof (innerInv jT :: innerCtx) [(SigmaB0ModPForm.le (sc jT) bN).imp (invI1 cT (sc jT))] :=
  m2ImpI (by
    let Γs : List M2Form := SigmaB0ModPForm.le (sc jT) bN :: innerInv jT :: innerCtx
    have hLeJ : V0Mod2Proof Γs [.le jT bN] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc jT) bN] [.le jT bN] (by decide +kernel) (by m2_arith))
    have hLtJ : V0Mod2Proof Γs [.lt jT bN] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc jT) bN] [.lt jT bN] (by decide +kernel) (by m2_arith))
    have hI1 : V0Mod2Proof Γs [invI1 cT jT] :=
      m2And1 (mod2Mp (m2Hyp (innerInv jT) (.tail _ (.head _))) hLeJ)
    have hEv : V0Mod2Proof Γs [((eH 0 cT jT).xorForm (eW 0 cT jT)).iff ((eV 0 cT jT).xorForm (eS 0 cT jT))] :=
      gDerive (.cons (m2Hyp curveBAll (by decide)) (.cons (m2Hyp (.lt cT bN) (by decide)) (.cons hLtJ .nil)))
        instCurveB
    let atoms : List M2Form :=
      [mE cT jT, mE cT (sc jT), mW cT jT, mW cT (sc jT),
        eH 0 cT jT, eW 0 cT jT, eV 0 cT jT, eS 0 cT jT, eS 0 cT (sc jT)]
    exact gDerive (.cons hI1 (.cons (m2W stepME) (.cons (m2W stepMW) (.cons hEv (.cons (m2W southStep0) .nil)))))
      (m2SemIdx atoms
        [GProp.iff (GProp.xorG (.atom 0) (.atom 2)) (.atom 7),
         GProp.iff (.atom 1) (GProp.xorG (.atom 0) (.atom 4)),
         GProp.iff (.atom 3) (GProp.xorG (.atom 2) (.atom 5)),
         GProp.iff (GProp.xorG (.atom 4) (.atom 5)) (GProp.xorG (.atom 6) (.atom 7)),
         GProp.iff (.atom 8) (.atom 6)]
        [GProp.iff (GProp.xorG (.atom 1) (.atom 3)) (.atom 8)] (by decide +kernel)))

-- Distinctness of `(cT, jT) = p1` and `(cT, jT) = p2`.
private def noBothP12 : V0Mod2Proof innerCtx [.neg (.and p1Here p2Here)] :=
  gDerive (.cons (m2Hyp neP12 (by decide)) .nil)
    (m2Sem [.eq cT x1, .eq jT y1, .eq cT x2, .eq jT y2, .eq x1 x2, .eq y1 y2]
      (.cons (as := [0, 2]) (bs := [4]) arL (.cons (as := [1, 3]) (bs := [5]) arL .nil))
      [neP12] [.neg (.and p1Here p2Here)] (by decide +kernel))

-- Inner step B0: red edge parity and blue-prefix invariance on active red edges.
private def innerStepRed :
    V0Mod2Proof [invI1 cT jT, .lt jT bN, curveBAll, connRAll, notInter, neP12, degOneR x1 y1,
        degOneR x2 y2, .lt cT bN]
      [.and
        ((((eH 1 cT jT).xorForm (eW 1 cT jT)).xorForm ((eV 1 cT jT).xorForm (eS 1 cT jT))).iff
          (p1Here.xorForm p2Here))
        (.imp (.or (eH 1 cT jT) (.or (eW 1 cT jT) (.or (eV 1 cT jT) (eS 1 cT jT))))
          (.and ((mE cT (sc jT)).iff (mE cT jT)) ((mW cT jT).iff (mE cT jT))))] :=
  let hRE := m2Up (fun _ h => by simp at h ⊢; tauto) instRedEven
  let hR1 := m2Up (fun _ h => by simp at h ⊢; tauto) instRedEnd1
  let hR2 := m2Up (fun _ h => by simp at h ⊢; tauto) instRedEnd2
  let hNI := m2Up (fun _ h => by simp at h ⊢; tauto) instNI
  let hNB := m2Up (fun _ h => by simp at h ⊢; tauto) noBothP12
  gDerive (.cons hRE (.cons hR1 (.cons hR2 (.cons hNI (.cons hNB
      (.cons (m2Hyp (invI1 cT jT) (.head _)) (.cons (m2W stepME) .nil)))))))
    (m2Sem [eH 0 cT jT, eW 0 cT jT, eV 0 cT jT, eS 0 cT jT,
        eH 1 cT jT, eW 1 cT jT, eV 1 cT jT, eS 1 cT jT,
        mE cT jT, mE cT (sc jT), mW cT jT, p1Here, p2Here] .nil
      [.or (.or p1Here p2Here) (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff ((eV 1 cT jT).xorForm (eS 1 cT jT))),
       p1Here.imp (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff (.neg ((eV 1 cT jT).xorForm (eS 1 cT jT)))),
       p2Here.imp (((eH 1 cT jT).xorForm (eW 1 cT jT)).iff (.neg ((eV 1 cT jT).xorForm (eS 1 cT jT)))),
       .neg (.and (toModP 2 (degGeOneAtWith 8 0 nT cT jT)) (toModP 2 (degGeOneAtWith 8 1 nT cT jT))),
       .neg (.and p1Here p2Here), invI1 cT jT, (mE cT (sc jT)).iff ((mE cT jT).xorForm (eH 0 cT jT))]
      [.and ((((eH 1 cT jT).xorForm (eW 1 cT jT)).xorForm ((eV 1 cT jT).xorForm (eS 1 cT jT))).iff
          (p1Here.xorForm p2Here))
        (.imp (.or (eH 1 cT jT) (.or (eW 1 cT jT) (.or (eV 1 cT jT) (eS 1 cT jT))))
          (.and ((mE cT (sc jT)).iff (mE cT jT)) ((mW cT jT).iff (mE cT jT))))]
      (by decide +kernel))

-- Inner step B1: LHS of `I2` flips by `(p1Here ⊕ p2Here) ∧ ¬mE(cT, jT)`.
private def innerStepLHS :
    V0Mod2Proof [invI1 cT jT, .lt jT bN, curveBAll, connRAll, notInter, neP12, degOneR x1 y1,
        degOneR x2 y2, .lt cT bN]
      [(invI2LHS cT (sc jT)).iff ((invI2LHS cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))] :=
  let xH := SigmaB0ModPForm.and (eH 1 cT jT) (SigmaB0ModPForm.neg (mE cT jT))
  let xW := SigmaB0ModPForm.and (eW 1 cT jT) (SigmaB0ModPForm.neg (mW cT jT))
  let hBW : V0Mod2Proof [invI1 cT jT, .lt jT bN, curveBAll, connRAll, notInter, neP12, degOneR x1 y1,
      degOneR x2 y2, .lt cT bN]
      [((bE cT (sc jT)).xorForm (bW cT (sc jT))).iff (((bE cT jT).xorForm (bW cT jT)).xorForm (xH.xorForm xW))] :=
    gDerive (.cons (m2W stepBE) (.cons (m2W stepBW) .nil))
      (m2SemIdx [bE cT jT, bE cT (sc jT), bW cT jT, bW cT (sc jT), xH, xW]
        [GProp.iff (.atom 1) (GProp.xorG (.atom 0) (.atom 4)),
         GProp.iff (.atom 3) (GProp.xorG (.atom 2) (.atom 5))]
        [GProp.iff (GProp.xorG (.atom 1) (.atom 3))
          (GProp.xorG (GProp.xorG (.atom 0) (.atom 2)) (GProp.xorG (.atom 4) (.atom 5)))] (by decide +kernel))
  let xS1 := SigmaB0ModPForm.and (eS 1 cT (sc jT)) (SigmaB0ModPForm.neg (mE cT (sc jT)))
  let xS0 := SigmaB0ModPForm.and (eS 1 cT jT) (SigmaB0ModPForm.neg (mE cT jT))
  let hAct : V0Mod2Proof [invI1 cT jT, .lt jT bN, curveBAll, connRAll, notInter, neP12, degOneR x1 y1,
      degOneR x2 y2, .lt cT bN]
      [((xH.xorForm xW).xorForm (xS1.xorForm xS0)).iff (.and (p1Here.xorForm p2Here) (.neg (mE cT jT)))] :=
    let atoms2 : List M2Form :=
      [eH 1 cT jT, eW 1 cT jT, eV 1 cT jT, eS 1 cT jT, eS 1 cT (sc jT),
        mE cT jT, mE cT (sc jT), mW cT jT, p1Here.xorForm p2Here]
    let gRed : GProp Nat := .and
      (GProp.iff (GProp.xorG (GProp.xorG (.atom 0) (.atom 1)) (GProp.xorG (.atom 2) (.atom 3))) (.atom 8))
      (GProp.imp (.or (.atom 0) (.or (.atom 1) (.or (.atom 2) (.atom 3))))
        (.and (GProp.iff (.atom 6) (.atom 5)) (GProp.iff (.atom 7) (.atom 5))))
    let gX := GProp.xorG (.and (.atom 0) (.neg (.atom 5))) (.and (.atom 1) (.neg (.atom 7)))
    let gS := GProp.xorG (.and (.atom 4) (.neg (.atom 6))) (.and (.atom 3) (.neg (.atom 5)))
    gDerive (.cons innerStepRed (.cons (m2W southStep1) .nil))
      (m2SemIdx atoms2 [gRed, GProp.iff (.atom 4) (.atom 2)]
        [GProp.iff (GProp.xorG gX gS) (.and (.atom 8) (.neg (.atom 5)))] (by decide +kernel))
  let atoms3 : List M2Form :=
    [(bE cT jT).xorForm (bW cT jT), (bE cT (sc jT)).xorForm (bW cT (sc jT)),
      xS0, xS1, xH.xorForm xW, .and (p1Here.xorForm p2Here) (.neg (mE cT jT))]
  gDerive (.cons hBW (.cons hAct .nil))
    (m2SemIdx atoms3
      [GProp.iff (.atom 1) (GProp.xorG (.atom 0) (.atom 4)),
       GProp.iff (GProp.xorG (.atom 4) (GProp.xorG (.atom 3) (.atom 2))) (.atom 5)]
      [GProp.iff (GProp.xorG (.atom 1) (.atom 3))
        (GProp.xorG (GProp.xorG (.atom 0) (.atom 2)) (.atom 5))] (by decide +kernel))

-- Inner step B2: RHS `invF` flips by `(p1Here ⊕ p2Here) ∧ ¬mE(cT, jT)`.
private def innerStepRHS :
    V0Mod2Proof innerCtx
      [(invF cT (sc jT)).iff ((invF cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))] :=
  let c1 : V0Mod2Proof innerCtx [p1Here.imp ((mE cT jT).iff (mE x1 y1))] := m2W (instCongMEMac x1 y1)
  let c2 : V0Mod2Proof innerCtx [p2Here.imp ((mE cT jT).iff (mE x2 y2))] := m2W (instCongMEMac x2 y2)
  gDerive (.cons noBothP12 (.cons c1 (.cons c2 .nil)))
    (m2Sem [.eq cT x1, .eq jT y1, .eq cT x2, .eq jT y2,
        .lt y1 jT, .lt y1 (sc jT), .lt y2 jT, .lt y2 (sc jT),
        mE cT jT, mE x1 y1, mE x2 y2]
      (.cons (as := [5]) (bs := [4, 1]) arL
        (.cons (as := [4]) (bs := [5]) arL
          (.cons (as := [1]) (bs := [5]) arL
            (.cons (as := [4, 1]) (bs := []) arL
              (.cons (as := [7]) (bs := [6, 3]) arL
                (.cons (as := [6]) (bs := [7]) arL
                  (.cons (as := [3]) (bs := [7]) arL
                    (.cons (as := [6, 3]) (bs := []) arL .nil))))))))
      [.neg (.and p1Here p2Here), p1Here.imp ((mE cT jT).iff (mE x1 y1)),
        p2Here.imp ((mE cT jT).iff (mE x2 y2))]
      [(invF cT (sc jT)).iff ((invF cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))]
      (by decide +kernel))

-- Inner step B3: `I2(cT, jT + 1)` and combined `innerStep`.
private def innerStep : V0Mod2Proof (innerInv jT :: innerCtx) [innerInv (sc jT)] :=
  m2ImpI (by
    let Γs : List M2Form := SigmaB0ModPForm.le (sc jT) bN :: innerInv jT :: innerCtx
    have hLeJ : V0Mod2Proof Γs [.le jT bN] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc jT) bN] [.le jT bN] (by decide +kernel) (by m2_arith))
    have hLtJ : V0Mod2Proof Γs [.lt jT bN] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc jT) bN] [.lt jT bN] (by decide +kernel) (by m2_arith))
    have hI12 : V0Mod2Proof Γs [.and (invI1 cT jT) (invI2 cT jT)] :=
      mod2Mp (m2Hyp (innerInv jT) (.tail _ (.head _))) hLeJ
    have hI1 : V0Mod2Proof Γs [invI1 cT jT] := m2And1 hI12
    have hI2 : V0Mod2Proof Γs [invI2 cT jT] := m2And2 hI12
    have hLHS_up : V0Mod2Proof (invI1 cT jT :: .lt jT bN :: Γs)
        [(invI2LHS cT (sc jT)).iff ((invI2LHS cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))] :=
      gSubsetSeq (fun a ha => by
          simp only [Γs, innerCtx, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)
        (fun _ h => h) innerStepLHS
    have hLHS : V0Mod2Proof Γs
        [(invI2LHS cT (sc jT)).iff ((invI2LHS cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))] :=
      gCutSelf (invI1 cT jT) hI1 (gCut1 (.lt jT bN) (fun _ h => .tail _ h) (fun _ h => h) hLtJ
        (V0Mod2Proof.exchL (Γ₁ := []) (invI1 cT jT) (.lt jT bN) hLHS_up))
    have hRHS : V0Mod2Proof Γs
        [(invF cT (sc jT)).iff ((invF cT jT).xorForm (.and (p1Here.xorForm p2Here) (.neg (mE cT jT))))] :=
      m2Up (fun _ h => by simp only [Γs, innerCtx, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        innerStepRHS
    let atoms : List M2Form :=
      [invI2LHS cT jT, invI2LHS cT (sc jT), invF cT jT, invF cT (sc jT),
        .and (p1Here.xorForm p2Here) (.neg (mE cT jT))]
    have hI2' : V0Mod2Proof Γs [invI2 cT (sc jT)] :=
      gDerive (.cons hI2 (.cons hLHS (.cons hRHS .nil)))
        (m2SemIdx atoms [GProp.iff (.atom 0) (.atom 2), GProp.iff (.atom 1) (GProp.xorG (.atom 0) (.atom 4)),
          GProp.iff (.atom 3) (GProp.xorG (.atom 2) (.atom 4))] [GProp.iff (.atom 1) (.atom 3)] (by decide +kernel))
    have hI1' : V0Mod2Proof Γs [invI1 cT (sc jT)] :=
      mod2Mp (m2Up (Γ := innerInv jT :: innerCtx)
          (fun _ h => by simp only [Γs, innerCtx, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
          innerStepI1)
        (m2Hyp (.le (sc jT) bN) (.head _))
    exact V0Mod2Proof.andR _ _ hI1' hI2')

-- Result of inner induction at `j = n + 1` (`bN`).
private def innerAtBN :
    V0Mod2Proof innerCtx [((bE cT bN).xorForm (bW cT bN)).iff (invF cT bN)] :=
  let hnb0 : modPNoBind 31 .zero (innerInv jT) = true :=
    innerInv_noBind .zero (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let hnbs : modPNoBind 31 (sc jT) (innerInv jT) = true :=
    innerInv_noBind (sc jT) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let hnbt : modPNoBind 31 bN (innerInv jT) = true :=
    innerInv_noBind bN (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let hsub0 : (innerInv jT).substNumRaw 31 .zero = innerInv .zero :=
    innerInv_subst .zero rfl rfl rfl rfl rfl rfl rfl rfl
  let hsubs : (innerInv jT).substNumRaw 31 (sc jT) = innerInv (sc jT) :=
    innerInv_subst (sc jT) rfl rfl rfl rfl rfl rfl rfl rfl
  let hsubt : (innerInv jT).substNumRaw 31 bN = innerInv bN :=
    innerInv_subst bN rfl rfl rfl rfl rfl rfl rfl rfl
  let hInd : V0Mod2Proof innerCtx [innerInv bN] :=
    m2Cast hsubt (mod2Ind 31 bN (innerInv jT) (by decide +kernel) hnb0 hnbs hnbt
      (m2Cast hsub0.symm innerBase) (m2Cast hsubs.symm innerStep))
  let hLeBN : V0Mod2Proof innerCtx [.le bN bN] :=
    m2W (v0Mod2Arith [] [.le bN bN] (by decide +kernel) (by m2_arith))
  let hI2N : V0Mod2Proof innerCtx [invI2 cT bN] := m2And2 (mod2Mp hInd hLeBN)
  let atoms : List M2Form :=
    [(bE cT bN).xorForm (bW cT bN), eS 1 cT bN, mE cT bN, eV 1 cT nT, invF cT bN]
  gDerive (.cons hI2N (.cons (m2W southStepN) (.cons (m2W vertN) .nil)))
    (m2SemIdx atoms [GProp.iff (GProp.xorG (.atom 0) (.and (.atom 1) (.neg (.atom 2)))) (.atom 4),
      GProp.iff (.atom 1) (.atom 3), .neg (.atom 3)] [GProp.iff (.atom 0) (.atom 4)] (by decide +kernel))

private abbrev outerPrems : List M2Form :=
  [curveBAll, connRAll, notInter, neP12, degOneR x1 y1, degOneR x2 y2,
    .lt x1 bN, .lt y1 bN, .lt x2 bN, .lt y2 bN, toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2)]

-- Parity-flip fact `mE xa ya ⊕ mE xb yb` in one orientation of `onDiffSidesBForm` (closed macro).
local macro "keyKOrientMac" xa:term:max ya:term:max xb:term:max yb:term:max
    Γt:term:max hLtYb:term:max hEqX:term:max hEqY:term:max
    hDeg0a:term:max hDeg0b:term:max hDeg2m:term:max hDisj:term:max : term => `(
  let hMid : V0Mod2Proof $Γt [eH 0 $xa (sc $ya)] :=
    (v0Mod2_curve_midpoint_edges nT $xa $ya $xb $yb (by decide) (by decide) (by decide) (by decide) (by decide)
      $hLtYb $hEqX $hEqY $hDeg0a $hDeg0b $hDeg2m $hDisj).2.2.1
  let hNegH : V0Mod2Proof $Γt [.neg (eH 0 $xa $ya)] :=
    gDerive (.cons $hDeg0a .nil)
      (m2Sem [eH 0 $xa $ya, eW 0 $xa $ya, eV 0 $xa $ya, eS 0 $xa $ya] .nil
        [toModP 2 (degZeroAtWith 8 0 nT $xa $ya)] [.neg (eH 0 $xa $ya)] (by decide +kernel))
  let hEqXrev : V0Mod2Proof $Γt [.eq $xb $xa] :=
    mod2Cut1 $hEqX (v0Mod2Arith [.eq $xa $xb] [.eq $xb $xa] (by decide +kernel) (by m2_arith))
  let hCX : V0Mod2Proof $Γt [(mE $xb (sc (sc $ya))).iff (mE $xa (sc (sc $ya)))] :=
    mod2Mp (m2W (m2Cong (mE (.var 41) (sc (sc $ya))) $xb $xa
      (mE $xb (sc (sc $ya))) (mE $xa (sc (sc $ya))) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)) hEqXrev
  let hEqYsc : V0Mod2Proof $Γt [.eq $yb (sc (sc $ya))] :=
    mod2Cut1 $hEqY (v0Mod2Arith [.eq $yb (.add $ya (numConst 2))] [.eq $yb (sc (sc $ya))]
      (by decide +kernel) (fun ρ L h => by
        have h1 := of_decide_eq_true (h _ List.mem_cons_self)
        refine ⟨_, List.mem_singleton.mpr rfl, decide_eq_true (by
          simp only [satModPArithAtom, numConst, sc, x1, y1, x2, y2, decide_eq_true_eq,
            NumTerm.evalLen.eq_1, NumTerm.evalLen.eq_2, NumTerm.evalLen.eq_3,
            NumTerm.evalLen.eq_5] at h1 ⊢
          omega)⟩))
  let hCY : V0Mod2Proof $Γt [(mE $xb $yb).iff (mE $xb (sc (sc $ya)))] :=
    mod2Mp (m2W (m2Cong (mE $xb (.var 41)) $yb (sc (sc $ya))
      (mE $xb $yb) (mE $xb (sc (sc $ya))) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)) hEqYsc
  let hST1 : V0Mod2Proof [] [(mE $xa (sc $ya)).iff ((mE $xa $ya).xorForm (eH 0 $xa $ya))] :=
    stepMEPf $xa $ya
  let hST2 : V0Mod2Proof [] [(mE $xa (sc (sc $ya))).iff ((mE $xa (sc $ya)).xorForm (eH 0 $xa (sc $ya)))] :=
    stepMEPf $xa (sc $ya)
  (gDerive (.cons hMid (.cons hNegH (.cons (m2W hST1) (.cons (m2W hST2) (.cons hCX (.cons hCY .nil))))))
    (m2Sem [eH 0 $xa $ya, eH 0 $xa (sc $ya), mE $xa $ya, mE $xa (sc $ya), mE $xa (sc (sc $ya)),
        mE $xb (sc (sc $ya)), mE $xb $yb] .nil
      [eH 0 $xa (sc $ya), .neg (eH 0 $xa $ya),
       (mE $xa (sc $ya)).iff ((mE $xa $ya).xorForm (eH 0 $xa $ya)),
       (mE $xa (sc (sc $ya))).iff ((mE $xa (sc $ya)).xorForm (eH 0 $xa (sc $ya))),
       (mE $xb (sc (sc $ya))).iff (mE $xa (sc (sc $ya))),
       (mE $xb $yb).iff (mE $xb (sc (sc $ya)))]
      [(mE $xa $ya).xorForm (mE $xb $yb)] (by decide +kernel)) :
    V0Mod2Proof $Γt [(mE $xa $ya).xorForm (mE $xb $yb)]))

-- Key fact `K`: `mE x1 y1 ⊕ mE x2 y2` across both `onDiffSidesBForm` orientations.
private def keyK : V0Mod2Proof outerPrems [(mE x1 y1).xorForm (mE x2 y2)] :=
  let hDiff := m2Hyp (toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2)) (by decide)
  let hEqX12 := m2And1 hDiff
  let hDeg0_1 := m2And1 (m2And2 hDiff)
  let hDeg0_2 := m2And1 (m2And2 (m2And2 hDiff))
  let br1 := toModP 2 (.and (.eq y2 (.add y1 (numConst 2))) (degTwoAtWith 8 0 nT x1 (.add y1 .one)))
  let br2 := toModP 2 (.and (.eq y1 (.add y2 (numConst 2))) (degTwoAtWith 8 0 nT x1 (.add y2 .one)))
  let hOr : V0Mod2Proof outerPrems [.or br1 br2] := m2And2 (m2And2 (m2And2 hDiff))
  let Γ1 := br1 :: outerPrems
  let hC1 : V0Mod2Proof Γ1 [(mE x1 y1).xorForm (mE x2 y2)] :=
    keyKOrientMac x1 y1 x2 y2 Γ1
      (m2Hyp (.lt y2 bN) (by decide)) (V0Mod2Proof.weakL _ hEqX12)
      (m2And1 (m2Hyp br1 (.head _))) (V0Mod2Proof.weakL _ hDeg0_1) (V0Mod2Proof.weakL _ hDeg0_2)
      (m2And2 (m2Hyp br1 (.head _))) (m2Hyp notInter (by decide))
  let Γ2 := br2 :: outerPrems
  let hEqX21 : V0Mod2Proof Γ2 [.eq x2 x1] :=
    mod2Cut1 (V0Mod2Proof.weakL _ hEqX12) (v0Mod2Arith [.eq x1 x2] [.eq x2 x1] (by decide +kernel) (by m2_arith))
  let hDeg2X2 : V0Mod2Proof Γ2 [toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))] :=
    let hCongDeg2 : V0Mod2Proof Γ2
        [(SigmaB0ModPForm.eq x1 x2).imp
          ((toModP 2 (degTwoAtWith 8 0 nT x1 (.add y2 .one))).iff
            (toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))))] :=
      m2W (m2Cong (toModP 2 (degTwoAtWith 8 0 nT (.var 41) (.add y2 .one))) x1 x2
        (toModP 2 (degTwoAtWith 8 0 nT x1 (.add y2 .one)))
        (toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl)
    gDerive (.cons (V0Mod2Proof.weakL _ hEqX12) (.cons (m2And2 (m2Hyp br2 (.head _))) (.cons hCongDeg2 .nil)))
      (m2Sem [.eq x1 x2, toModP 2 (degTwoAtWith 8 0 nT x1 (.add y2 .one)),
          toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))] .nil
        [.eq x1 x2, toModP 2 (degTwoAtWith 8 0 nT x1 (.add y2 .one)),
         (SigmaB0ModPForm.eq x1 x2).imp
           ((toModP 2 (degTwoAtWith 8 0 nT x1 (.add y2 .one))).iff
             (toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))))]
        [toModP 2 (degTwoAtWith 8 0 nT x2 (.add y2 .one))] (by decide +kernel))
  let hXor : V0Mod2Proof Γ2 [(mE x2 y2).xorForm (mE x1 y1)] :=
    keyKOrientMac x2 y2 x1 y1 Γ2
      (m2Hyp (.lt y1 bN) (by decide)) hEqX21
      (m2And1 (m2Hyp br2 (.head _))) (V0Mod2Proof.weakL _ hDeg0_2) (V0Mod2Proof.weakL _ hDeg0_1)
      hDeg2X2 (m2Hyp notInter (by decide))
  let hC2 : V0Mod2Proof Γ2 [(mE x1 y1).xorForm (mE x2 y2)] :=
    mod2Cut1 hXor (m2Sem [mE x1 y1, mE x2 y2] .nil [(mE x2 y2).xorForm (mE x1 y1)]
      [(mE x1 y1).xorForm (mE x2 y2)] (by decide +kernel))
  gCutSelf (.or br1 br2) hOr (V0Mod2Proof.orL br1 br2 hC1 hC2)

-- Quantified column result `∀ c < n + 1, (bE c (n + 1) ⊕ bW c (n + 1)) ↔ c = x1`.
private abbrev colResBody (c : NumTerm) : M2Form :=
  ((bE c bN).xorForm (bW c bN)).iff (.eq c x1)

private def colResAll : V0Mod2Proof outerPrems [.bAll 29 bN (colResBody (.var 29))] :=
  let hIn : V0Mod2Proof (.lt cT bN :: outerPrems) [((bE cT bN).xorForm (bW cT bN)).iff (invF cT bN)] :=
    m2Up (Γ := innerCtx) (Γ' := .lt cT bN :: outerPrems)
      (fun _ h => by simp only [innerCtx, outerPrems, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
      innerAtBN
  let hEq := m2And1 (m2Hyp (toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2)) (by decide))
  let hInvF : V0Mod2Proof (.lt cT bN :: outerPrems) [(invF cT bN).iff (.eq cT x1)] :=
    gDerive (.cons (V0Mod2Proof.weakL _ keyK) (.cons (V0Mod2Proof.weakL _ hEq)
        (.cons (m2Hyp (.lt y1 bN) (by decide)) (.cons (m2Hyp (.lt y2 bN) (by decide)) .nil))))
      (m2Sem [.eq cT x1, .eq cT x2, .eq x1 x2, .lt y1 bN, .lt y2 bN, mE x1 y1, mE x2 y2]
        (.cons (as := [0, 2]) (bs := [1]) arL (.cons (as := [1, 2]) (bs := [0]) arL .nil))
        [(mE x1 y1).xorForm (mE x2 y2), .eq x1 x2, .lt y1 bN, .lt y2 bN] [(invF cT bN).iff (.eq cT x1)]
        (by decide +kernel))
  let hBody : V0Mod2Proof (.lt cT bN :: outerPrems) [colResBody cT] := mod2IffTrans hIn hInvF
  let hAll30 : V0Mod2Proof outerPrems [.bAll 30 bN (colResBody cT)] :=
    V0Mod2Proof.bAllR 30 bN (colResBody cT) (by decide +kernel) hBody
  mod2AlphaCut hAll30
    (Bool.and_eq_true _ _ |>.mpr ⟨by decide +kernel,
      modPAlphaEquiv_iff_of (modPAlphaEquiv_xor_of (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩)

private def outerInv (c : NumTerm) : M2Form :=
  .imp (.le c nT) ((bW c bN).iff (.neg (.lt x1 c)))

private theorem outerInv_noBind (s : NumTerm)
    (h : modPNoBind 30 s (bW cT bN) = true) : modPNoBind 30 s (outerInv cT) = true :=
  modPNoBind_imp_of rfl (modPNoBind_iff_of h rfl)

private theorem outerInv_subst (t : NumTerm) (h : (bW cT bN).substNumRaw 30 t = bW t bN) :
    (outerInv cT).substNumRaw 30 t = outerInv t := by
  have hLe : (SigmaB0ModPForm.le (p := 2) cT nT).substNumRaw 30 t = .le t nT := rfl
  have hLt : (SigmaB0ModPForm.neg (p := 2) (.lt x1 cT)).substNumRaw 30 t = .neg (.lt x1 t) := rfl
  dsimp only [outerInv]; rw [substNumRaw_imp, hLe, substNumRaw_iff, h, hLt]

-- Outer induction across columns `0..n` yielding contradiction.
private def outerContradiction : V0Mod2Proof outerPrems [] :=
  let ΓOut : List M2Form := .bAll 29 bN (colResBody (.var 29)) :: outerPrems
  let hNoZero : V0Mod2Proof ΓOut [.neg (.lt x1 .zero)] :=
    m2W (V0Mod2Proof.negR _ (v0Mod2Arith [.lt x1 .zero] [] (by decide +kernel) (by m2_arith)))
  let hBase : V0Mod2Proof ΓOut [outerInv .zero] :=
    gDerive (.cons (m2W bW0) (.cons hNoZero .nil))
      (m2SemIdx [bW .zero bN, .lt x1 .zero, .le .zero nT] [.atom 0, .neg (.atom 1)]
        [GProp.imp (.atom 2) (GProp.iff (.atom 0) (.neg (.atom 1)))] (by decide +kernel))
  let hStep : V0Mod2Proof (outerInv cT :: ΓOut) [outerInv (sc cT)] := m2ImpI (by
    let Γs : List M2Form := SigmaB0ModPForm.le (sc cT) nT :: outerInv cT :: ΓOut
    have hLeC : V0Mod2Proof Γs [.le cT nT] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc cT) nT] [.le cT nT] (by decide +kernel) (by m2_arith))
    have hLtC : V0Mod2Proof Γs [.lt cT bN] :=
      gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0Mod2Arith [.le (sc cT) nT] [.lt cT bN] (by decide +kernel) (by m2_arith))
    have hnbCol : modPNoBind 29 cT (colResBody (.var 29)) = true :=
      modPNoBind_iff_of (modPNoBind_xor_of (by decide +kernel) (by decide +kernel)) rfl
    have hsubCol : (colResBody (.var 29)).substNumRaw 29 cT = colResBody cT := by
      have h1 : (bE (.var 29) bN).substNumRaw 29 cT = bE cT bN := by decide +kernel
      have h2 : (bW (.var 29) bN).substNumRaw 29 cT = bW cT bN := by decide +kernel
      have h3 : (SigmaB0ModPForm.eq (p := 2) (.var 29) x1).substNumRaw 29 cT = .eq cT x1 := rfl
      dsimp only [colResBody]; rw [substNumRaw_iff, substNumRaw_xorForm, h1, h2, h3]
    have hCol : V0Mod2Proof Γs [colResBody cT] :=
      m2Cast hsubCol (mod2BAllL 29 bN cT (colResBody (.var 29)) hnbCol hLtC
        (m2Hyp (.bAll 29 bN (colResBody (.var 29))) (.tail _ (.tail _ (.head _)))))
    have hPrev : V0Mod2Proof Γs [(bW cT bN).iff (.neg (.lt x1 cT))] :=
      mod2Mp (m2Hyp (outerInv cT) (.tail _ (.head _))) hLeC
    exact gDerive (.cons hPrev (.cons hCol (.cons (m2W extWE) .nil)))
      (m2Sem [bW cT bN, bE cT bN, bW (sc cT) bN, .eq cT x1, .lt x1 cT, .lt x1 (sc cT)]
        (.cons (as := [5]) (bs := [4, 3]) arL (.cons (as := [4]) (bs := [5]) arL
          (.cons (as := [3]) (bs := [5]) arL (.cons (as := [4, 3]) (bs := []) arL .nil))))
        [(bW cT bN).iff (.neg (.lt x1 cT)), colResBody cT, (bW (sc cT) bN).iff (bE cT bN)]
        [(bW (sc cT) bN).iff (.neg (.lt x1 (sc cT)))] (by decide +kernel)))
  let hnb0 : modPNoBind 30 .zero (outerInv cT) = true := outerInv_noBind .zero (by decide +kernel)
  let hnbs : modPNoBind 30 (sc cT) (outerInv cT) = true := outerInv_noBind (sc cT) (by decide +kernel)
  let hnbt : modPNoBind 30 nT (outerInv cT) = true := outerInv_noBind nT (by decide +kernel)
  let hsub0 : (outerInv cT).substNumRaw 30 .zero = outerInv .zero := outerInv_subst .zero rfl
  let hsubs : (outerInv cT).substNumRaw 30 (sc cT) = outerInv (sc cT) := outerInv_subst (sc cT) rfl
  let hsubt : (outerInv cT).substNumRaw 30 nT = outerInv nT := outerInv_subst nT rfl
  let hInd : V0Mod2Proof ΓOut [outerInv nT] :=
    m2Cast hsubt (mod2Ind 30 nT (outerInv cT) (by decide +kernel) hnb0 hnbs hnbt
      (m2Cast hsub0.symm hBase) (m2Cast hsubs.symm hStep))
  let hLeNN : V0Mod2Proof ΓOut [.le nT nT] := m2W (v0Mod2Arith [] [.le nT nT] (by decide +kernel) (by m2_arith))
  let hLtNB : V0Mod2Proof ΓOut [.lt nT bN] := m2W (v0Mod2Arith [] [.lt nT bN] (by decide +kernel) (by m2_arith))
  let hnbColN : modPNoBind 29 nT (colResBody (.var 29)) = true :=
    modPNoBind_iff_of (modPNoBind_xor_of (by decide +kernel) (by decide +kernel)) rfl
  let hsubColN : (colResBody (.var 29)).substNumRaw 29 nT = colResBody nT := by
    have h1 : (bE (.var 29) bN).substNumRaw 29 nT = bE nT bN := by decide +kernel
    have h2 : (bW (.var 29) bN).substNumRaw 29 nT = bW nT bN := by decide +kernel
    have h3 : (SigmaB0ModPForm.eq (p := 2) (.var 29) x1).substNumRaw 29 nT = .eq nT x1 := rfl
    dsimp only [colResBody]; rw [substNumRaw_iff, substNumRaw_xorForm, h1, h2, h3]
  let hColN : V0Mod2Proof ΓOut [colResBody nT] :=
    m2Cast hsubColN (mod2BAllL 29 bN nT (colResBody (.var 29)) hnbColN hLtNB
      (m2Hyp (.bAll 29 bN (colResBody (.var 29))) (.head _)))
  let hFin : V0Mod2Proof ΓOut [] :=
    gDerive (.cons (mod2Mp hInd hLeNN) (.cons hColN (.cons (m2W bEn) (.cons (m2Hyp (.lt x1 bN) (by decide)) .nil))))
      (m2Sem [bW nT bN, bE nT bN, .lt x1 nT, .eq nT x1, .lt x1 bN]
        (.cons (as := [4]) (bs := [2, 3]) arL (.cons (as := [2, 3]) (bs := []) arL .nil))
        [(bW nT bN).iff (.neg (.lt x1 nT)), colResBody nT, bE nT bN, .lt x1 bN] [] (by decide +kernel))
  V0Mod2Proof.cut (.bAll 29 bN (colResBody (.var 29))) colResAll hFin

private def djctCoreBodyM2 : M2Form :=
  toModP 2 (SigmaB0Form.imp
    (.and (.le (edgeSetLenTerm nT) (.len 0))
      (.and (isCurveBForm nT)
        (.and (onDiffSidesBForm nT x1 y1 x2 y2)
          (connectsRForm nT x1 y1 x2 y2))))
    (intersectsBRForm nT))

-- Derives the quantifier-free core body of `DJCT_set` in `V0Mod2Proof`.
private def v0Mod2_djctSet_body :
    V0Mod2Proof [.lt y2 bN, .lt x2 bN, .lt y1 bN, .lt x1 bN, .lt nT (.len 0)] [djctCoreBodyM2] :=
  let ant := toModP 2 (.and (.le (edgeSetLenTerm nT) (.len 0))
    (.and (isCurveBForm nT) (.and (onDiffSidesBForm nT x1 y1 x2 y2) (connectsRForm nT x1 y1 x2 y2))))
  let Γ0 : List M2Form := [.lt y2 bN, .lt x2 bN, .lt y1 bN, .lt x1 bN, .lt nT (.len 0)]
  let restAnt := SigmaB0ModPForm.and (toModP 2 (isCurveBForm nT))
    (SigmaB0ModPForm.and (toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2)) (toModP 2 (connectsRForm nT x1 y1 x2 y2)))
  let ΓUnpacked : List M2Form :=
    [toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2), toModP 2 (connectsRForm nT x1 y1 x2 y2),
      toModP 2 (isCurveBForm nT), notInter, ant] ++ Γ0
  let hUnpacked : V0Mod2Proof ΓUnpacked [] :=
    let hDiff := m2Hyp (toModP 2 (onDiffSidesBForm nT x1 y1 x2 y2)) (.head _)
    let hCR := m2Hyp (toModP 2 (connectsRForm nT x1 y1 x2 y2)) (.tail _ (.head _))
    let hCB := m2And2 (m2Hyp (toModP 2 (isCurveBForm nT)) (.tail _ (.tail _ (.head _))))
    let hNe := m2And1 hCR
    let hD1 := m2And1 (m2And2 hCR)
    let hD2 := m2And1 (m2And2 (m2And2 hCR))
    let hCAll := m2And2 (m2And2 (m2And2 hCR))
    gDerive (.cons hCB (.cons hCAll (.cons (m2Hyp notInter (by decide))
        (.cons hNe (.cons hD1 (.cons hD2 (.cons (m2Hyp (.lt x1 bN) (by decide))
          (.cons (m2Hyp (.lt y1 bN) (by decide)) (.cons (m2Hyp (.lt x2 bN) (by decide))
            (.cons (m2Hyp (.lt y2 bN) (by decide)) (.cons hDiff .nil)))))))))))
      outerContradiction
  let hCutRest : V0Mod2Proof (restAnt :: notInter :: ant :: Γ0) [] :=
    gAndLBoth _ _ (V0Mod2Proof.exchL (Γ₁ := []) _ _ (gAndLBoth _ _ hUnpacked))
  let hBot : V0Mod2Proof (notInter :: ant :: Γ0) [] :=
    V0Mod2Proof.cut restAnt (m2And2 (m2Hyp ant (.tail _ (.head _)))) hCutRest
  let hC : V0Mod2Proof (ant :: Γ0) [.neg notInter] := V0Mod2Proof.negR notInter hBot
  let inter := toModP 2 (intersectsBRForm nT)
  m2ImpI (mod2Cut1 hC (m2SemIdx [inter] [.neg (.neg (.atom 0))] [.atom 0] (by decide +kernel)))

/-- **Theorem 3.3 (`v0Mod2_proves_djctSet`):**
The bounded-arithmetic theory `V⁰(2)` (`V0Mod2Proof`) proves the discrete Jordan curve theorem for
sets of grid edges (`djctSetForm`), via a direct column-parity sweep without grid doubling. -/
def v0Mod2_proves_djctSet : V0Mod2Proof [] [toModP 2 djctSetForm] :=
  V0Mod2Proof.bAllR 1 (.len 0) _ (by decide +kernel)
    (V0Mod2Proof.bAllR 2 bN _ (by decide +kernel)
      (V0Mod2Proof.bAllR 3 bN _ (by decide +kernel)
        (V0Mod2Proof.bAllR 4 bN _ (by decide +kernel)
          (V0Mod2Proof.bAllR 5 bN _ (by decide +kernel) v0Mod2_djctSet_body))))

/-! ## Section D: Uniform `V⁰(2) → AC⁰[2]`-Frege Translation and Theorem 6.1 for `DJCT_set` -/

section SectionD

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeSeparations

private abbrev hp2 : 0 < 2 := Nat.zero_lt_two

private theorem m2ListSumSize_append {p n : Nat} (l₁ l₂ : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
      AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ :=
  listSumSize_append l₁ l₂

private theorem m2NumTermAlphaEquiv_evalLen (L : Nat → Nat) :
    ∀ (t₁ t₂ : NumTerm) (ps : List (Nat × Nat)) (ρ₁ ρ₂ : Nat → Nat),
      (∀ v₁ v₂, boundPairsEq ps v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) →
      numTermAlphaEquiv ps t₁ t₂ = true →
      t₁.evalLen ρ₁ L = t₂.evalLen ρ₂ L
  | .var x₁, .var x₂, ps, ρ₁, ρ₂, hρ, h => hρ x₁ x₂ h
  | .zero, .zero, _, _, _, _, _ => rfl
  | .one, .one, _, _, _, _, _ => rfl
  | .len X₁, .len X₂, _, _, _, _, h => by
      dsimp only [numTermAlphaEquiv, NumTerm.evalLen] at h ⊢
      rw [of_decide_eq_true h]
  | .add a₁ b₁, .add a₂ b₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [numTermAlphaEquiv] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      dsimp only [NumTerm.evalLen]
      rw [m2NumTermAlphaEquiv_evalLen L a₁ a₂ ps ρ₁ ρ₂ hρ ha,
        m2NumTermAlphaEquiv_evalLen L b₁ b₂ ps ρ₁ ρ₂ hρ hb]
  | .mul a₁ b₁, .mul a₂ b₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [numTermAlphaEquiv] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      dsimp only [NumTerm.evalLen]
      rw [m2NumTermAlphaEquiv_evalLen L a₁ a₂ ps ρ₁ ρ₂ hρ ha,
        m2NumTermAlphaEquiv_evalLen L b₁ b₂ ps ρ₁ ρ₂ hρ hb]

private theorem m2BoundPairsEq_cons {ps : List (Nat × Nat)} {x₁ x₂ i : Nat}
    {ρ₁ ρ₂ : Nat → Nat} (hρ : ∀ v₁ v₂, boundPairsEq ps v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) :
    ∀ v₁ v₂, boundPairsEq ((x₁, x₂) :: ps) v₁ v₂ = true →
      updateEnv ρ₁ x₁ i v₁ = updateEnv ρ₂ x₂ i v₂ := by
  intro v₁ v₂ h
  by_cases h1 : v₁ = x₁
  · simp only [boundPairsEq, h1, ↓reduceIte] at h
    have h2 : v₂ = x₂ := of_decide_eq_true h
    subst h1 h2
    simp [updateEnv]
  · simp only [boundPairsEq, h1, ↓reduceIte] at h
    by_cases h2 : v₂ = x₂
    · simp [h2] at h
    · simp only [h2, ↓reduceIte] at h
      simp [updateEnv, h1, h2, hρ v₁ v₂ h]

private theorem pwTranslateModP_alphaEquiv (n : Nat) :
    ∀ (φ₁ φ₂ : M2Form) (ps : List (Nat × Nat)) (ρ₁ ρ₂ : Nat → Nat),
      (∀ v₁ v₂, boundPairsEq ps v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) →
      modPAlphaEquiv ps φ₁ φ₂ = true →
      pwTranslateModP hp2 n ρ₁ φ₁ = pwTranslateModP hp2 n ρ₂ φ₂
  | .eq a₁ b₁, .eq a₂ b₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_1, pwTranslateModP.eq_1,
        m2NumTermAlphaEquiv_evalLen (singleLen n) a₁ a₂ ps ρ₁ ρ₂ hρ ha,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
  | .le a₁ b₁, .le a₂ b₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_2, pwTranslateModP.eq_2,
        m2NumTermAlphaEquiv_evalLen (singleLen n) a₁ a₂ ps ρ₁ ρ₂ hρ ha,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
  | .lt a₁ b₁, .lt a₂ b₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_3, pwTranslateModP.eq_3,
        m2NumTermAlphaEquiv_evalLen (singleLen n) a₁ a₂ ps ρ₁ ρ₂ hρ ha,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
  | .mem t₁ X₁, .mem t₂ X₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨ht, hX⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_4, pwTranslateModP.eq_4,
        m2NumTermAlphaEquiv_evalLen (singleLen n) t₁ t₂ ps ρ₁ ρ₂ hρ ht, of_decide_eq_true hX]
  | .const b₁, .const b₂, _, _, _, _, h => by
      dsimp only [modPAlphaEquiv] at h
      rw [pwTranslateModP.eq_5, pwTranslateModP.eq_5, of_decide_eq_true h]
  | .neg φ₁, .neg φ₂, ps, ρ₁, ρ₂, hρ, h => by
      rw [pwTranslateModP.eq_6, pwTranslateModP.eq_6,
        pwTranslateModP_alphaEquiv n φ₁ φ₂ ps ρ₁ ρ₂ hρ h]
  | .and φ₁ ψ₁, .and φ₂ ψ₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_7, pwTranslateModP.eq_7,
        pwTranslateModP_alphaEquiv n φ₁ φ₂ ps ρ₁ ρ₂ hρ h1,
        pwTranslateModP_alphaEquiv n ψ₁ ψ₂ ps ρ₁ ρ₂ hρ h2]
  | .or φ₁ ψ₁, .or φ₂ ψ₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_8, pwTranslateModP.eq_8,
        pwTranslateModP_alphaEquiv n φ₁ φ₂ ps ρ₁ ρ₂ hρ h1,
        pwTranslateModP_alphaEquiv n ψ₁ ψ₂ ps ρ₁ ρ₂ hρ h2]
  | .bAll x₁ b₁ φ₁, .bAll x₂ b₂ φ₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_9, pwTranslateModP.eq_9,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
      congr 1; apply List.map_congr_left; intro i _
      exact pwTranslateModP_alphaEquiv n φ₁ φ₂ ((x₁, x₂) :: ps)
        (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i) (m2BoundPairsEq_cons hρ) hφ
  | .bEx x₁ b₁ φ₁, .bEx x₂ b₂ φ₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_10, pwTranslateModP.eq_10,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
      congr 1; apply List.map_congr_left; intro i _
      exact pwTranslateModP_alphaEquiv n φ₁ φ₂ ((x₁, x₂) :: ps)
        (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i) (m2BoundPairsEq_cons hρ) hφ
  | .modP_zero x₁ b₁ φ₁, .modP_zero x₂ b₂ φ₂, ps, ρ₁, ρ₂, hρ, h => by
      dsimp only [modPAlphaEquiv] at h
      obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [pwTranslateModP.eq_11, pwTranslateModP.eq_11,
        m2NumTermAlphaEquiv_evalLen (singleLen n) b₁ b₂ ps ρ₁ ρ₂ hρ hb]
      congr 1; apply List.map_congr_left; intro i _
      exact pwTranslateModP_alphaEquiv n φ₁ φ₂ ((x₁, x₂) :: ps)
        (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i) (m2BoundPairsEq_cons hρ) hφ
  | .eq _ _, .le _ _, _, _, _, _, h | .eq _ _, .lt _ _, _, _, _, _, h
  | .eq _ _, .mem _ _, _, _, _, _, h | .eq _ _, .const _, _, _, _, _, h
  | .eq _ _, .neg _, _, _, _, _, h | .eq _ _, .and _ _, _, _, _, _, h
  | .eq _ _, .or _ _, _, _, _, _, h | .eq _ _, .bAll _ _ _, _, _, _, _, h
  | .eq _ _, .bEx _ _ _, _, _, _, _, h | .eq _ _, .modP_zero _ _ _, _, _, _, _, h
  | .le _ _, .eq _ _, _, _, _, _, h | .le _ _, .lt _ _, _, _, _, _, h
  | .le _ _, .mem _ _, _, _, _, _, h | .le _ _, .const _, _, _, _, _, h
  | .le _ _, .neg _, _, _, _, _, h | .le _ _, .and _ _, _, _, _, _, h
  | .le _ _, .or _ _, _, _, _, _, h | .le _ _, .bAll _ _ _, _, _, _, _, h
  | .le _ _, .bEx _ _ _, _, _, _, _, h | .le _ _, .modP_zero _ _ _, _, _, _, _, h
  | .lt _ _, .eq _ _, _, _, _, _, h | .lt _ _, .le _ _, _, _, _, _, h
  | .lt _ _, .mem _ _, _, _, _, _, h | .lt _ _, .const _, _, _, _, _, h
  | .lt _ _, .neg _, _, _, _, _, h | .lt _ _, .and _ _, _, _, _, _, h
  | .lt _ _, .or _ _, _, _, _, _, h | .lt _ _, .bAll _ _ _, _, _, _, _, h
  | .lt _ _, .bEx _ _ _, _, _, _, _, h | .lt _ _, .modP_zero _ _ _, _, _, _, _, h
  | .mem _ _, .eq _ _, _, _, _, _, h | .mem _ _, .le _ _, _, _, _, _, h
  | .mem _ _, .lt _ _, _, _, _, _, h | .mem _ _, .const _, _, _, _, _, h
  | .mem _ _, .neg _, _, _, _, _, h | .mem _ _, .and _ _, _, _, _, _, h
  | .mem _ _, .or _ _, _, _, _, _, h | .mem _ _, .bAll _ _ _, _, _, _, _, h
  | .mem _ _, .bEx _ _ _, _, _, _, _, h | .mem _ _, .modP_zero _ _ _, _, _, _, _, h
  | .const _, .eq _ _, _, _, _, _, h | .const _, .le _ _, _, _, _, _, h
  | .const _, .lt _ _, _, _, _, _, h | .const _, .mem _ _, _, _, _, _, h
  | .const _, .neg _, _, _, _, _, h | .const _, .and _ _, _, _, _, _, h
  | .const _, .or _ _, _, _, _, _, h | .const _, .bAll _ _ _, _, _, _, _, h
  | .const _, .bEx _ _ _, _, _, _, _, h | .const _, .modP_zero _ _ _, _, _, _, _, h
  | .neg _, .eq _ _, _, _, _, _, h | .neg _, .le _ _, _, _, _, _, h
  | .neg _, .lt _ _, _, _, _, _, h | .neg _, .mem _ _, _, _, _, _, h
  | .neg _, .const _, _, _, _, _, h | .neg _, .and _ _, _, _, _, _, h
  | .neg _, .or _ _, _, _, _, _, h | .neg _, .bAll _ _ _, _, _, _, _, h
  | .neg _, .bEx _ _ _, _, _, _, _, h | .neg _, .modP_zero _ _ _, _, _, _, _, h
  | .and _ _, .eq _ _, _, _, _, _, h | .and _ _, .le _ _, _, _, _, _, h
  | .and _ _, .lt _ _, _, _, _, _, h | .and _ _, .mem _ _, _, _, _, _, h
  | .and _ _, .const _, _, _, _, _, h | .and _ _, .neg _, _, _, _, _, h
  | .and _ _, .or _ _, _, _, _, _, h | .and _ _, .bAll _ _ _, _, _, _, _, h
  | .and _ _, .bEx _ _ _, _, _, _, _, h | .and _ _, .modP_zero _ _ _, _, _, _, _, h
  | .or _ _, .eq _ _, _, _, _, _, h | .or _ _, .le _ _, _, _, _, _, h
  | .or _ _, .lt _ _, _, _, _, _, h | .or _ _, .mem _ _, _, _, _, _, h
  | .or _ _, .const _, _, _, _, _, h | .or _ _, .neg _, _, _, _, _, h
  | .or _ _, .and _ _, _, _, _, _, h | .or _ _, .bAll _ _ _, _, _, _, _, h
  | .or _ _, .bEx _ _ _, _, _, _, _, h | .or _ _, .modP_zero _ _ _, _, _, _, _, h
  | .bAll _ _ _, .eq _ _, _, _, _, _, h | .bAll _ _ _, .le _ _, _, _, _, _, h
  | .bAll _ _ _, .lt _ _, _, _, _, _, h | .bAll _ _ _, .mem _ _, _, _, _, _, h
  | .bAll _ _ _, .const _, _, _, _, _, h | .bAll _ _ _, .neg _, _, _, _, _, h
  | .bAll _ _ _, .and _ _, _, _, _, _, h | .bAll _ _ _, .or _ _, _, _, _, _, h
  | .bAll _ _ _, .bEx _ _ _, _, _, _, _, h | .bAll _ _ _, .modP_zero _ _ _, _, _, _, _, h
  | .bEx _ _ _, .eq _ _, _, _, _, _, h | .bEx _ _ _, .le _ _, _, _, _, _, h
  | .bEx _ _ _, .lt _ _, _, _, _, _, h | .bEx _ _ _, .mem _ _, _, _, _, _, h
  | .bEx _ _ _, .const _, _, _, _, _, h | .bEx _ _ _, .neg _, _, _, _, _, h
  | .bEx _ _ _, .and _ _, _, _, _, _, h | .bEx _ _ _, .or _ _, _, _, _, _, h
  | .bEx _ _ _, .bAll _ _ _, _, _, _, _, h | .bEx _ _ _, .modP_zero _ _ _, _, _, _, _, h
  | .modP_zero _ _ _, .eq _ _, _, _, _, _, h | .modP_zero _ _ _, .le _ _, _, _, _, _, h
  | .modP_zero _ _ _, .lt _ _, _, _, _, _, h | .modP_zero _ _ _, .mem _ _, _, _, _, _, h
  | .modP_zero _ _ _, .const _, _, _, _, _, h | .modP_zero _ _ _, .neg _, _, _, _, _, h
  | .modP_zero _ _ _, .and _ _, _, _, _, _, h | .modP_zero _ _ _, .or _ _, _, _, _, _, h
  | .modP_zero _ _ _, .bAll _ _ _, _, _, _, _, h | .modP_zero _ _ _, .bEx _ _ _, _, _, _, _, h => by
      cases h

private structure V0Mod2Cmp (Γ Δ : List M2Form) where
  d : Nat
  M : Nat
  e : Nat
  hM : 1 ≤ M
  compile : ∀ {n B E_env : Nat}, n + 2 ≤ B → 1 ≤ E_env →
    ∀ (ρ : Nat → Nat), (∀ y, ρ y ≤ B ^ E_env) →
    { D : AC0ModPFregeDerivation 2 hp2 ([] : CNF n) d (pwModPSequent hp2 n ρ Γ Δ) //
      D.symbolSize ≤ (2 + B) ^ (E_env * M * e) }

private theorem m2MemContr {α : Type*} {x : α} {xs : List α} {z : α} (hz : z ∈ x :: x :: xs) :
    z ∈ x :: xs :=
  (List.mem_cons.mp hz).elim (fun h => h ▸ List.mem_cons_self) id

private theorem m2MemExch {α : Type*} (xs ys : List α) (a b : α) {z : α}
    (hz : z ∈ xs ++ b :: a :: ys) : z ∈ xs ++ a :: b :: ys := by
  rcases List.mem_append.mp hz with h | h
  · exact List.mem_append_left _ h
  · apply List.mem_append_right
    rcases List.mem_cons.mp h with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)

private def m2CmpOfV0ModP {Γ Δ : List M2Form} (π₀ : V0ModPProof 2 Γ Δ) : V0Mod2Cmp Γ Δ where
  d := v0DepthBound π₀
  M := v0EnvMult π₀
  e := v0SizeExp π₀
  hM := v0EnvMult_pos π₀
  compile hB hE ρ hρ := compileV0ModPProof hp2 hB π₀ hE ρ hρ

private def m2CmpStruct {Γ₁ Δ₁ Γ₂ Δ₂ : List M2Form} (c : V0Mod2Cmp Γ₁ Δ₁)
    (hL : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (hR : ∀ δ ∈ Δ₁, δ ∈ Δ₂) : V0Mod2Cmp Γ₂ Δ₂ where
  d := max (seqMaxQDepth Γ₂ Δ₂) c.d
  M := c.M
  e := max c.e (seqSizeBound Γ₂ Δ₂) + 2
  hM := c.hM
  compile hB hE ρ hρ :=
    let hsub := c.compile hB hE ρ hρ
    pwCompileStruct hp2 hB hE c.hM ρ hρ c.e hsub.1 hsub.2
      (fun _ hz => by obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hz; exact List.mem_map_of_mem (hL γ hγ))
      (fun _ hz => by obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hz; exact List.mem_map_of_mem (hR δ hδ))

private def m2CmpCut {Γ Δ : List M2Form} (φ : M2Form)
    (c₁ : V0Mod2Cmp Γ (φ :: Δ)) (c₂ : V0Mod2Cmp (φ :: Γ) Δ) : V0Mod2Cmp Γ Δ where
  d := max (seqMaxQDepth Γ Δ) (max c₁.d c₂.d)
  M := max c₁.M c₂.M
  e := max c₁.e c₂.e + seqSizeBound Γ Δ + 3
  hM := Nat.le_trans c₁.hM (Nat.le_max_left ..)
  compile {n B E_env} hB hE ρ hρ := by
    let K := 2 + B
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    let h1 := c₁.compile hB hE ρ hρ
    let h2 := c₂.compile hB hE ρ hρ
    have hd1 : c₁.d ≤ max (seqMaxQDepth Γ Δ) (max c₁.d c₂.d) :=
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have hd2 : c₂.d ≤ max (seqMaxQDepth Γ Δ) (max c₁.d c₂.d) :=
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
    have hds : (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
        (Δ.map (pwTranslateModP hp2 n ρ))).depth ≤ max (seqMaxQDepth Γ Δ) (max c₁.d c₂.d) :=
      Nat.le_trans (pwModPSequent_depth_le hp2 n ρ Γ Δ) (Nat.le_max_left ..)
    have heq1 : pwModPSequent hp2 n ρ Γ (φ :: Δ) =
        AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
          (pwTranslateModP hp2 n ρ φ :: Δ.map (pwTranslateModP hp2 n ρ)) := by
      dsimp only [pwModPSequent]; rw [List.map_cons]
    have heq2 : pwModPSequent hp2 n ρ (φ :: Γ) Δ =
        AC0ModPSequent.mk (pwTranslateModP hp2 n ρ φ :: Γ.map (pwTranslateModP hp2 n ρ))
          (Δ.map (pwTranslateModP hp2 n ρ)) := by
      dsimp only [pwModPSequent]; rw [List.map_cons]
    let D1w := castDeriv heq1 (h1.1.weakenDepth hd1)
    let D2w := castDeriv heq2 (h2.1.weakenDepth hd2)
    have Dc := pwCutWrap hp2 D1w D2w hds
    refine ⟨Dc.1, ?_⟩
    have h1w : D1w.symbolSize = h1.1.symbolSize := by
      dsimp only [D1w]; rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
    have h2w : D2w.symbolSize = h2.1.symbolSize := by
      dsimp only [D2w]; rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
    have hc : Dc.1.symbolSize ≤ h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp2 n ρ Γ Δ).size := by
      calc Dc.1.symbolSize ≤ D1w.symbolSize + D2w.symbolSize + _ := Dc.2
        _ = h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp2 n ρ Γ Δ).size := by rw [h1w, h2w]; rfl
    let Mtop := max c₁.M c₂.M
    have hMt : 1 ≤ Mtop := Nat.le_trans c₁.hM (Nat.le_max_left ..)
    let es := max c₁.e c₂.e + seqSizeBound Γ Δ
    have hs1 : h1.1.symbolSize ≤ K ^ (E_env * Mtop * es) := Nat.le_trans h1.2 (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)) (by dsimp only [es]; omega)))
    have hs2 : h2.1.symbolSize ≤ K ^ (E_env * Mtop * es) := Nat.le_trans h2.2 (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_right ..)) (by dsimp only [es]; omega)))
    have hss : (pwModPSequent hp2 n ρ Γ Δ).size ≤ K ^ (E_env * Mtop * es) := Nat.le_trans
      (pwModPSequent_size_le_pow hp2 hB hE ρ hρ Γ Δ)
      (nat_pow_mono (by omega) (Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left E_env hMt) (Nat.le_add_left ..)))
    have h3 := const_mul_pow_le hK3 (Nat.mul_pos hE hMt) (by decide : 3 ≤ 3 ^ 3)
      (Nat.le_refl (K ^ (E_env * Mtop * es)))
    exact Nat.le_trans hc (Nat.le_trans (by omega :
      h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp2 n ρ Γ Δ).size ≤ 3 * K ^ (E_env * Mtop * es)) h3)

private def m2CmpNeg (isLeft : Bool) {Γ Δ : List M2Form} (φ : M2Form)
    (c : V0Mod2Cmp (cond isLeft Γ (φ :: Γ)) (cond isLeft (φ :: Δ) Δ)) :
    V0Mod2Cmp (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ)) where
  d := max (seqMaxQDepth (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ))) c.d
  M := c.M
  e := max c.e (seqSizeBound (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ))) + 2
  hM := c.hM
  compile {n B E_env} hB hE ρ hρ := by
    let h_ih := c.compile hB hE ρ hρ
    let Γo := cond isLeft (φ.neg :: Γ) Γ
    let Δo := cond isLeft Δ (φ.neg :: Δ)
    have hds : (pwModPSequent hp2 n ρ Γo Δo).depth ≤ max (seqMaxQDepth Γo Δo) c.d :=
      Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
    cases isLeft with
    | true =>
        dsimp only [cond, Γo, Δo] at hds h_ih ⊢
        have hin : pwModPSequent hp2 n ρ Γ (φ :: Δ) =
            AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
              (pwTranslateModP hp2 n ρ φ :: Δ.map (pwTranslateModP hp2 n ρ)) := by
          dsimp only [pwModPSequent]; rw [List.map_cons]
        let Dn := negLDeriv (castDeriv hin h_ih.1)
        have hns := negLDeriv_symbolSize (castDeriv hin h_ih.1)
        have hout : AC0ModPSequent.mk ((pwTranslateModP hp2 n ρ φ).neg :: Γ.map (pwTranslateModP hp2 n ρ))
            (Δ.map (pwTranslateModP hp2 n ρ)) = pwModPSequent hp2 n ρ (φ.neg :: Γ) Δ := by
          dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_6]
        refine ⟨castDeriv hout (Dn.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hns, castDeriv_symbolSize, hout]
        exact pwUnarySizeBound hB hE c.hM ρ hρ (φ.neg :: Γ) Δ hp2 _ _ h_ih.2 (Nat.le_refl _)
    | false =>
        dsimp only [cond, Γo, Δo] at hds h_ih ⊢
        have hin : pwModPSequent hp2 n ρ (φ :: Γ) Δ =
            AC0ModPSequent.mk (pwTranslateModP hp2 n ρ φ :: Γ.map (pwTranslateModP hp2 n ρ))
              (Δ.map (pwTranslateModP hp2 n ρ)) := by
          dsimp only [pwModPSequent]; rw [List.map_cons]
        let Dn := negRDeriv (castDeriv hin h_ih.1)
        have hns := negRDeriv_symbolSize (castDeriv hin h_ih.1)
        have hout : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
            ((pwTranslateModP hp2 n ρ φ).neg :: Δ.map (pwTranslateModP hp2 n ρ)) =
            pwModPSequent hp2 n ρ Γ (φ.neg :: Δ) := by
          dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_6]
        refine ⟨castDeriv hout (Dn.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hns, castDeriv_symbolSize, hout]
        exact pwUnarySizeBound hB hE c.hM ρ hρ Γ (φ.neg :: Δ) hp2 _ _ h_ih.2 (Nat.le_refl _)

private def m2CmpProj (isAndL isSnd : Bool) {Γ Δ : List M2Form} (φ ψ : M2Form)
    (c : V0Mod2Cmp (cond isAndL (cond isSnd ψ φ :: Γ) Γ) (cond isAndL Δ (cond isSnd ψ φ :: Δ))) :
    V0Mod2Cmp (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ)) where
  d := max (seqMaxQDepth (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ))) c.d
  M := c.M
  e := max c.e (seqSizeBound (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ))) + 2
  hM := c.hM
  compile {n B E_env} hB hE ρ hρ := by
    let h_ih := c.compile hB hE ρ hρ
    let k := cond isSnd 1 0
    let fs := [pwTranslateModP hp2 n ρ φ, pwTranslateModP hp2 n ρ ψ]
    have hk : k < fs.length := by cases isSnd <;> simp [k, fs]
    cases isAndL with
    | true =>
        dsimp only [cond] at h_ih ⊢
        have hds : (pwModPSequent hp2 n ρ (φ.and ψ :: Γ) Δ).depth ≤ max (seqMaxQDepth (φ.and ψ :: Γ) Δ) c.d :=
          Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
        have hin : pwModPSequent hp2 n ρ (cond isSnd ψ φ :: Γ) Δ =
            AC0ModPSequent.mk (fs.getD k (.const true) :: Γ.map (pwTranslateModP hp2 n ρ))
              (Δ.map (pwTranslateModP hp2 n ρ)) := by cases isSnd <;> simp [k, fs, pwModPSequent]
        let Da := andLDeriv (k := k) (fs := fs) hk (castDeriv hin h_ih.1)
        have has := andLDeriv_symbolSize (k := k) (fs := fs) hk (castDeriv hin h_ih.1)
        have hout : AC0ModPSequent.mk (.bigAnd fs :: Γ.map (pwTranslateModP hp2 n ρ))
            (Δ.map (pwTranslateModP hp2 n ρ)) = pwModPSequent hp2 n ρ (φ.and ψ :: Γ) Δ := by
          dsimp only [pwModPSequent, fs]; rw [List.map_cons, pwTranslateModP.eq_7]
        refine ⟨castDeriv hout (Da.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, has, castDeriv_symbolSize, hout]
        exact pwUnarySizeBound hB hE c.hM ρ hρ (φ.and ψ :: Γ) Δ hp2 _ _ h_ih.2 (Nat.le_refl _)
    | false =>
        dsimp only [cond] at h_ih ⊢
        have hds : (pwModPSequent hp2 n ρ Γ (φ.or ψ :: Δ)).depth ≤ max (seqMaxQDepth Γ (φ.or ψ :: Δ)) c.d :=
          Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
        have hin : pwModPSequent hp2 n ρ Γ (cond isSnd ψ φ :: Δ) =
            AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
              (fs.getD k (.const false) :: Δ.map (pwTranslateModP hp2 n ρ)) := by
          cases isSnd <;> simp [k, fs, pwModPSequent]
        let Do := orRDeriv (k := k) (fs := fs) hk (castDeriv hin h_ih.1)
        have hos := orRDeriv_symbolSize (k := k) (fs := fs) hk (castDeriv hin h_ih.1)
        have hout : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
            (.bigOr fs :: Δ.map (pwTranslateModP hp2 n ρ)) = pwModPSequent hp2 n ρ Γ (φ.or ψ :: Δ) := by
          dsimp only [pwModPSequent, fs]; rw [List.map_cons, pwTranslateModP.eq_8]
        refine ⟨castDeriv hout (Do.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hos, castDeriv_symbolSize, hout]
        exact pwUnarySizeBound hB hE c.hM ρ hρ Γ (φ.or ψ :: Δ) hp2 _ _ h_ih.2 (Nat.le_refl _)

private def m2CmpPair (isAndR : Bool) {Γ Δ : List M2Form} (φ ψ : M2Form)
    (c₁ : V0Mod2Cmp (cond isAndR Γ (φ :: Γ)) (cond isAndR (φ :: Δ) Δ))
    (c₂ : V0Mod2Cmp (cond isAndR Γ (ψ :: Γ)) (cond isAndR (ψ :: Δ) Δ)) :
    V0Mod2Cmp (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ) where
  d := max (seqMaxQDepth (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ)) (max c₁.d c₂.d)
  M := max c₁.M c₂.M
  e := max c₁.e c₂.e + seqSizeBound (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ) + 3
  hM := Nat.le_trans c₁.hM (Nat.le_max_left ..)
  compile {n B E_env} hB hE ρ hρ := by
    let h1 := c₁.compile hB hE ρ hρ
    let h2 := c₂.compile hB hE ρ hρ
    let Γo := cond isAndR Γ (φ.or ψ :: Γ)
    let Δo := cond isAndR (φ.and ψ :: Δ) Δ
    have hds : (pwModPSequent hp2 n ρ Γo Δo).depth ≤ max (seqMaxQDepth Γo Δo) (max c₁.d c₂.d) :=
      Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
    let Dp : { D : AC0ModPFregeDerivation 2 hp2 ([] : CNF n)
        (max (seqMaxQDepth Γo Δo) (max c₁.d c₂.d)) (pwModPSequent hp2 n ρ Γo Δo) //
        D.symbolSize ≤ 2 * max h1.1.symbolSize h2.1.symbolSize + (pwModPSequent hp2 n ρ Γo Δo).size + 1 } := by
      cases isAndR with
      | true =>
          dsimp only [cond, Γo, Δo] at h1 h2 hds ⊢
          let D1w := castDeriv (by dsimp only [pwModPSequent]) (h1.1.weakenDepth (Nat.le_max_left c₁.d c₂.d))
          let D2w := castDeriv (by dsimp only [pwModPSequent]) (h2.1.weakenDepth (Nat.le_max_right c₁.d c₂.d))
          have Da := pwAndRPair hp2 D1w D2w
          have hout : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp2 n ρ))
              (.bigAnd [pwTranslateModP hp2 n ρ φ, pwTranslateModP hp2 n ρ ψ] ::
                Δ.map (pwTranslateModP hp2 n ρ)) = pwModPSequent hp2 n ρ Γ (φ.and ψ :: Δ) := by
            dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_7]
          refine ⟨castDeriv hout (Da.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
          rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
          have h1w : D1w.symbolSize = h1.1.symbolSize := by
            dsimp only [D1w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
          have h2w : D2w.symbolSize = h2.1.symbolSize := by
            dsimp only [D2w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
          calc Da.1.symbolSize ≤ 2 * max D1w.symbolSize D2w.symbolSize + _ + 1 := Da.2
            _ = _ := by rw [h1w, h2w, hout]
      | false =>
          dsimp only [cond, Γo, Δo] at h1 h2 hds ⊢
          let D1w := castDeriv (by dsimp only [pwModPSequent]) (h1.1.weakenDepth (Nat.le_max_left c₁.d c₂.d))
          let D2w := castDeriv (by dsimp only [pwModPSequent]) (h2.1.weakenDepth (Nat.le_max_right c₁.d c₂.d))
          have Do := pwOrLPair hp2 D1w D2w
          have hout : AC0ModPSequent.mk (.bigOr [pwTranslateModP hp2 n ρ φ, pwTranslateModP hp2 n ρ ψ] ::
              Γ.map (pwTranslateModP hp2 n ρ)) (Δ.map (pwTranslateModP hp2 n ρ)) =
              pwModPSequent hp2 n ρ (φ.or ψ :: Γ) Δ := by
            dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_8]
          refine ⟨castDeriv hout (Do.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., hout ▸ hds⟩)), ?_⟩
          rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
          have h1w : D1w.symbolSize = h1.1.symbolSize := by
            dsimp only [D1w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
          have h2w : D2w.symbolSize = h2.1.symbolSize := by
            dsimp only [D2w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
          calc Do.1.symbolSize ≤ 2 * max D1w.symbolSize D2w.symbolSize + _ + 1 := Do.2
            _ = _ := by rw [h1w, h2w, hout]
    exact ⟨Dp.1, pwBinaryPairSizeBound hB hE c₁.hM c₂.hM ρ hρ Γo Δo hp2 _ _ _ h1.2 h2.2 Dp.2⟩

private def m2CmpBQuantInst (isAllL : Bool) {Γ Δ : List M2Form} (x : Nat) (b s : NumTerm) (φ : M2Form)
    (c : V0Mod2Cmp (cond isAllL (φ.substNum x s :: Γ) Γ) (cond isAllL Δ (φ.substNum x s :: Δ))) :
    V0Mod2Cmp (cond isAllL (.lt s b :: .bAll x b φ :: Γ) (.lt s b :: Γ))
      (cond isAllL Δ (.bEx x b φ :: Δ)) where
  d := max (seqMaxQDepth (cond isAllL (.lt s b :: .bAll x b φ :: Γ) (.lt s b :: Γ))
    (cond isAllL Δ (.bEx x b φ :: Δ))) c.d
  M := c.M
  e := max c.e (seqSizeBound (cond isAllL (.lt s b :: .bAll x b φ :: Γ) (.lt s b :: Γ))
    (cond isAllL Δ (.bEx x b φ :: Δ))) + 4
  hM := c.hM
  compile {n B E_env} hB hE ρ hρ := by
    let K := 2 + B
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    let N := NumTerm.evalLen ρ (singleLen n) b
    let sv := NumTerm.evalLen ρ (singleLen n) s
    let Γo := cond isAllL (.lt s b :: .bAll x b φ :: Γ) (.lt s b :: Γ)
    let Δo := cond isAllL Δ (.bEx x b φ :: Δ)
    let dt := max (seqMaxQDepth Γo Δo) c.d
    have hds : (pwModPSequent hp2 n ρ Γo Δo).depth ≤ dt :=
      Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
    have hszs := pwModPSequent_size_le_pow hp2 hB hE ρ hρ Γo Δo
    let em := max c.e (seqSizeBound Γo Δo)
    by_cases hlt : sv < N
    · let h_ih := c.compile hB hE ρ hρ
      let fs := (List.range N).map fun i => pwTranslateModP hp2 n (updateEnv ρ x i) φ
      let Γt := Γ.map (pwTranslateModP hp2 n ρ)
      let Δt := Δ.map (pwTranslateModP hp2 n ρ)
      let opGate := cond isAllL (AC0ModPCircuit.bigAnd fs) (AC0ModPCircuit.bigOr fs)
      let subSeq : AC0ModPSequent 2 n := cond isAllL ⟨opGate :: Γt, Δt⟩ ⟨Γt, opGate :: Δt⟩
      have h_op : { D : AC0ModPFregeDerivation 2 hp2 ([] : CNF n) (max c.d subSeq.depth) subSeq //
          D.symbolSize = h_ih.1.symbolSize + subSeq.size } := by
        cases isAllL with
        | true =>
            dsimp only [cond, subSeq, opGate, Γt, Δt] at h_ih ⊢
            have heq : pwTranslateModP hp2 n ρ (φ.substNum x s) = fs.getD sv (.const true) := by
              rw [pwTranslateModP_substNum]
              exact (getD_map_range (fun i => pwTranslateModP hp2 n (updateEnv ρ x i) φ) (.const true) N sv hlt).symm
            let D_op := andLDeriv (k := sv) (fs := fs) (by rw [List.length_map, List.length_range]; exact hlt)
              (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, heq]) h_ih.1)
            have has := andLDeriv_symbolSize (k := sv) (fs := fs)
              (by rw [List.length_map, List.length_range]; exact hlt)
              (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, heq]) h_ih.1)
            exact ⟨D_op, has.trans (by rw [castDeriv_symbolSize])⟩
        | false =>
            dsimp only [cond, subSeq, opGate, Γt, Δt] at h_ih ⊢
            have heq : pwTranslateModP hp2 n ρ (φ.substNum x s) = fs.getD sv (.const false) := by
              rw [pwTranslateModP_substNum]
              exact (getD_map_range (fun i => pwTranslateModP hp2 n (updateEnv ρ x i) φ) (.const false) N sv hlt).symm
            let D_op := orRDeriv (k := sv) (fs := fs) (by rw [List.length_map, List.length_range]; exact hlt)
              (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, heq]) h_ih.1)
            have hos := orRDeriv_symbolSize (k := sv) (fs := fs)
              (by rw [List.length_map, List.length_range]; exact hlt)
              (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, heq]) h_ih.1)
            exact ⟨D_op, hos.trans (by rw [castDeriv_symbolSize])⟩
      have heq_out : AC0ModPSequent.mk (pwTranslateModP hp2 n ρ (.lt s b) :: subSeq.lhs) subSeq.rhs =
          pwModPSequent hp2 n ρ Γo Δo := by
        cases isAllL
        · dsimp only [cond, subSeq, opGate, Γt, Δt, pwModPSequent, Γo, Δo, fs, N]
          rw [List.map_cons, List.map_cons, pwTranslateModP.eq_10]
        · dsimp only [cond, subSeq, opGate, Γt, Δt, pwModPSequent, Γo, Δo, fs, N]
          rw [List.map_cons, List.map_cons, pwTranslateModP.eq_9]
      have h_sub_d : subSeq.depth ≤ dt := by
        have hsl : subSeq.depth ≤ (pwModPSequent hp2 n ρ Γo Δo).depth := by
          rw [← heq_out]; dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]; omega
        exact hsl.trans hds
      have Dw := pwStructWrap (d₂ := dt) (S₂ := pwModPSequent hp2 n ρ Γo Δo) hp2
        (h_op.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., h_sub_d⟩))
        (fun z hz => by rw [← heq_out]; exact List.mem_cons_of_mem _ hz)
        (fun z hz => by rw [← heq_out]; exact hz) (Nat.max_le.mpr ⟨Nat.le_refl _, hds⟩)
      refine ⟨Dw.1, ?_⟩
      have hw : Dw.1.symbolSize = h_ih.1.symbolSize + subSeq.size + (pwModPSequent hp2 n ρ Γo Δo).size :=
        Dw.2.trans (by rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, h_op.2])
      have hsub_sz : subSeq.size ≤ (pwModPSequent hp2 n ρ Γo Δo).size := by
        rw [← heq_out]; dsimp only [AC0ModPSequent.size, listSumSize_cons_pw]; omega
      have h1 : h_ih.1.symbolSize ≤ K ^ (E_env * c.M * em) :=
        Nat.le_trans h_ih.2 (nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
      have h2 : (pwModPSequent hp2 n ρ Γo Δo).size ≤ K ^ (E_env * c.M * em) :=
        Nat.le_trans hszs (nat_pow_mono (by omega) (Nat.mul_le_mul
          (by simpa using Nat.mul_le_mul_left E_env c.hM) (Nat.le_max_right ..)))
      have h3 := const_mul_pow_le hK3 (Nat.mul_pos hE c.hM) (by decide : 3 ≤ 3 ^ 4)
        (Nat.le_refl (K ^ (E_env * c.M * em)))
      exact Nat.le_trans (by omega : Dw.1.symbolSize ≤ 3 * K ^ (E_env * c.M * em)) h3
    · have hcf : pwTranslateModP hp2 n ρ (.lt s b) = .const false := by
        rw [pwTranslateModP.eq_3]; simp [sv, N, hlt]
      have hmem : AC0ModPCircuit.const (p := 2) (n := n) false ∈ (pwModPSequent hp2 n ρ Γo Δo).lhs := by
        cases isAllL <;> (dsimp only [cond, pwModPSequent, Γo]; rw [List.map_cons, hcf]; exact List.mem_cons_self)
      have D0 := emitFromConstFalse hp2 ([] : CNF n)
        (pwModPSequent hp2 n ρ Γo Δo).lhs (pwModPSequent hp2 n ρ Γo Δo).rhs hmem
      refine ⟨D0.1.weakenDepth hds, ?_⟩
      rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      have h2 : (pwModPSequent hp2 n ρ Γo Δo).size ≤ K ^ (E_env * c.M * em) :=
        Nat.le_trans hszs (nat_pow_mono (by omega) (Nat.mul_le_mul
          (by simpa using Nat.mul_le_mul_left E_env c.hM) (Nat.le_max_right ..)))
      have hpos : 1 ≤ K ^ (E_env * c.M * em) := Nat.pow_pos (by omega)
      have h5 := const_mul_pow_le hK3 (Nat.mul_pos hE c.hM) (by decide : 5 ≤ 3 ^ 4)
        (Nat.le_refl (K ^ (E_env * c.M * em)))
      exact Nat.le_trans D0.2 (Nat.le_trans (by omega : (pwModPSequent hp2 n ρ Γo Δo).size + 4 ≤
        5 * K ^ (E_env * c.M * em)) h5)

private def m2CmpBQuant (isAll : Bool) (x : Nat) (b : NumTerm) (φ : M2Form)
    (Γ Δ : List M2Form) (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ ∀ δ ∈ Δ, δ.maxVar < x)
    (c : V0Mod2Cmp (if isAll then .lt (.var x) b :: Γ else .lt (.var x) b :: φ :: Γ)
      (if isAll then φ :: Δ else Δ)) :
    V0Mod2Cmp (if isAll then Γ else .bEx x b φ :: Γ) (if isAll then .bAll x b φ :: Δ else Δ) where
  d := max (seqMaxQDepth (if isAll then Γ else .bEx x b φ :: Γ)
    (if isAll then .bAll x b φ :: Δ else Δ)) c.d
  M := b.polyExp * c.M
  e := b.polyExp * (max c.e (seqSizeBound (if isAll then Γ else .bEx x b φ :: Γ)
    (if isAll then .bAll x b φ :: Δ else Δ)) + 3) + 6
  hM := Nat.mul_pos (numTerm_polyExp_pos b) c.hM
  compile {n B E_env} hB hE ρ hρ :=
    compileBQuant hp2 hB hE ρ hρ isAll x b φ Γ Δ hfresh c.M c.e c.hM (Nat.le_max_left ..)
      (fun i hi => by
        have hsub := c.compile hB (Nat.mul_pos hE (numTerm_polyExp_pos b)) (updateEnv ρ x i)
          (updateEnv_pow_le (by omega) (numTerm_polyExp_pos b) ρ hρ x
            (Nat.le_trans (Nat.le_of_lt hi) (numTerm_evalLen_le_pow hB hE ρ hρ b)))
        refine ⟨hsub.1.weakenDepth (Nat.le_max_right ..), ?_⟩
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, ← Nat.mul_assoc]; exact hsub.2)

private def m2CmpInd {Γ Δ : List M2Form} (x : Nat) (t : NumTerm) (φ : M2Form)
    (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ ∀ δ ∈ Δ, δ.maxVar < x)
    (c₀ : V0Mod2Cmp Γ (φ.substNum x .zero :: Δ))
    (cs : V0Mod2Cmp (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ)) :
    V0Mod2Cmp Γ (φ.substNum x t :: Δ) where
  d := max (seqMaxQDepth Γ (φ.substNum x t :: Δ) + 3) (max c₀.d cs.d)
  M := max c₀.M (t.polyExp * cs.M)
  e := max c₀.e (t.polyExp * (max cs.e (φ.sizeExp + seqSizeBound Γ (φ.substNum x t :: Δ) + 4) + 3) + 2) + 3
  hM := Nat.le_trans c₀.hM (Nat.le_max_left ..)
  compile {n B E_env} hB hE ρ hρ := by
    let K := 2 + B
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    let dt := max (seqMaxQDepth Γ (φ.substNum x t :: Δ) + 3) (max c₀.d cs.d)
    let Mtop := max c₀.M (t.polyExp * cs.M)
    have hMt : 1 ≤ Mtop := Nat.le_trans c₀.hM (Nat.le_max_left ..)
    have hk_le := numTerm_evalLen_le_pow hB hE ρ hρ t
    have hd_φ : φ.qdepth ≤ dt := by
      have hq : φ.qdepth = (φ.substNum x t).qdepth := (qdepth_substNum x t φ).symm
      have hle : (φ.substNum x t).qdepth ≤ seqMaxQDepth Γ (φ.substNum x t :: Δ) := by
        dsimp only [seqMaxQDepth, listMaxQDepth]; omega
      dsimp only [dt]; omega
    let D_loop := compileIndLoop hp2 hB hE ρ hρ x t φ Γ Δ hfresh Mtop c₀.e cs.e hMt hk_le
      (by dsimp only [dt]; exact Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_max_left ..)) hd_φ
      (by
        have h0 := c₀.compile hB hE ρ hρ
        refine ⟨h0.1.weakenDepth (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)), ?_⟩
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
        exact Nat.le_trans h0.2 (nat_pow_mono (by omega)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)))))
      (fun i hi => by
        have hup := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
          (Nat.le_trans (Nat.le_of_lt hi) hk_le)
        have hs := cs.compile hB (Nat.mul_pos hE (numTerm_polyExp_pos t)) (updateEnv ρ x i) hup
        refine ⟨hs.1.weakenDepth (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)), ?_⟩
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have hmul : E_env * t.polyExp * cs.M * cs.e ≤ E_env * Mtop * cs.e := by
          rw [Nat.mul_assoc E_env t.polyExp cs.M]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env (Nat.le_max_right ..))
        exact Nat.le_trans hs.2 (nat_pow_mono (by omega) hmul))
      (NumTerm.evalLen ρ (singleLen n) t) (Nat.le_refl _)
    refine ⟨castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP_substNum]) D_loop.1, ?_⟩
    rw [castDeriv_symbolSize]
    let k := NumTerm.evalLen ρ (singleLen n) t
    have hk_e : k ≤ K ^ (E_env * Mtop * t.polyExp) := Nat.le_trans hk_le
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_left B 2) _)
        (nat_pow_mono (by omega) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right E_env hMt))))
    let est := max cs.e (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3)
    have h_prod : k * K ^ (E_env * Mtop * (est + 2)) ≤ K ^ (E_env * Mtop * (t.polyExp + (est + 2))) := by
      have h1 := Nat.mul_le_mul_right (K ^ (E_env * Mtop * (est + 2))) hk_e
      have hp : K ^ (E_env * Mtop * t.polyExp) * K ^ (E_env * Mtop * (est + 2)) =
          K ^ (E_env * Mtop * (t.polyExp + (est + 2))) := by rw [← Nat.pow_add, ← Nat.mul_add]
      exact hp ▸ h1
    let U := max cs.e (φ.sizeExp + seqSizeBound Γ (φ.substNum x t :: Δ) + 4)
    have htp_pos : 1 ≤ t.polyExp := numTerm_polyExp_pos t
    have h_exp_le : t.polyExp + (est + 2) ≤ t.polyExp * (U + 3) + 2 := by
      have h_seq_le : seqSizeBound Γ Δ ≤ seqSizeBound Γ (φ.substNum x t :: Δ) := by
        dsimp only [seqSizeBound, seqMaxSizeExp, listMaxSizeExp, List.length_cons]
        have h1 : listMaxSizeExp Δ ≤ max (φ.substNum x t).sizeExp (listMaxSizeExp Δ) := Nat.le_max_right ..
        omega
      have ha : cs.e ≤ t.polyExp * U := Nat.le_trans (Nat.le_max_left ..) (Nat.le_mul_of_pos_left _ htp_pos)
      have hb : φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3 ≤ t.polyExp * U := by
        have h1 : φ.sizeExp + seqSizeBound Γ Δ + 4 ≤ U :=
          Nat.le_trans (by omega) (Nat.le_max_right ..)
        have h2 := Nat.mul_le_mul_left t.polyExp h1
        have h3 := Nat.le_mul_of_pos_left (seqSizeBound Γ Δ) htp_pos
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm t.polyExp φ.sizeExp] at h2; omega
      have hsm : est ≤ t.polyExp * U := Nat.max_le.mpr ⟨ha, hb⟩
      rw [Nat.mul_add]; omega
    let efin := max c₀.e (t.polyExp * (U + 3) + 2)
    have hb0 : K ^ (E_env * Mtop * c₀.e) ≤ K ^ (E_env * Mtop * efin) :=
      nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
    have hbs : k * K ^ (E_env * Mtop * (est + 2)) ≤ K ^ (E_env * Mtop * efin) :=
      Nat.le_trans h_prod (nat_pow_mono (by omega)
        (Nat.mul_le_mul_left (E_env * Mtop) (Nat.le_trans h_exp_le (Nat.le_max_right ..))))
    have htwo := const_mul_pow_le hK3 (Nat.mul_pos hE hMt) (by decide : 2 ≤ 3 ^ 3)
      (Nat.le_refl (K ^ (E_env * Mtop * efin)))
    exact Nat.le_trans D_loop.2 (Nat.le_trans (by omega :
      K ^ (E_env * Mtop * c₀.e) + k * K ^ (E_env * Mtop * (est + 2)) ≤ 2 * K ^ (E_env * Mtop * efin)) htwo)

private theorem m2SeqNilD {n d : Nat} : ∀ z ∈ ([] : List (AC0ModPFormula 2 n)), z.depth ≤ d :=
  list_mem_depth_nil d

private theorem m2SeqConsD {n d : Nat} {a : AC0ModPFormula 2 n} {xs : List (AC0ModPFormula 2 n)}
    (ha : a.depth ≤ d) (hxs : ∀ z ∈ xs, z.depth ≤ d) : ∀ z ∈ a :: xs, z.depth ≤ d :=
  list_mem_depth_cons ha hxs

private theorem m2PermArith {zsLen zsSum S : Nat} (hS : 2 ≤ S)
    (hl : zsLen + 1 ≤ S) (hs : zsSum + 8 ≤ S) :
    900 * 2 * (zsLen + 1) * (zsLen + 1) * (zsSum + 8) + (zsSum * 2 + 12) ≤ 900 * S ^ 4 + 3 * S := by
  have hp4 : 2 * (zsLen + 1) * (zsLen + 1) * (zsSum + 8) ≤ S ^ 4 := by
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hS hl) hl) hs
    have heq : S * S * S * S = S ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [← heq]; exact h4
  have h1 : 900 * 2 * (zsLen + 1) * (zsLen + 1) * (zsSum + 8) ≤ 900 * S ^ 4 := by
    have hre : 900 * 2 * (zsLen + 1) * (zsLen + 1) * (zsSum + 8) =
        900 * (2 * (zsLen + 1) * (zsLen + 1) * (zsSum + 8)) := by ac_rfl
    rw [hre]; exact Nat.mul_le_mul_left 900 hp4
  exact Nat.add_le_add h1 (by omega)

private def m2CmpMod2StepTrue (x : Nat) (t : NumTerm) (φ : M2Form) :
    V0Mod2Cmp [φ.substNum x t]
      [(SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff (.neg (.modP_zero x t φ))] where
  d := φ.qdepth + 3
  M := 1
  e := 4 * (t.polyExp * (φ.sizeExp + 1) + 4) + 18
  hM := Nat.le_refl 1
  compile {n B E_env} hB hE ρ hρ := by
    let K := 2 + B
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    let N := NumTerm.evalLen ρ (singleLen n) t
    let f : Nat → AC0ModPFormula 2 n := fun i => pwTranslateModP hp2 n (updateEnv ρ x i) φ
    let fs := (List.range N).map f
    let fN := f N
    let r0 : Fin 2 := ⟨0, hp2⟩
    let r1 : Fin 2 := ⟨1, by decide⟩
    let gOld : AC0ModPFormula 2 n := .modPGate r0 fs
    let gNew : AC0ModPFormula 2 n := .modPGate r0 (fs ++ [fN])
    let gCons : AC0ModPFormula 2 n := .modPGate r0 (fN :: fs)
    let gParity : AC0ModPFormula 2 n := .modPGate r1 fs
    let negOld : AC0ModPFormula 2 n := .neg gOld
    let d := φ.qdepth + 3
    let eS := t.polyExp * (φ.sizeExp + 1) + 4
    let S := K ^ (E_env * eS)
    have hS1 : 1 ≤ S := Nat.pow_pos (by omega)
    have htp_pos : 1 ≤ t.polyExp * (φ.sizeExp + 1) :=
      Nat.mul_pos (numTerm_polyExp_pos t) (Nat.succ_pos φ.sizeExp)
    have htp_prod : t.polyExp * (φ.sizeExp + 1) = t.polyExp * φ.sizeExp + t.polyExp := by
      rw [Nat.mul_add, Nat.mul_one]
    have ht_le_eS : t.polyExp + 1 ≤ eS := by dsimp only [eS]; rw [htp_prod]; omega
    have hbase_le_eS : t.polyExp * (φ.sizeExp + 1) + 3 ≤ eS := by dsimp only [eS]; omega
    have hN_le : N ≤ K ^ (E_env * t.polyExp) :=
      Nat.le_trans (numTerm_evalLen_le_pow hB hE ρ hρ t) (Nat.pow_le_pow_left (Nat.le_add_left B 2) _)
    have hf_d : ∀ i, (f i).depth ≤ φ.qdepth := fun i => pwTranslateModP_depth_le hp2 n φ _
    have hf_sz : ∀ i ≤ N, (f i).size ≤ K ^ (E_env * t.polyExp * φ.sizeExp) := fun i hi => by
      have hρ' := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
        (Nat.le_trans hi (numTerm_evalLen_le_pow hB hE ρ hρ t))
      exact Nat.le_trans (pwTranslateModP_size_le_pow_env hp2 hB (Nat.mul_pos hE (numTerm_polyExp_pos t))
        (updateEnv ρ x i) hρ' φ) (Nat.pow_le_pow_left (Nat.le_add_left B 2) _)
    have hfs_base : AC0ModPCircuit.size.listSumSize fs ≤ K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) := by
      have hel : ∀ z ∈ fs, z.size ≤ K ^ (E_env * t.polyExp * φ.sizeExp) := fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact hf_sz i (Nat.le_of_lt (List.mem_range.mp hi))
      have hls := AC0ModPCircuit.listSumSize_le _ fs hel
      rw [List.length_map, List.length_range] at hls
      refine Nat.le_trans hls (Nat.le_trans (Nat.mul_le_mul_right _ hN_le) ?_)
      rw [← Nat.pow_add]
      exact nat_pow_mono (by omega) (by rw [Nat.mul_assoc, Nat.add_comm (E_env * t.polyExp), ← Nat.mul_add, htp_prod])
    have hfN_base : fN.size ≤ K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) := by
      refine Nat.le_trans (hf_sz N (Nat.le_refl N)) (nat_pow_mono (by omega) ?_)
      rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left E_env; rw [htp_prod]; omega
    have hfN_S : fN.size ≤ S :=
      Nat.le_trans hfN_base (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega)))
    have hN_S : (fs ++ [fN]).length + 1 ≤ S := by
      rw [List.length_append, List.length_singleton, List.length_map, List.length_range]
      have h0 : 1 ≤ K ^ (E_env * t.polyExp) := Nat.pow_pos (by omega)
      exact Nat.le_trans (by omega : N + 2 ≤ 3 * K ^ (E_env * t.polyExp))
        (Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 3 ≤ 3 ^ 1) (Nat.le_refl _))
          (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env ht_le_eS)))
    have hfs_S : AC0ModPCircuit.size.listSumSize (fs ++ [fN]) + 8 ≤ S := by
      rw [m2ListSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw]
      have h8 : 8 ≤ 8 * K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) :=
        Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by omega))
      exact Nat.le_trans (by omega : AC0ModPCircuit.size.listSumSize fs + (fN.size + 0) + 8 ≤
          10 * K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))))
        (Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 10 ≤ 3 ^ 3) (Nat.le_refl _))
          (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env hbase_le_eS)))
    have hf_all : ∀ z ∈ fs ++ [fN], z.depth ≤ φ.qdepth := fun z hz => by
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact hf_d i
      · rw [List.mem_singleton.mp h2]; exact hf_d N
    have hfs_d : ∀ z ∈ fs, z.depth ≤ φ.qdepth := fun z hz => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact hf_d i
    have hfc_all : ∀ z ∈ fN :: fs, z.depth ≤ φ.qdepth := m2SeqConsD (hf_d N) hfs_d
    have hfN_d : fN.depth ≤ d := Nat.le_trans (hf_d N) (by dsimp only [d]; omega)
    have hgNew_d : gNew.depth ≤ d := Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hf_all) (by dsimp only [d]; omega)
    have hgOld_d : gOld.depth ≤ d := Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hfs_d) (by dsimp only [d]; omega)
    have hgCons_d : gCons.depth ≤ d := Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hfc_all) (by dsimp only [d]; omega)
    have hgPar_d : gParity.depth ≤ d := Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hfs_d) (by dsimp only [d]; omega)
    have hnegOld_d : negOld.depth ≤ d := by change gOld.depth ≤ d; exact hgOld_d
    have hgNew_S : gNew.size ≤ S := by rw [AC0ModPCircuit.size.eq_6]; omega
    have hgOld_S : gOld.size ≤ S := by
      rw [AC0ModPCircuit.size.eq_6]
      have h1 : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (fs ++ [fN]) := by
        rw [m2ListSumSize_append]; omega
      omega
    have hgCons_S : gCons.size ≤ S := by
      rw [AC0ModPCircuit.size.eq_6, listSumSize_cons_pw]
      rw [m2ListSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw] at hfs_S; omega
    have hgPar_S : gParity.size ≤ S := by
      rw [AC0ModPCircuit.size.eq_6]
      have h1 : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (fs ++ [fN]) := by
        rw [m2ListSumSize_append]; omega
      omega
    have hnegOld_S : negOld.size ≤ 2 * S := by rw [AC0ModPCircuit.size.eq_3]; omega
    have hS4_ge : 4 ≤ S := by
      have h34 : 3 ^ 4 ≤ K ^ (E_env * eS) :=
        Nat.le_trans (Nat.pow_le_pow_left hK3 4) (nat_pow_mono (by omega) (by
          calc 4 ≤ eS := by dsimp only [eS]; omega
            _ ≤ E_env * eS := Nat.le_mul_of_pos_left eS hE))
      dsimp only [S]; omega
    have hperm1 : (fs ++ [fN]).Perm (fN :: fs) := List.perm_append_comm
    let dp1_pair := modPPermDeriv hp2 [] r0 hperm1
    let dp2_pair := modPPermDeriv hp2 [] r0 hperm1.symm
    have hdp1_d : 1 + AC0ModPCircuit.depth.listMaxDepth (fN :: fs) ≤ d := Nat.le_trans
      (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth (fN :: fs) hfc_all) 1) (by dsimp only [d]; omega)
    have hdp2_d : 1 + AC0ModPCircuit.depth.listMaxDepth (fs ++ [fN]) ≤ d := Nat.le_trans
      (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth (fs ++ [fN]) hf_all) 1) (by dsimp only [d]; omega)
    let dp1 := dp1_pair.1.weakenDepth hdp1_d
    let dp2 := dp2_pair.1.weakenDepth hdp2_d
    have h_perm_bd : ∀ (zs : List (AC0ModPFormula 2 n)),
        zs.length + 1 ≤ S → AC0ModPCircuit.size.listSumSize zs + 8 ≤ S →
        900 * 2 * (zs.length + 1) * (zs.length + 1) * (AC0ModPCircuit.size.listSumSize zs + 8) +
          (AC0ModPCircuit.size.listSumSize zs * 2 + 12) ≤ 900 * S ^ 4 + 3 * S :=
      fun _ hzl hzs => m2PermArith (by omega : 2 ≤ S) hzl hzs
    have hcons_len : (fN :: fs).length + 1 ≤ S := by
      rw [List.length_cons]; rw [List.length_append, List.length_singleton] at hN_S; omega
    have hcons_sum : AC0ModPCircuit.size.listSumSize (fN :: fs) + 8 ≤ S := by
      rw [listSumSize_cons_pw]; rw [m2ListSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw] at hfs_S; omega
    have hdp1_S : dp1.symbolSize ≤ 900 * S ^ 4 + 3 * S := by
      dsimp only [dp1]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      exact Nat.le_trans dp1_pair.2 (h_perm_bd (fN :: fs) hcons_len hcons_sum)
    have hdp2_S : dp2.symbolSize ≤ 900 * S ^ 4 + 3 * S := by
      dsimp only [dp2]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      exact Nat.le_trans dp2_pair.2 (h_perm_bd (fs ++ [fN]) hN_S hfs_S)
    have hseq_bd : ∀ (xs ys : List (AC0ModPFormula 2 n)), xs.length ≤ 4 → ys.length ≤ 3 →
        (∀ z ∈ xs, z = negOld ∨ z = gNew ∨ z = gOld ∨ z = gCons ∨ z = gParity ∨ z = fN) →
        (∀ z ∈ ys, z = negOld ∨ z = gNew ∨ z = gOld ∨ z = gCons ∨ z = gParity ∨ z = fN) →
        (AC0ModPSequent.mk xs ys).size ≤ 16 * S := fun xs ys hx hy hxs hys =>
      pwSeqSizeBound43 S hS1 xs ys hx hy
        (fun z hz => by rcases hxs z hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (fun z hz => by rcases hys z hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have hval_out : AC0ModPFregeStep.isValid hp2 [] [] (.modPStepTrueOut r0 fN fs) = true := rfl
    have hval_uniq : AC0ModPFregeStep.isValid hp2 [] [] (.modPUnique r0 r1 fs) = true := by
      dsimp only [AC0ModPFregeStep.isValid, r0, r1]; decide
    have hval_in : AC0ModPFregeStep.isValid hp2 [] [] (.modPStepTrueIn r0 fN fs) = true := rfl
    have hval_exh : AC0ModPFregeStep.isValid hp2 [] [] (.modPExhaust fs) = true := rfl
    have hseq_out : AC0ModPFregeStep.sequent hp2 (.modPStepTrueOut r0 fN fs) = ⟨[fN, gCons], [gParity]⟩ := rfl
    have hseq_uniq : AC0ModPFregeStep.sequent hp2 (.modPUnique r0 r1 fs) = ⟨[gOld, gParity], []⟩ := rfl
    have hseq_in : AC0ModPFregeStep.sequent hp2 (.modPStepTrueIn r0 fN fs) = ⟨[fN, gParity], [gCons]⟩ := rfl
    have hseq_exh : AC0ModPFregeStep.sequent hp2 (.modPExhaust fs) = ⟨[], [gOld, gParity]⟩ := by
      dsimp only [AC0ModPFregeStep.sequent, gOld, gParity, r0, r1]
      rfl
    let d_out0 : AC0ModPFregeDerivation 2 hp2 []
        (AC0ModPFregeStep.sequent hp2 (.modPStepTrueOut r0 fN fs)).depth ⟨[fN, gCons], [gParity]⟩ :=
      substDerivSeq hseq_out (AC0ModPFregeDerivation.ofStep hp2 [] (.modPStepTrueOut r0 fN fs) hval_out)
    let d_uniq0 : AC0ModPFregeDerivation 2 hp2 []
        (AC0ModPFregeStep.sequent hp2 (.modPUnique r0 r1 fs)).depth ⟨[gOld, gParity], []⟩ :=
      substDerivSeq hseq_uniq (AC0ModPFregeDerivation.ofStep hp2 [] (.modPUnique r0 r1 fs) hval_uniq)
    let d_in0 : AC0ModPFregeDerivation 2 hp2 []
        (AC0ModPFregeStep.sequent hp2 (.modPStepTrueIn r0 fN fs)).depth ⟨[fN, gParity], [gCons]⟩ :=
      substDerivSeq hseq_in (AC0ModPFregeDerivation.ofStep hp2 [] (.modPStepTrueIn r0 fN fs) hval_in)
    let d_exh0 : AC0ModPFregeDerivation 2 hp2 []
        (AC0ModPFregeStep.sequent hp2 (.modPExhaust fs)).depth ⟨[], [gOld, gParity]⟩ :=
      substDerivSeq hseq_exh (AC0ModPFregeDerivation.ofStep hp2 [] (.modPExhaust fs) hval_exh)
    have hdo_d : (AC0ModPFregeStep.sequent hp2 (.modPStepTrueOut r0 fN fs)).depth ≤ d := by
      rw [hseq_out]; exact seq_depth_le_of_mem
        (m2SeqConsD hfN_d (m2SeqConsD hgCons_d m2SeqNilD)) (m2SeqConsD hgPar_d m2SeqNilD)
    have hdu_d : (AC0ModPFregeStep.sequent hp2 (.modPUnique r0 r1 fs)).depth ≤ d := by
      rw [hseq_uniq]; exact seq_depth_le_of_mem
        (m2SeqConsD hgOld_d (m2SeqConsD hgPar_d m2SeqNilD)) m2SeqNilD
    have hdi_d : (AC0ModPFregeStep.sequent hp2 (.modPStepTrueIn r0 fN fs)).depth ≤ d := by
      rw [hseq_in]; exact seq_depth_le_of_mem
        (m2SeqConsD hfN_d (m2SeqConsD hgPar_d m2SeqNilD)) (m2SeqConsD hgCons_d m2SeqNilD)
    have hde_d : (AC0ModPFregeStep.sequent hp2 (.modPExhaust fs)).depth ≤ d := by
      rw [hseq_exh]; exact seq_depth_le_of_mem
        m2SeqNilD (m2SeqConsD hgOld_d (m2SeqConsD hgPar_d m2SeqNilD))
    let d_out := d_out0.weakenDepth hdo_d
    let d_uniq := d_uniq0.weakenDepth hdu_d
    let d_in := d_in0.weakenDepth hdi_d
    let d_exh := d_exh0.weakenDepth hde_d
    let d_negL := (negLDeriv (AC0ModPFregeDerivation.axDeriv hp2 [] gOld)).weakenDepth
      (Nat.max_le.mpr ⟨hgOld_d, seq_depth_le_of_mem
        (m2SeqConsD hnegOld_d (m2SeqConsD hgOld_d m2SeqNilD)) m2SeqNilD⟩)
    have hd_out_S : d_out.symbolSize ≤ 4 * S := by
      dsimp only [d_out, d_out0]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
        AC0ModPFregeDerivation.ofStep_symbolSize hp2 [] (.modPStepTrueOut r0 fN fs) hval_out, hseq_out]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
    have hd_uniq_S : d_uniq.symbolSize ≤ 4 * S := by
      dsimp only [d_uniq, d_uniq0]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
        AC0ModPFregeDerivation.ofStep_symbolSize hp2 [] (.modPUnique r0 r1 fs) hval_uniq, hseq_uniq]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
    have hd_in_S : d_in.symbolSize ≤ 4 * S := by
      dsimp only [d_in, d_in0]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
        AC0ModPFregeDerivation.ofStep_symbolSize hp2 [] (.modPStepTrueIn r0 fN fs) hval_in, hseq_in]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
    have hd_exh_S : d_exh.symbolSize ≤ 4 * S := by
      dsimp only [d_exh, d_exh0]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
        AC0ModPFregeDerivation.ofStep_symbolSize hp2 [] (.modPExhaust fs) hval_exh, hseq_exh]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
    have hd_negL_S : d_negL.symbolSize ≤ 6 * S := by
      dsimp only [d_negL]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, negLDeriv_symbolSize,
        AC0ModPFregeDerivation.axDeriv_symbolSize]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega
    -- Direction 1: `[gNew, fN] ⊢ [negOld]`
    let dp1_w := pwStructWrap hp2 dp1 (S₂ := AC0ModPSequent.mk [gOld, gNew, fN] [gCons, gParity])
      (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_of_mem _ (List.mem_cons_self))
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self) (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgOld_d (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD)))
        (m2SeqConsD hgCons_d (m2SeqConsD hgPar_d m2SeqNilD))⟩)
    let dout_w := pwStructWrap hp2 d_out (S₂ := AC0ModPSequent.mk [gCons, gOld, gNew, fN] [gParity])
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | h1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_self)
      (fun _ hy => hy) (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgCons_d (m2SeqConsD hgOld_d (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD))))
        (m2SeqConsD hgPar_d m2SeqNilD)⟩)
    let c1_1 := pwCutWrap hp2 dp1_w.1 dout_w.1 (seq_depth_le_of_mem
      (m2SeqConsD hgOld_d (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD))) (m2SeqConsD hgPar_d m2SeqNilD))
    let duniq_w := pwStructWrap hp2 d_uniq (S₂ := AC0ModPSequent.mk [gParity, gOld, gNew, fN] [])
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | h1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_self)
      (fun _ hy => by cases hy) (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgPar_d (m2SeqConsD hgOld_d (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD)))) m2SeqNilD⟩)
    let c1_2 := pwCutWrap hp2 c1_1.1 duniq_w.1 (seq_depth_le_of_mem
      (m2SeqConsD hgOld_d (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD))) m2SeqNilD)
    let dir1 := (negRDeriv c1_2.1).weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
      (m2SeqConsD hgNew_d (m2SeqConsD hfN_d m2SeqNilD)) (m2SeqConsD hnegOld_d m2SeqNilD)⟩)
    have hdir1_S : dir1.symbolSize ≤ 900 * S ^ 4 + 130 * S := by
      have hn : dir1.symbolSize = c1_2.1.symbolSize + (AC0ModPSequent.mk [gNew, fN] [negOld]).size := by
        dsimp only [dir1]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, negRDeriv_symbolSize]
      have hs1 := hseq_bd [gOld, gNew, fN] [gCons, gParity] (by simp) (by simp) (by simp) (by simp)
      have hs2 := hseq_bd [gCons, gOld, gNew, fN] [gParity] (by simp) (by simp) (by simp) (by simp)
      have hs3 := hseq_bd [gOld, gNew, fN] [gParity] (by simp) (by simp) (by simp) (by simp)
      have hs4 := hseq_bd [gParity, gOld, gNew, fN] [] (by simp) (by simp) (by simp) (by simp)
      have hs5 := hseq_bd [gOld, gNew, fN] [] (by simp) (by simp) (by simp) (by simp)
      have hs6 := hseq_bd [gNew, fN] [negOld] (by simp) (by simp) (by simp) (by simp)
      have hdp := dp1_w.2; have hdo := dout_w.2; have hc1 := c1_1.2
      have hdu := duniq_w.2; have hc2 := c1_2.2
      omega
    -- Direction 2: `[negOld, fN] ⊢ [gNew]`
    let din_w := pwStructWrap hp2 d_in (S₂ := AC0ModPSequent.mk [fN, gParity] [gCons, gNew])
      (fun _ hx => hx) (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self)
      (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hfN_d (m2SeqConsD hgPar_d m2SeqNilD))
        (m2SeqConsD hgCons_d (m2SeqConsD hgNew_d m2SeqNilD))⟩)
    let dp2_w := pwStructWrap hp2 dp2 (S₂ := AC0ModPSequent.mk [gCons, fN, gParity] [gNew])
      (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self) (fun _ hy => hy)
      (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgCons_d (m2SeqConsD hfN_d (m2SeqConsD hgPar_d m2SeqNilD)))
        (m2SeqConsD hgNew_d m2SeqNilD)⟩)
    let c_in2 := pwCutWrap hp2 din_w.1 dp2_w.1 (seq_depth_le_of_mem
      (m2SeqConsD hfN_d (m2SeqConsD hgPar_d m2SeqNilD)) (m2SeqConsD hgNew_d m2SeqNilD))
    let c_in2_w := pwStructWrap hp2 c_in2.1 (S₂ := AC0ModPSequent.mk [gParity, negOld, fN] [gNew])
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | h1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_self)
      (fun _ hy => hy) (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgPar_d (m2SeqConsD hnegOld_d (m2SeqConsD hfN_d m2SeqNilD)))
        (m2SeqConsD hgNew_d m2SeqNilD)⟩)
    let dexh_w := pwStructWrap hp2 d_exh (S₂ := AC0ModPSequent.mk [negOld, fN] [gOld, gParity, gNew])
      (fun _ hx => by cases hx)
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | h1
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hnegOld_d (m2SeqConsD hfN_d m2SeqNilD))
        (m2SeqConsD hgOld_d (m2SeqConsD hgPar_d (m2SeqConsD hgNew_d m2SeqNilD)))⟩)
    let dneg_w := pwStructWrap hp2 d_negL (S₂ := AC0ModPSequent.mk [gOld, negOld, fN] [gParity, gNew])
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | h1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_self)
      (fun _ hy => by cases hy) (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
        (m2SeqConsD hgOld_d (m2SeqConsD hnegOld_d (m2SeqConsD hfN_d m2SeqNilD)))
        (m2SeqConsD hgPar_d (m2SeqConsD hgNew_d m2SeqNilD))⟩)
    let c2_1 := pwCutWrap hp2 dexh_w.1 dneg_w.1 (seq_depth_le_of_mem
      (m2SeqConsD hnegOld_d (m2SeqConsD hfN_d m2SeqNilD)) (m2SeqConsD hgPar_d (m2SeqConsD hgNew_d m2SeqNilD)))
    let dir2 := pwCutWrap hp2 c2_1.1 c_in2_w.1 (seq_depth_le_of_mem
      (m2SeqConsD hnegOld_d (m2SeqConsD hfN_d m2SeqNilD)) (m2SeqConsD hgNew_d m2SeqNilD))
    have hdir2_S : dir2.1.symbolSize ≤ 900 * S ^ 4 + 150 * S := by
      have hs1 := hseq_bd [fN, gParity] [gCons, gNew] (by simp) (by simp) (by simp) (by simp)
      have hs2 := hseq_bd [gCons, fN, gParity] [gNew] (by simp) (by simp) (by simp) (by simp)
      have hs3 := hseq_bd [fN, gParity] [gNew] (by simp) (by simp) (by simp) (by simp)
      have hs4 := hseq_bd [gParity, negOld, fN] [gNew] (by simp) (by simp) (by simp) (by simp)
      have hs5 := hseq_bd [negOld, fN] [gOld, gParity, gNew] (by simp) (by simp) (by simp) (by simp)
      have hs6 := hseq_bd [gOld, negOld, fN] [gParity, gNew] (by simp) (by simp) (by simp) (by simp)
      have hs7 := hseq_bd [negOld, fN] [gParity, gNew] (by simp) (by simp) (by simp) (by simp)
      have hs8 := hseq_bd [negOld, fN] [gNew] (by simp) (by simp) (by simp) (by simp)
      have hdi := din_w.2; have hdp := dp2_w.2; have hci := c_in2.2; have hciw := c_in2_w.2
      have hde := dexh_w.2; have hdn := dneg_w.2; have hc1 := c2_1.2; have hc2 := dir2.2
      omega
    let D_fin := iffIntroDeriv hp2 [] d gNew negOld [fN] [] dir1 dir2.1
    have h_iff_d : (gNew.iff negOld).depth ≤ d := Nat.le_trans
      (iff_depth_add2_le gNew negOld (modPGate_depth_le_of_mem _ _ _ hf_all)
        (by change gOld.depth ≤ 1 + φ.qdepth; exact modPGate_depth_le_of_mem _ _ _ hfs_d)) (by dsimp only [d]; omega)
    have hD_fin_d : max d (AC0ModPSequent.mk [fN] [gNew.iff negOld]).depth ≤ d :=
      Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (m2SeqConsD hfN_d m2SeqNilD) (m2SeqConsD h_iff_d m2SeqNilD)⟩
    have heq_target : AC0ModPSequent.mk [fN] [gNew.iff negOld] =
        pwModPSequent hp2 n ρ [φ.substNum x t]
          [(SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff (.neg (.modP_zero x t φ))] := by
      dsimp only [pwModPSequent]
      simp only [List.map_cons, List.map_nil]
      have hfN_eq : fN = pwTranslateModP hp2 n ρ (φ.substNum x t) :=
        (pwTranslateModP_substNum hp2 n x t φ ρ).symm
      have hold_eq : gOld = pwTranslateModP hp2 n ρ (.modP_zero x t φ) := by rw [pwTranslateModP.eq_11]
      have hnew_eq : gNew = pwTranslateModP hp2 n ρ (.modP_zero x (.add t .one) φ) := by
        rw [pwTranslateModP.eq_11]
        have hadd : NumTerm.evalLen ρ (singleLen n) (.add t .one) = N + 1 := rfl
        rw [hadd, List.range_succ, List.map_append, List.map_singleton]
      have hiff_eq : gNew.iff negOld = pwTranslateModP hp2 n ρ
          ((SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff (.neg (.modP_zero x t φ))) := by
        simp only [SigmaB0ModPForm.iff, SigmaB0ModPForm.imp, AC0ModPFormula.iff, AC0ModPFormula.imp,
          negOld, pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_6, ← hnew_eq, ← hold_eq]
      rw [hfN_eq, hiff_eq]
    let Dout := substDerivSeq heq_target (D_fin.1.weakenDepth hD_fin_d)
    refine ⟨Dout, ?_⟩
    have hout_sz : Dout.symbolSize = D_fin.1.symbolSize := by
      dsimp only [Dout]; rw [substDerivSeq_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
    have hfin_seq : (AC0ModPSequent.mk [fN] [gNew.iff negOld]).size ≤ 7 * S + 6 := by
      dsimp only [AC0ModPSequent.size, AC0ModPFormula.iff, AC0ModPFormula.imp,
        AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      omega
    have hS_pow4 : S ≤ S ^ 4 := (pow_le_pow4_pw hS1).1
    have hpow4_pos : 1 ≤ S ^ 4 := Nat.pow_pos hS1
    have htot : Dout.symbolSize ≤ 2665 * S ^ 4 := by
      have hDfin := D_fin.2
      omega
    have hfin := const_mul_pow_self_le hK3 hE (by decide : 2665 ≤ 3 ^ 18) (m := 4) (base := eS)
    rw [Nat.mul_one]
    exact Nat.le_trans htot hfin

private def m2CmpAlphaEquiv {φ ψ : M2Form} (hα : modPAlphaEquiv [] φ ψ = true) :
    V0Mod2Cmp [] [φ.iff ψ] where
  d := φ.qdepth + 2
  M := 1
  e := seqSizeBound [] [φ.iff ψ] + 8
  hM := Nat.le_refl 1
  compile {n B E_env} hB hE ρ hρ := by
    let K := 2 + B
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    let f : AC0ModPFormula 2 n := pwTranslateModP hp2 n ρ φ
    have hfg : f = pwTranslateModP hp2 n ρ ψ :=
      pwTranslateModP_alphaEquiv n φ ψ [] ρ ρ (fun _ _ h => of_decide_eq_true h ▸ rfl) hα
    let d := φ.qdepth + 2
    have hfd : f.depth ≤ φ.qdepth := pwTranslateModP_depth_le hp2 n φ ρ
    let D1 := (AC0ModPFregeDerivation.axDeriv hp2 ([] : CNF n) f).weakenDepth
      (by dsimp only [d]; omega : f.depth ≤ d)
    let D_iff := iffIntroDeriv hp2 [] d f f [] [] D1 D1
    have hiff_d : (f.iff f).depth ≤ d := Nat.le_trans (iff_depth_add2_le f f hfd hfd) (by dsimp only [d]; omega)
    have hD_d : max d (AC0ModPSequent.mk [] [f.iff f]).depth ≤ d :=
      Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem m2SeqNilD (m2SeqConsD hiff_d m2SeqNilD)⟩
    have heq : AC0ModPSequent.mk [] [f.iff f] = pwModPSequent hp2 n ρ [] [φ.iff ψ] := by
      dsimp only [pwModPSequent, List.map_nil, List.map_singleton]
      simp only [SigmaB0ModPForm.iff, SigmaB0ModPForm.imp, AC0ModPFormula.iff, AC0ModPFormula.imp,
        pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_6, ← hfg]
      rfl
    refine ⟨castDeriv heq (D_iff.1.weakenDepth hD_d), ?_⟩
    rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, Nat.mul_one]
    have hD1_sz : D1.symbolSize = 2 * f.size + 2 := by
      dsimp only [D1]
      rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, AC0ModPFregeDerivation.axDeriv_symbolSize]
    have hseq_sz : (AC0ModPSequent.mk [] [f.iff f]).size = 4 * f.size + 6 := by
      dsimp only [AC0ModPSequent.size, AC0ModPFormula.iff, AC0ModPFormula.imp,
        AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega
    have hsz_le : D_iff.1.symbolSize ≤ 110 * (pwModPSequent hp2 n ρ [] [φ.iff ψ]).size := by
      have hD2 := D_iff.2
      rw [← heq]
      omega
    exact Nat.le_trans hsz_le (const_mul_pow_le hK3 hE (by decide : 110 ≤ 3 ^ 8)
      (pwModPSequent_size_le_pow hp2 hB hE ρ hρ [] [φ.iff ψ]))

private def compileV0Mod2Cmp : {Γ Δ : List M2Form} → V0Mod2Proof Γ Δ → V0Mod2Cmp Γ Δ
  | _, _, .ofV0ModP π₀ => m2CmpOfV0ModP π₀
  | _, _, .weakL _ d => m2CmpStruct (compileV0Mod2Cmp d) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
  | _, _, .weakR _ d => m2CmpStruct (compileV0Mod2Cmp d) (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
  | _, _, .contrL _ d => m2CmpStruct (compileV0Mod2Cmp d) (fun _ => m2MemContr) (fun _ h => h)
  | _, _, .contrR _ d => m2CmpStruct (compileV0Mod2Cmp d) (fun _ h => h) (fun _ => m2MemContr)
  | _, _, .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ d =>
      m2CmpStruct (compileV0Mod2Cmp d) (fun _ => m2MemExch Γ₁ Γ₂ ψ φ) (fun _ h => h)
  | _, _, .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) φ ψ d =>
      m2CmpStruct (compileV0Mod2Cmp d) (fun _ h => h) (fun _ => m2MemExch Δ₁ Δ₂ ψ φ)
  | _, _, .cut φ d₁ d₂ => m2CmpCut φ (compileV0Mod2Cmp d₁) (compileV0Mod2Cmp d₂)
  | _, _, .negL φ d => m2CmpNeg true φ (compileV0Mod2Cmp d)
  | _, _, .negR φ d => m2CmpNeg false φ (compileV0Mod2Cmp d)
  | _, _, .andL₁ φ ψ d => m2CmpProj true false φ ψ (compileV0Mod2Cmp d)
  | _, _, .andL₂ φ ψ d => m2CmpProj true true φ ψ (compileV0Mod2Cmp d)
  | _, _, .andR φ ψ d₁ d₂ => m2CmpPair true φ ψ (compileV0Mod2Cmp d₁) (compileV0Mod2Cmp d₂)
  | _, _, .orL φ ψ d₁ d₂ => m2CmpPair false φ ψ (compileV0Mod2Cmp d₁) (compileV0Mod2Cmp d₂)
  | _, _, .orR₁ φ ψ d => m2CmpProj false false φ ψ (compileV0Mod2Cmp d)
  | _, _, .orR₂ φ ψ d => m2CmpProj false true φ ψ (compileV0Mod2Cmp d)
  | _, _, .bAllL x b s φ d => m2CmpBQuantInst true x b s φ (compileV0Mod2Cmp d)
  | _, _, .bAllR x b φ hfresh d => m2CmpBQuant true x b φ _ _ hfresh (compileV0Mod2Cmp d)
  | _, _, .bExL x b φ hfresh d => m2CmpBQuant false x b φ _ _ hfresh (compileV0Mod2Cmp d)
  | _, _, .bExR x b s φ d => m2CmpBQuantInst false x b s φ (compileV0Mod2Cmp d)
  | _, _, .ind x t φ hfresh d₀ ds => m2CmpInd x t φ hfresh (compileV0Mod2Cmp d₀) (compileV0Mod2Cmp ds)
  | _, _, .mod2StepTrue x t φ => m2CmpMod2StepTrue x t φ
  | _, _, .mod2AlphaEquiv hα => m2CmpAlphaEquiv hα

/-- Uniform `AC⁰[2]`-Frege derivation depth bound extracted from a `V0Mod2Proof` proof tree. -/
def v0Mod2DepthBound {Γ Δ : List M2Form} (π : V0Mod2Proof Γ Δ) : Nat :=
  (compileV0Mod2Cmp π).d

/-- Uniform `AC⁰[2]`-Frege derivation environment multiplier extracted from a `V0Mod2Proof`. -/
def v0Mod2EnvMult {Γ Δ : List M2Form} (π : V0Mod2Proof Γ Δ) : Nat :=
  (compileV0Mod2Cmp π).M

/-- Uniform `AC⁰[2]`-Frege derivation size exponent extracted from a `V0Mod2Proof` proof tree. -/
def v0Mod2SizeExp {Γ Δ : List M2Form} (π : V0Mod2Proof Γ Δ) : Nat :=
  (compileV0Mod2Cmp π).e

/-- **General `V⁰(2) → AC⁰[2]`-Frege Compiler (`compileV0Mod2Proof`):**
compiles any `V0Mod2Proof Γ Δ` proof tree under any bounded environment `ρ` into a uniform
constant-depth (`≤ v0Mod2DepthBound π`) `AC⁰[2]`-Frege derivation of `pwModPSequent hp n ρ Γ Δ`
with symbol size `≤ (2 + B) ^ (E_env * v0Mod2EnvMult π * v0Mod2SizeExp π)`. -/
def compileV0Mod2Proof (hp : 0 < 2) {n B : Nat} (hB : n + 2 ≤ B)
    {Γ Δ : List M2Form} (π : V0Mod2Proof Γ Δ)
    {E_env : Nat} (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env) :
    { D : AC0ModPFregeDerivation 2 hp ([] : CNF n) (v0Mod2DepthBound π)
        (pwModPSequent hp n ρ Γ Δ) //
      D.symbolSize ≤ (2 + B) ^ (E_env * v0Mod2EnvMult π * v0Mod2SizeExp π) } :=
  (compileV0Mod2Cmp π).compile hB hE ρ hρ

/-- **Uniform Paris–Wilkie Translation for `V⁰(2)` (`v0Mod2_translates_to_ac0Mod2Frege`):**
every closed `V0Mod2Proof [] [φ]` translates into bounded-depth, polynomial-size
`AC⁰[2]`-Frege derivations of `pwTranslateModP hp n (fun _ => 0) φ` for every input length `n`. -/
def v0Mod2_translates_to_ac0Mod2Frege (hp : 0 < 2) {φ : M2Form} (π : V0Mod2Proof [] [φ]) :
    ∀ n : Nat,
      { D : AC0ModPFregeDerivation 2 hp ([] : CNF n) (v0Mod2DepthBound π)
          { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] } //
        D.symbolSize ≤ (2 + n + 2) ^ (v0Mod2EnvMult π * v0Mod2SizeExp π) } := fun n => by
  have hres := compileV0Mod2Proof hp (n := n) (B := n + 2) (Nat.le_refl _) π (E_env := 1)
    (Nat.le_refl 1) (fun _ => 0) (fun _ => Nat.zero_le _)
  refine ⟨castDeriv (by dsimp only [pwModPSequent]; simp) hres.1, ?_⟩
  rw [castDeriv_symbolSize]
  exact Nat.le_trans hres.2 (le_of_eq (by rw [← Nat.add_assoc 2 n 2, Nat.one_mul]))

/-- **Theorem 6.1 for `DJCT_set` (`ac0Mod2Frege_proves_djctSet`):**
there are fixed depth `d = v0Mod2DepthBound v0Mod2_proves_djctSet` and polynomial exponent
`k = v0Mod2EnvMult v0Mod2_proves_djctSet * v0Mod2SizeExp v0Mod2_proves_djctSet`, independent of `n`,
such that `AC⁰[2]`-Frege proves the propositional translation `⟦DJCT_set⟧_n` at depth `d` and
symbol size `≤ (n + 4) ^ k` for every input word length `n`. -/
def ac0Mod2Frege_proves_djctSet (hp : 0 < 2) (n : Nat) :
    { D : AC0ModPFregeDerivation 2 hp ([] : CNF n) (v0Mod2DepthBound v0Mod2_proves_djctSet)
        { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)] } //
      D.symbolSize ≤ (n + 4) ^ (v0Mod2EnvMult v0Mod2_proves_djctSet * v0Mod2SizeExp v0Mod2_proves_djctSet) } := by
  have hD := v0Mod2_translates_to_ac0Mod2Frege hp v0Mod2_proves_djctSet n
  refine ⟨hD.1, Nat.le_trans hD.2 (le_of_eq ?_)⟩
  rw [Nat.add_comm 2 n, Nat.add_assoc n 2 2]

/-- **Existential Form of Theorem 6.1 for `DJCT_set` (`ac0Mod2Frege_djctSet_theorem`):**
proves the uniform constant-depth polynomial-size `AC⁰[2]`-Frege upper bound for `DJCT_set`. -/
theorem ac0Mod2Frege_djctSet_theorem (hp : 0 < 2) :
    ∃ d k : Nat, ∀ n : Nat,
      ∃ D : AC0ModPFregeDerivation 2 hp ([] : CNF n) d
          { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)] },
        D.symbolSize ≤ (n + 4) ^ k :=
  ⟨_, _, fun n => let hD := ac0Mod2Frege_proves_djctSet hp n; ⟨hD.1, hD.2⟩⟩

/-- **Soundness Corollary for Translated `DJCT_set` (`ac0Mod2Frege_djctSet_sound`):**
for every word length `n` and every boolean assignment `a : Fin n → Bool`, the propositional
translation `⟦DJCT_set⟧_n` derived in `ac0Mod2Frege_proves_djctSet` evaluates to `true`. -/
theorem ac0Mod2Frege_djctSet_sound (hp : 0 < 2) (n : Nat) (a : Fin n → Bool) :
    (pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)).eval a = true := by
  have hs := ac0ModPFrege_sound (ac0Mod2Frege_proves_djctSet hp n).1 a (by simp [CNF.eval])
  dsimp only [AC0ModPSequent.eval] at hs
  simpa using hs

end SectionD

/-! ## Section E: `BMPolyTimeFn` Finite-Grid Builders and `NC10` Part I Atlas Capstones -/

section SectionE

open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.AC0FregeTseitinSeparations
open PNP.OntoAndBijectivePHPCore
open PNP.NC10EdgeAlternationAndV0SeqCore

/-- Canonical empty `GridEdgeSet` on `[0..n]²` with all blue and red edge predicates `false`. -/
def emptyGridEdgeSet (n : Nat) : GridEdgeSet where
  n := n
  hasBHoriz _ _ := false
  hasBVert _ _ := false
  hasRHoriz _ _ := false
  hasRVert _ _ := false

/-- Exact `toWord` formula for `emptyGridEdgeSet n`: `List.replicate (edgeSetLen n) false`. -/
theorem emptyGridEdgeSet_toWord (n : Nat) :
    (emptyGridEdgeSet n).toWord = List.replicate (edgeSetLen n) false := by
  apply List.ext_getElem (by simp [GridEdgeSet.toWord, emptyGridEdgeSet])
  intro i _ _
  simp only [GridEdgeSet.toWord, emptyGridEdgeSet, List.getElem_map, List.getElem_replicate,
    Bool.and_false, ite_self]

/-- Canonical empty `GridSeq` on `[0..n]²` with empty blue and red vertex sequences. -/
def emptyGridSeq (n : Nat) : GridSeq where
  n := n
  bPts := []
  rPts := []

/-- Exact `toWord` formula for `emptyGridSeq n`: `List.replicate (seqSetLen n) false`. -/
theorem emptyGridSeq_toWord (n : Nat) :
    (emptyGridSeq n).toWord = List.replicate (seqSetLen n) false := by
  apply List.ext_getElem (by simp [GridSeq.toWord, emptyGridSeq])
  intro i _ _
  simp only [GridSeq.toWord, emptyGridSeq, List.getElem_map, List.getElem_replicate,
    List.getElem?_nil, reduceCtorEq, false_and, decide_false, ite_self]

private theorem core_replicateFalse_of {g : List Bool → List Bool} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => List.replicate (g x).length false) := by
  let step : Bool → List Bool → List Bool → List Bool := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : List Bool => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc (core_pair (core_tailW_of (core_fst_of hacc))
      (core_consBit_of (core_snd_of hacc) false))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  rcases hg with ⟨wg⟩
  have hloop := core_loopBits_bounded ⟨wg⟩ (core_pair ⟨wg⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (g u).length)
    (3 * wg.coeff + 2) wg.deg (fun u => ⟨g u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; have hgl := wg.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wg.deg := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons _ rs => exact ⟨rs, false :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hrep : ∀ k : Nat, List.replicate (k + 1) false = List.replicate k false ++ [false] := fun k => by
    induction k with
    | zero => rfl
    | succ m ihm =>
        calc List.replicate (m + 1 + 1) false
            = false :: List.replicate (m + 1) false := List.replicate_succ
          _ = false :: (List.replicate m false ++ [false]) := congrArg (false :: ·) ihm
          _ = (false :: List.replicate m false) ++ [false] := (List.cons_append ..).symm
          _ = List.replicate (m + 1) false ++ [false] :=
              congrArg (· ++ [false]) List.replicate_succ.symm
  have hfold : ∀ (xs rem out u : List Bool), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with
        | nil => rfl | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih => intro rem out u h; cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (false :: out) u (Nat.succ.inj h), List.length_cons, hrep, List.append_assoc,
              List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold (g x) (g x) [] x rfl)

/-- Physical `BinaryMachine` polynomial-time word builder producing `(emptyGridEdgeSet x.length).toWord`. -/
theorem bmPolyTimeFn_emptyGridEdgeSetWord :
    BMPolyTimeFn (fun x : List Bool => (emptyGridEdgeSet x.length).toWord) := by
  have hc := core_replicateFalse_of (core_polyBudget 4 2)
  have hbm : CorePolyTimeFn (fun x : List Bool => (emptyGridEdgeSet x.length).toWord) :=
    hc.of_eq fun x => by
      rw [emptyGridEdgeSet_toWord, List.length_replicate]
      have hlen : 4 * (x.length + 1) ^ 2 = edgeSetLen x.length := by
        dsimp only [edgeSetLen, gridStride]; ring
      rw [hlen]
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp hbm

/-- Physical `BinaryMachine` polynomial-time word builder producing `(emptyGridSeq x.length).toWord`. -/
theorem bmPolyTimeFn_emptyGridSeqWord :
    BMPolyTimeFn (fun x : List Bool => (emptyGridSeq x.length).toWord) := by
  have hc := core_replicateFalse_of (core_polyBudget 2 4)
  have hbm : CorePolyTimeFn (fun x : List Bool => (emptyGridSeq x.length).toWord) :=
    hc.of_eq fun x => by
      rw [emptyGridSeq_toWord, List.length_replicate]
      have hlen : 2 * (x.length + 1) ^ 4 = seqSetLen x.length := by
        dsimp only [seqSetLen, gridStride]; ring
      rw [hlen]
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp hbm

/-- Physical `BinaryMachine` polynomial-time builder pairing `emptyGridEdgeSet` and `emptyGridSeq`. -/
theorem bmPolyTimeFn_emptyGridPairWord :
    BMPolyTimeFn (fun x : List Bool =>
      pairWord (emptyGridEdgeSet x.length).toWord (emptyGridSeq x.length).toWord) :=
  bmPolyTimeFn_pair bmPolyTimeFn_emptyGridEdgeSetWord bmPolyTimeFn_emptyGridSeqWord

/-- Physical `BinaryMachine` polynomial-time builder for the `[NC10-E1]` Lemma 3.4(b) witness word. -/
theorem bmPolyTimeFn_nc10E1Word :
    BMPolyTimeFn (fun _ : List Bool => nc10E1Witness.toWord) :=
  bmPolyTimeFn_const nc10E1Witness.toWord

/-- Physical `BinaryMachine` polynomial-time builder for the `[NC10-E2]` `pinchedCurve8` sequence word. -/
theorem bmPolyTimeFn_pinchedSeq8Word :
    BMPolyTimeFn (fun _ : List Bool =>
      ({ n := 8, bPts := pinchedCurve8, rPts := [] } : GridSeq).toWord) :=
  bmPolyTimeFn_const _

/-- Physical `BinaryMachine` polynomial-time builder for the `3×`-refined `pinchedCurve8` sequence word. -/
theorem bmPolyTimeFn_pinchedRefinedSeqWord :
    BMPolyTimeFn (fun _ : List Bool =>
      ({ n := 24, bPts := refineCurve3 pinchedCurve8, rPts := [] } : GridSeq).toWord) :=
  bmPolyTimeFn_const _

/-- **Unconditional `NC10` Part I Hierarchy Bridge (`nc10_part1_unconditional_hierarchy_bridge`):**
unites all `0`-Peano `NC10` Part I theorems (`Theorem 3.3` `V⁰(2) ⊢ DJCT_set`, `Theorem 6.1`
uniform `AC⁰[2]`-Frege derivation and soundness for `⟦DJCT_set⟧_n`, `[NC10-E1]`–`[NC10-E4]` witnesses
and errata theorems, finite-grid `BMPolyTimeFn` builders) with the unconditional bounded-arithmetic,
constant-depth Frege, Rossman, BIKPPW, Cook–Nguyen, and `InPPoly` circuit lower-bound hierarchies,
without any Peano consistency hypothesis. -/
theorem nc10_part1_unconditional_hierarchy_bridge :
    -- (1) Theorem 3.3 (`V⁰(2) ⊢ DJCT_set`) & semantic soundness:
    (Nonempty (V0Mod2Proof [] [toModP 2 djctSetForm]) ∧
      (∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
        satV0ModPSequent ρ σ [] [toModP 2 djctSetForm])) ∧
    -- (2) Theorem 6.1 (`AC⁰[2]`-Frege uniform proof of `⟦DJCT_set⟧_n`) & soundness:
    (∀ hp : 0 < 2,
      (∃ d k : Nat, ∀ n : Nat,
        ∃ D : PNP.ModularFregeCore.AC0ModPFregeDerivation 2 hp ([] : PNP.PigeonholeTreeResolution.CNF n) d
            { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)] },
          D.symbolSize ≤ (n + 4) ^ k) ∧
      (∀ n (a : Fin n → Bool),
        (pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)).eval a = true)) ∧
    -- (3) `[NC10-E1]`–`[NC10-E4]` verified witnesses & `BMPolyTimeFn` finite-grid builders:
    ((nc10E1Witness.isCurveB = true ∧ nc10E1Witness.connectsR 3 2 3 4 = true ∧
        nc10E1Witness.intersectsBR = false ∧ nc10E1Witness.sweepYParity 2 2 = false ∧
        nc10E1Witness.sweepYParity 2 3 = true) ∧
      (isSimpleClosedBorderlessCurve 8 pinchedCurve8 = true ∧
        isSimpleClosedBorderlessCurve 24 (refineCurve3 pinchedCurve8) = true ∧
        isOffCurvePath 24 (refineCurve3 pinchedCurve8) pinchedRefinedCorridorWalk (6, 6) (18, 6) = true) ∧
      ((PNP.NC10STConnAndAC0Mod2FregeTheorem.fig14ExtGrid 0).intersectsBR = true ∧
        ∀ n : Nat, 1 ≤ n → ∀ x y,
          ¬(1 ≤ (PNP.NC10STConnAndAC0Mod2FregeTheorem.fig14ExtGrid n).degB x y ∧
            1 ≤ (PNP.NC10STConnAndAC0Mod2FregeTheorem.fig14ExtGrid n).degR x y)) ∧
      ((∀ {n ℓ : Nat}, 1 ≤ ℓ → ℓ < n →
          PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10OutwardPaddedLen n ℓ = 16 * n * n) ∧
        (∀ {n ℓ : Nat}, 1 ≤ n → n ≤ ℓ →
          PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10OutwardPaddedLen n ℓ ≠ 16 * n * n)) ∧
      (BMPolyTimeFn (fun x : List Bool => (emptyGridEdgeSet x.length).toWord) ∧
        BMPolyTimeFn (fun x : List Bool => (emptyGridSeq x.length).toWord) ∧
        BMPolyTimeFn (fun _ : List Bool => nc10E1Witness.toWord))) ∧
    -- (4) Unconditional `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` and `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege, PK-Frege`:
    ((IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        IsEmpty (V0ModPSigmaB1Proof 2 [] [] [.bExStr 1 numOnesLenTerm (toModP 2 isNumOnesTableForm)]) ∧
        Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
      ((∀ d : Nat, 1 ≤ d → StrictPSimulates
          (PNP.ModularFregeCore.ac0ModPFregeSystem 2 d Nat.zero_lt_two)
          (PNP.AC02FregeWRPBarrier.ac0FregeSystem d)) ∧
        (∀ d : Nat, 6 ≤ d → StrictPSimulates
          (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)
          PNP.BoundedDepthFregeAndInterpolation.dagResSystem) ∧
        (∀ d : Nat, StrictPSimulates PNP.BussFregePHP.pkFregeSystem
          (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)))) ∧
    -- (5) Rossman, BIKPPW, Cook–Nguyen 7-tier complexity tower, and choice-free Shannon LB:
    (PNP.RossmanDistConnFormulaLowerBound.RossmanBoundedDepthDistConnLB ∧
      (∀ d n m : Nat, 4 ≤ m → m ^ (5 ^ (d + 2)) ≤ n →
        ∀ π : AC0FregeRefutation (bijectivePHPCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
      ((∀ L, PNP.SecondOrderBoundedArith.InUniformAC0 L → PNP.SecondOrderBoundedArith.InUniformTC0 L) ∧
        (∀ L, PNP.SecondOrderBoundedArith.InUniformTC0 L → PNP.SecondOrderBoundedArith.InUniformNC1 L) ∧
        (∀ L, PNP.SecondOrderBoundedArith.InUniformNC1 L → PNP.VLVNLSecondOrder.InL L) ∧
        (∀ L, PNP.VLVNLSecondOrder.InL L → PNP.VLVNLSecondOrder.InNL L) ∧
        (∀ L, PNP.VLVNLSecondOrder.InNL L ↔ PNP.VLVNLSecondOrder.InNL (fun x => !L x)) ∧
        (∀ L, PNP.VLVNLSecondOrder.InNL L → PNP.VLVNLSecondOrder.InNC2 L) ∧
        (∀ L, PNP.VLVNLSecondOrder.InNC2 L → PNP.SecondOrderBoundedArith.InBM_P L)) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have he1 := nc10_lemma3_4_erratum_refuted_by_e1
  have he2 := nc10_e2_pinchedCurve8_refined_witness
  have he3a := PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10_e3_fig14_n0_collision
  have hv := v0_strictly_below_v0_mod2_strictly_below_vtc0
  have hmf := PNP.ModularFregeHierarchy.master_constant_depth_propositional_hierarchy
  have hbk := PNP.BIKPPWBijectivePHPAC0FregeLB.bikppw_bijective_php_ac0_frege_lb_synthesis
  have hcn := PNP.VLVNLSecondOrder.cook_nguyen_seven_tier_lattice_atlas.2.2.2.1
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨⟨v0Mod2_proves_djctSet⟩, v0Mod2_sound v0Mod2_proves_djctSet⟩,
    fun hp => ⟨ac0Mod2Frege_djctSet_theorem hp, ac0Mod2Frege_djctSet_sound hp⟩,
    ⟨⟨he1.1, he1.2.1, he1.2.2.1, he1.2.2.2.1, he1.2.2.2.2.1⟩,
     ⟨he2.1, he2.2.2.2.2.1, he2.2.2.2.2.2.2.1⟩,
     ⟨he3a.2.2.2.1, fun n hn x y => (PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10_fig14_disjoint_of_ge_one hn).2.2 x y⟩,
     ⟨fun h1 h2 => (PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10_e4_padding_identity h1 h2).2.2,
      fun hn hle => (PNP.NC10STConnAndAC0Mod2FregeTheorem.nc10_e4_padding_fails_ge_n hn hle).2.2⟩,
     ⟨bmPolyTimeFn_emptyGridEdgeSetWord, bmPolyTimeFn_emptyGridSeqWord, bmPolyTimeFn_nc10E1Word⟩⟩,
    ⟨⟨hv.2.1.1, hv.2.2.2.1, hv.2.2.2.2.1⟩,
     ⟨hmf.2.2.1, hmf.1, hmf.2.2.2.2.2.1⟩⟩,
    ⟨PNP.BoundedDepthDistConnFormulaLB.rossman_bounded_depth_distConn_lb,
     hbk.1,
     ⟨hcn.1, hcn.2.2.1, hcn.2.2.2.1, hcn.2.2.2.2.1, hcn.2.2.2.2.2.1, hcn.2.2.2.2.2.2.1, hcn.2.2.2.2.2.2.2.2⟩,
     hcf.2.1⟩⟩

/-- **Final `NC10` Part I Four-Barrier Capstone (`nc10_part1_four_barrier_capstone`):**
unites `nc10_part1_unconditional_hierarchy_bridge` with the Peano/Heyting $\Pi_2^0$ conservativity
and all four complexity-theoretic barriers synthesized in
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect diagonalization
quartic tableau / $c^* < 2$ ceiling, and Williams / meta-complexity frontier), isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely on this final capstone. -/
theorem nc10_part1_four_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (Nonempty (V0Mod2Proof [] [toModP 2 djctSetForm]) ∧
      (∀ hp : 0 < 2,
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D : PNP.ModularFregeCore.AC0ModPFregeDerivation 2 hp ([] : PNP.PigeonholeTreeResolution.CNF n) d
              { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) (toModP 2 djctSetForm)] },
            D.symbolSize ≤ (n + 4) ^ k)) ∧
    (∀ d : Nat, 1 ≤ d → StrictPSimulates
      (PNP.ModularFregeCore.ac0ModPFregeSystem 2 d Nat.zero_lt_two)
      (PNP.AC02FregeWRPBarrier.ac0FregeSystem d)) ∧
    -- Barrier 1: Relativization vs. non-extensionality:
    ((¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool),
          w.length = m → PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- Barrier 2: Razborov–Rudich natural proofs vs. `firstHardTable` anti-largeness:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- Barrier 3: Indirect-diagonalization quartic tableau & `c^* < 2` ceiling:
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    -- Barrier 4: Williams circuit-SAT frontier, meta-complexity `NP`/`coNP`, & Friedman `Π₂⁰` conservativity:
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ (R : FFL.FirstOrder.ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((FFL.FirstOrder.Arithmetic.Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢ ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R))))) := by
  have hub := nc10_part1_unconditional_hierarchy_bridge
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hub.1.1, fun hp => (hub.2.1 hp).1⟩,
    hub.2.2.2.1.2.1,
    ⟨⟨hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1, hfb.1.1.2.2.2.2.2.2⟩,
     hfb.1.2⟩,
    hfb.2.1.1,
    hfb.2.2.1.2.1,
    ⟨hfb.2.2.2.1, hpan.2.2.1.1⟩⟩

end SectionE

end PNP.NC10DiscreteJordanCurveAtlas
