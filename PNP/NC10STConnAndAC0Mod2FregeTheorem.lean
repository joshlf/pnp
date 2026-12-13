/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NC10EdgeAlternationAndV0SeqCore
import PNP.ModularFregeSeparations
import PNP.AC0FregeTseitinCore

/-!
# Sequence Path Infrastructure (`PathSpec`, Discrete IVT) and `STCONN`/`STSEQ` Specifications

Part I (`Section 4C-2`–`4C-3` and `Section 5` definitions + errata witnesses) toward Sections 4–6
of Nguyen & Cook, *The Complexity of Proving the Discrete Jordan Curve Theorem*
(`arXiv:1002.2954v1`, LICS '07 DOI `10.1109/LICS.2007.48`, ACM TOCL '12 DOI
`10.1145/2071368.2071377`):

1. **Sequence `SeqSpec` Instantiations (`Section 4C-2`):**
   - Instantiates `SeqSpec` for `isSeqCurveBForm` (`seqSpecOfIsSeqCurveB`, `seqCurveBWrapEdge`) and
     `connectsRSeqForm` (`seqSpecOfConnectsR`, `seqRedEndpoints`).

2. **Abstract `PathSpec`, Symmetries, and Discrete IVT (`Section 4C-3`):**
   - Defines `PathSpec` and `ClosedPathSpec`, path reversal (`PathSpec.rev`, `ClosedPathSpec.rev`),
     vertical reflection (`PathSpec.flipY`, `ClosedPathSpec.flipY`), cyclic rotation
     (`ClosedPathSpec.rot`), and the `V⁰_α` discrete coordinate Intermediate Value Theorem
     (`seq_coord_ivt`).

3. **`STCONN`/`STSEQ` Formulations and `[NC10-E3]`/`[NC10-E4]` Errata Witnesses (`Section 5`):**
   - Defines `stconnSetForm` (`STCONN`) and `stseqForm` (`STSEQ`) (excluding `Hex → STCONN`,
     *Buss 2006*).
   - Exhibits the exact `n = 0` Figure-14 edge/corner collision witness (`[NC10-E3]`,
     `nc10_e3_fig14_n0_collision`) contrasting with `n ≥ 1` shifted-grid disjointness
     (`nc10_fig14_disjoint_of_ge_one`).
   - Proves the `16n²` path-padding identity under `1 ≤ ℓ < n` (`[NC10-E4]`,
     `nc10_e4_padding_identity` and `v0_nc10_e4_padding_identity`) and refutes `ℓ ≥ n`
     (`nc10_e4_padding_fails_ge_n`).

**Scope boundary (Part I vs. deferred Part II):** `V⁰(2) ⊢ DJCT_set` (`Thm 3.3`) and its
`AC⁰[2]`-Frege compilation (`Thm 6.1` for `DJCT_set`) are proved in
`PNP.NC10DiscreteJordanCurveAtlas`. Full `V⁰ ⊢ DJCT_seq` (`Thm 4.1`), `3×` refinement corridors
(`Thm 4.9`), the `V⁰` equivalences `DJCT_set ↔ STCONN` (`Thm 5.1`) and `DJCT_seq ↔ STSEQ`
(`Thm 5.2`), `AC⁰`-Frege compilation (`Thm 6.2`), and `V⁰ ⊬ DJCT_set` via `fOntoPhp` (`Thm 6.3`)
are deferred to follow-up work and are not claimed here.
-/

set_option autoImplicit false

namespace PNP.NC10STConnAndAC0Mod2FregeTheorem

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeSeparations
open PNP.AC0FregeTseitinCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.NC10DiscreteGridAndParityV02Core
open PNP.NC10EdgeAlternationAndV0SeqCore

/-! ## Section 4C-2: `SeqSpec` Instantiations for `isSeqCurveBForm` and `connectsRSeqForm` -/

private theorem listMaxVar_cons (φ : SigmaB0Form) (Γ : List SigmaB0Form) :
    listMaxVar (φ :: Γ) = max φ.maxVar (listMaxVar Γ) := rfl

private theorem listMaxVar_append : ∀ Γ₁ Γ₂ : List SigmaB0Form,
    listMaxVar (Γ₁ ++ Γ₂) = max (listMaxVar Γ₁) (listMaxVar Γ₂)
  | [], _ => (Nat.zero_max _).symm
  | φ :: Γ₁, Γ₂ => by simp only [List.cons_append, listMaxVar_cons, listMaxVar_append, Nat.max_assoc]

private theorem listMaxVar_lt_of_all {M : Nat} (hM : 0 < M) :
    ∀ {Γ : List SigmaB0Form}, (∀ γ ∈ Γ, γ.maxVar < M) → listMaxVar Γ < M
  | [], _ => hM
  | φ :: _tl, h => Nat.max_lt.mpr ⟨h φ List.mem_cons_self, listMaxVar_lt_of_all hM fun γ hγ => h γ (.tail _ hγ)⟩

private theorem eqDefs_listMaxVar_lt {base M : Nat} {ts : List NumTerm}
    (hts : ∀ t ∈ ts, t.maxVar < M) (hlen : base + ts.length ≤ M) (hM : 0 < M) :
    listMaxVar (eqDefs base ts) < M :=
  listMaxVar_lt_of_all hM (eqDefs_maxVar_lt base M ts hts hlen)

private def v0AlphaEqRefl {Γ : List SigmaB0Form} (t : NumTerm) : V0AlphaProof Γ [.eq t t] :=
  gSubsetSeq (fun _ h => by cases h) (fun _ h => h) (.ofV0 (.basicEqRefl t))

private theorem listMaxVar_nil : listMaxVar [] = 0 := rfl

private theorem substNum_var_ne {x y : Nat} {s : NumTerm} (h : x ≠ y) :
    (NumTerm.var x).substNum y s = .var x := by
  simp [NumTerm.substNum, h]

private theorem substNum_var_same {x : Nat} {s : NumTerm} :
    (NumTerm.var x).substNum x s = s := by
  simp [NumTerm.substNum]

private theorem add_substNum (a b : NumTerm) (v : Nat) (s : NumTerm) :
    (NumTerm.add a b).substNum v s = .add (a.substNum v s) (b.substNum v s) := rfl

private theorem one_substNum (v : Nat) (s : NumTerm) :
    NumTerm.one.substNum v s = .one := rfl

private theorem zero_substNum (v : Nat) (s : NumTerm) :
    NumTerm.zero.substNum v s = .zero := rfl

private theorem bEx_substNumRaw_ne {x v : Nat} (h : x ≠ v) (b : NumTerm) (φ : SigmaB0Form) (s : NumTerm) :
    (SigmaB0Form.bEx x b φ).substNumRaw v s =
      .bEx x (b.substNum v s) (φ.substNumRaw v s) := by
  simp [SigmaB0Form.substNumRaw, h]

private theorem bAll_substNumRaw_ne {x v : Nat} (h : x ≠ v) (b : NumTerm) (φ : SigmaB0Form) (s : NumTerm) :
    (SigmaB0Form.bAll x b φ).substNumRaw v s =
      .bAll x (b.substNum v s) (φ.substNumRaw v s) := by
  simp [SigmaB0Form.substNumRaw, h]

private theorem imp_substNumRaw (φ ψ : SigmaB0Form) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.imp φ ψ).substNumRaw v s =
      .imp (φ.substNumRaw v s) (ψ.substNumRaw v s) := rfl

private theorem and_substNumRaw (φ ψ : SigmaB0Form) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.and φ ψ).substNumRaw v s =
      .and (φ.substNumRaw v s) (ψ.substNumRaw v s) := rfl

private theorem or_substNumRaw (φ ψ : SigmaB0Form) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.or φ ψ).substNumRaw v s =
      .or (φ.substNumRaw v s) (ψ.substNumRaw v s) := rfl

private theorem neg_substNumRaw (φ : SigmaB0Form) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.neg φ).substNumRaw v s = .neg (φ.substNumRaw v s) := rfl

private theorem eq_substNumRaw (a b : NumTerm) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.eq a b).substNumRaw v s = .eq (a.substNum v s) (b.substNum v s) := rfl

private theorem lt_substNumRaw (a b : NumTerm) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.lt a b).substNumRaw v s = .lt (a.substNum v s) (b.substNum v s) := rfl

private theorem le_substNumRaw (a b : NumTerm) (v : Nat) (s : NumTerm) :
    (SigmaB0Form.le a b).substNumRaw v s = .le (a.substNum v s) (b.substNum v s) := rfl

private theorem and_maxVar_le {φ ψ : SigmaB0Form} {N : Nat}
    (h1 : φ.maxVar ≤ N) (h2 : ψ.maxVar ≤ N) : (φ.and ψ).maxVar ≤ N :=
  Nat.max_le.mpr ⟨h1, h2⟩

private theorem or_maxVar_le {φ ψ : SigmaB0Form} {N : Nat}
    (h1 : φ.maxVar ≤ N) (h2 : ψ.maxVar ≤ N) : (φ.or ψ).maxVar ≤ N :=
  Nat.max_le.mpr ⟨h1, h2⟩

private theorem neg_maxVar_le {φ : SigmaB0Form} {N : Nat} (h : φ.maxVar ≤ N) :
    (SigmaB0Form.neg φ).maxVar ≤ N := h

private theorem imp_maxVar_le {φ ψ : SigmaB0Form} {N : Nat}
    (h1 : φ.maxVar ≤ N) (h2 : ψ.maxVar ≤ N) : (φ.imp ψ).maxVar ≤ N :=
  and_maxVar_le h1 h2

private theorem bAll_maxVar_le {x : Nat} {b : NumTerm} {φ : SigmaB0Form} {N : Nat}
    (hx : x ≤ N) (hb : b.maxVar ≤ N) (hφ : φ.maxVar ≤ N) : (SigmaB0Form.bAll x b φ).maxVar ≤ N :=
  Nat.max_le.mpr ⟨hx, Nat.max_le.mpr ⟨hb, hφ⟩⟩

private theorem bEx_maxVar_le {x : Nat} {b : NumTerm} {φ : SigmaB0Form} {N : Nat}
    (hx : x ≤ N) (hb : b.maxVar ≤ N) (hφ : φ.maxVar ≤ N) : (SigmaB0Form.bEx x b φ).maxVar ≤ N :=
  bAll_maxVar_le hx hb hφ

private theorem add_one_maxVar_le {n : NumTerm} {N : Nat} (hn : n.maxVar ≤ N) :
    (NumTerm.add n .one).maxVar ≤ N :=
  Nat.max_le.mpr ⟨hn, Nat.zero_le N⟩

private theorem eq_maxVar_le {a b : NumTerm} {N : Nat} (ha : a.maxVar ≤ N) (hb : b.maxVar ≤ N) :
    (SigmaB0Form.eq a b).maxVar ≤ N :=
  Nat.max_le.mpr ⟨ha, hb⟩

private theorem lt_maxVar_le {a b : NumTerm} {N : Nat} (ha : a.maxVar ≤ N) (hb : b.maxVar ≤ N) :
    (SigmaB0Form.lt a b).maxVar ≤ N :=
  Nat.max_le.mpr ⟨ha, hb⟩

private theorem var_maxVar_le {x N : Nat} (hx : x ≤ N) : (NumTerm.var x).maxVar ≤ N := hx

private theorem seqHasPtWith_maxVar_le (vx vy c : Nat) (n i : NumTerm) :
    (seqHasPtWith vx vy c n i).maxVar ≤ max (max n.maxVar i.maxVar) (max vx vy) := by
  let N := max (max n.maxVar i.maxVar) (max vx vy)
  have h1 : (seqPtAt c n i (.var vx) (.var vy)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n i (.var vx) (.var vy))
      (Nat.max_le.mpr ⟨by dsimp [N]; omega, Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega,
        by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  exact bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega))
    (bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) h1)

private theorem seqUniqueAtWith_maxVar_le (vx vy vx' vy' c : Nat) (n i : NumTerm) :
    (seqUniqueAtWith vx vy vx' vy' c n i).maxVar ≤
      max (max n.maxVar i.maxVar) (max (max vx vy) (max vx' vy')) := by
  let N := max (max n.maxVar i.maxVar) (max (max vx vy) (max vx' vy'))
  have h1 : (seqPtAt c n i (.var vx) (.var vy)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n i (.var vx) (.var vy))
      (Nat.max_le.mpr ⟨by dsimp [N]; omega, Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega,
        by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  have h2 : (seqPtAt c n i (.var vx') (.var vy')).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n i (.var vx') (.var vy'))
      (Nat.max_le.mpr ⟨by dsimp [N]; omega, Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega,
        by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  exact bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    imp_maxVar_le (N := N) (and_maxVar_le h1 h2)
      (and_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar, N]; omega) (by dsimp [NumTerm.maxVar, N]; omega))
        (eq_maxVar_le (by dsimp [NumTerm.maxVar, N]; omega) (by dsimp [NumTerm.maxVar, N]; omega)))

private theorem seqDistinctInner_maxVar_le (vi vj vx vy c : Nat) (n t : NumTerm) :
    (SigmaB0Form.bAll vj t (.bAll vx (.add n .one) (.bAll vy (.add n .one)
      (.imp (.and (.neg (.eq (.var vi) (.var vj))) (seqPtAt c n (.var vi) (.var vx) (.var vy)))
        (.neg (seqPtAt c n (.var vj) (.var vx) (.var vy))))))).maxVar ≤
      max (max n.maxVar t.maxVar) (max (max vi vj) (max vx vy)) := by
  let N := max (max n.maxVar t.maxVar) (max (max vi vj) (max vx vy))
  have h1 : (seqPtAt c n (.var vi) (.var vx) (.var vy)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n (.var vi) (.var vx) (.var vy))
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by dsimp [N]; omega, by dsimp [NumTerm.maxVar, N]; omega⟩,
        Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega, by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  have h2 : (seqPtAt c n (.var vj) (.var vx) (.var vy)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n (.var vj) (.var vx) (.var vy))
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by dsimp [N]; omega, by dsimp [NumTerm.maxVar, N]; omega⟩,
        Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega, by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  exact bAll_maxVar_le (N := N) (by dsimp [N]; omega) (by dsimp [N]; omega) <|
    bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bAll_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    imp_maxVar_le (N := N) (and_maxVar_le (neg_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar, N]; omega)
      (by dsimp [NumTerm.maxVar, N]; omega))) h1) (neg_maxVar_le h2)

private theorem seqStepEdgeWith_maxVar_le (vx1 vy1 vx2 vy2 c : Nat) (n i j : NumTerm) :
    (seqStepEdgeWith vx1 vy1 vx2 vy2 c n i j).maxVar ≤
      max (max n.maxVar (max i.maxVar j.maxVar)) (max (max vx1 vy1) (max vx2 vy2)) := by
  let N := max (max n.maxVar (max i.maxVar j.maxVar)) (max (max vx1 vy1) (max vx2 vy2))
  have h1 : (seqPtAt c n i (.var vx1) (.var vy1)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n i (.var vx1) (.var vy1))
      (Nat.max_le.mpr ⟨by dsimp [N]; omega, Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega,
        by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  have h2 : (seqPtAt c n j (.var vx2) (.var vy2)).maxVar ≤ N :=
    Nat.le_trans (seqPtAt_maxVar_le c n j (.var vx2) (.var vy2))
      (Nat.max_le.mpr ⟨by dsimp [N]; omega, Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar, N]; omega,
        by dsimp [NumTerm.maxVar, N]; omega⟩⟩)
  have ha : (seqAdjTerms (.var vx1) (.var vy1) (.var vx2) (.var vy2)).maxVar ≤ N :=
    Nat.le_trans (seqAdjTerms_maxVar_le (.var vx1) (.var vy1) (.var vx2) (.var vy2))
      (by dsimp [NumTerm.maxVar, N]; omega)
  exact bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    bEx_maxVar_le (N := N) (by dsimp [N]; omega) (add_one_maxVar_le (N := N) (by dsimp [N]; omega)) <|
    and_maxVar_le h1 (and_maxVar_le h2 ha)

private def bAllL' {Γ : List SigmaB0Form} {x : Nat} {b : NumTerm} {φ : SigmaB0Form} (fv : Nat)
    (hlt : V0AlphaProof Γ [.lt (.var fv) b]) (hAll : V0AlphaProof Γ [.bAll x b φ])
    (hnb : notBoundModP x (toModP 2 φ) = true) (hm : φ.maxVar < fv) :
    V0AlphaProof Γ [φ.substNumRaw x (.var fv)] :=
  bAllLVar x fv b φ hnb hm hlt hAll

private def bExL' {Γ Δ : List SigmaB0Form} {x : Nat} {b : NumTerm} {φ : SigmaB0Form} (fv : Nat)
    (hfv : max (max (SigmaB0Form.bEx x b φ).maxVar (listMaxVar Γ)) (listMaxVar Δ) < fv)
    (hbody : V0AlphaProof (.lt (.var fv) b :: φ.substNumRaw x (.var fv) :: Γ) Δ) :
    V0AlphaProof (.bEx x b φ :: Γ) Δ :=
  v0AlphaBExLFreshList x fv b φ hfv hbody

private def gSwap01 {a b : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0AlphaProof (b :: a :: Γ) Δ) : V0AlphaProof (a :: b :: Γ) Δ :=
  gSubsetSeq (fun _ hmem => by
    rcases List.mem_cons.mp hmem with rfl | h1
    · exact .tail _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ h2)) (fun _ hm => hm) h

private def withSecondAnd3 {a b c x : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (k : V0AlphaProof (x :: (a.and (b.and c)) :: Γ) [a] →
      V0AlphaProof (x :: (a.and (b.and c)) :: Γ) [b] →
      V0AlphaProof (x :: (a.and (b.and c)) :: Γ) [c] →
      V0AlphaProof (x :: (a.and (b.and c)) :: Γ) Δ) :
    V0AlphaProof (x :: (a.and (b.and c)) :: Γ) Δ :=
  let hBody : V0AlphaProof (x :: (a.and (b.and c)) :: Γ) [a.and (b.and c)] :=
    gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self
  k (v0AlphaAndE₁ hBody) (v0AlphaAndE₁ (v0AlphaAndE₂ hBody)) (v0AlphaAndE₂ (v0AlphaAndE₂ hBody))

private theorem liftTail5 {a b c d e : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: Γ :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

private def seqLtEq {Γ : List SigmaB0Form} (a b c' : NumTerm)
    (hab : V0AlphaProof Γ [.eq a b]) (hbc : V0AlphaProof Γ [.lt b c']) :
    V0AlphaProof Γ [.lt a c'] :=
  v0AlphaCut2 hab hbc (v0AlphaArith2 (.eq a b) (.lt b c') (.lt a c') rfl rfl rfl
    List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L h1 h2 => decide_eq_true (by
      have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2; omega))

private def seqEqSym {Γ : List SigmaB0Form} (a b : NumTerm)
    (hab : V0AlphaProof Γ [.eq a b]) : V0AlphaProof Γ [.eq b a] :=
  v0AlphaCut1 hab (.ofV0 (.basicEqSymm a b))

private def seqEqTrans {Γ : List SigmaB0Form} (a b c' : NumTerm)
    (hab : V0AlphaProof Γ [.eq a b]) (hbc : V0AlphaProof Γ [.eq b c']) :
    V0AlphaProof Γ [.eq a c'] :=
  v0AlphaCut2 hab hbc (v0AlphaArith2 (.eq a b) (.eq b c') (.eq a c') rfl rfl rfl
    List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L h1 h2 => decide_eq_true (by
      have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2; omega))

private def seqSpecElimPt {Γ Γ' Δ : List SigmaB0Form} (c : Nat) (n tSeq : NumTerm) (hn : n.maxVar < 8)
    (hHas : V0AlphaProof Γ [.bAll 8 tSeq (seqHasPtWith 9 10 c n (.var 8))])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (k : NumTerm) (hk : V0AlphaProof Γ' [.lt k tSeq])
    (hGoal : ∀ (vx vy : Nat),
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max n.maxVar k.maxVar) < vx → vx < vy →
      V0AlphaProof (seqPtAt c n k (.var vx) (.var vy) :: Γ') Δ) :
    V0AlphaProof Γ' Δ := by
  let M0 := max (max (listMaxVar Γ') (listMaxVar Δ)) (max (max n.maxVar tSeq.maxVar) (max k.maxVar 12)) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ' < M := by rw [hMeq]; dsimp [M0]; omega
  have hMΔ : listMaxVar Δ < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tSeq.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk : k.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  refine withEqList M [k] (fun t ht => by simp at ht; subst ht; exact hMk)
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) hMΔ) ?_
  let Γw := eqDefs M [k] ++ Γ'
  have hΓw : listMaxVar Γw < M + 1 := by
    dsimp only [Γw]; rw [listMaxVar_append]
    exact Nat.max_lt.mpr ⟨eqDefs_listMaxVar_lt (fun t ht => by simp at ht; subst ht; omega)
      (by simp) (by omega), by omega⟩
  have hΓw' : listMaxVar (eqDefs M [k] ++ Γ') < M + 1 := hΓw
  have hEqMk : V0AlphaProof Γw [.eq (.var M) k] := gAxIn (.eq (.var M) k) List.mem_cons_self List.mem_cons_self
  have hkM := seqLtEq (.var M) k tSeq hEqMk (gSubsetSeq (fun _ h => List.mem_append_right _ h) (fun _ h => h) hk)
  have hB8 := bAllL' M hkM (gSubsetSeq (fun _ h => List.mem_append_right _ (sub _ h)) (fun _ h => h) hHas) rfl
    (Nat.lt_of_le_of_lt (seqHasPtWith_maxVar_le 9 10 c n (.var 8)) (by dsimp [NumTerm.maxVar]; omega))
  simp only [seqHasPtWith, bEx_substNumRaw_ne (by omega : (9 : Nat) ≠ 8),
    bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 8), add_substNum, one_substNum,
    seqPtAt_substNumRaw, substNum_var_same, substNum_var_ne (by omega : (9 : Nat) ≠ 8),
    substNum_var_ne (by omega : (10 : Nat) ≠ 8), subst_var_lt hn] at hB8
  refine gCutSelf (seqHasPtWith 9 10 c n (.var M)) hB8 ?_
  refine bExL' (M + 1) (by
    have h1 : (seqPtAt c n (.var M) (.var 9) (.var 10)).maxVar ≤ M :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 9) (.var 10))
        (by dsimp [NumTerm.maxVar]; omega)
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le (bEx_maxVar_le (N := M) (by omega)
      (add_one_maxVar_le (by omega)) (bEx_maxVar_le (N := M) (by omega)
        (add_one_maxVar_le (by omega)) h1)), hΓw'⟩, Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 9), add_substNum, one_substNum,
    seqPtAt_substNumRaw, substNum_var_same, substNum_var_ne (by omega : M ≠ 9),
    substNum_var_ne (by omega : (10 : Nat) ≠ 9), subst_var_lt (by omega : n.maxVar < 9)]
  refine gSwap01 ?_
  refine bExL' (M + 2) (by
    have h1 : (seqPtAt c n (.var M) (.var (M + 1)) (.var 10)).maxVar ≤ M + 1 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 1)) (.var 10))
        (by dsimp [NumTerm.maxVar]; omega)
    rw [listMaxVar_cons]
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le (bEx_maxVar_le (N := M + 1) (by omega)
      (add_one_maxVar_le (by omega)) h1),
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (lt_maxVar_le (N := M + 1) (var_maxVar_le (by omega))
        (add_one_maxVar_le (by omega))) (by omega),
        Nat.lt_trans hΓw' (by omega)⟩⟩, Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [seqPtAt_substNumRaw, substNum_var_same, substNum_var_ne (by omega : M ≠ 10),
    substNum_var_ne (by omega : M + 1 ≠ 10), subst_var_lt (by omega : n.maxVar < 10)]
  refine gCutSelf (seqPtAt c n k (.var (M + 1)) (.var (M + 2))) ?_ ?_
  · exact seqPtAtCong c n (.var M) (.var (M + 1)) (.var (M + 2)) k (.var (M + 1)) (.var (M + 2))
      (gSubsetSeq (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h) hEqMk)
      (v0AlphaEqRefl _) (v0AlphaEqRefl _)
      (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
  · exact gSubsetSeq (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h1)))))
      (fun _ h => h) (hGoal (M + 1) (M + 2) (by omega) (by omega))

private def seqSpecUniqSide {Γ Γ' : List SigmaB0Form} (c : Nat) (n tSeq : NumTerm) (hn : n.maxVar < 8)
    (hUnq : V0AlphaProof Γ [.bAll 8 tSeq (seqUniqueAtWith 9 10 11 12 c n (.var 8))])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (isY : Bool) (k x₁ y₁ x₂ y₂ : NumTerm)
    (hk : V0AlphaProof Γ' [.lt k tSeq])
    (hP1 : V0AlphaProof Γ' [seqPtAt c n k x₁ y₁])
    (hP2 : V0AlphaProof Γ' [seqPtAt c n k x₂ y₂]) :
    V0AlphaProof Γ' [.eq (if isY then y₁ else x₁) (if isY then y₂ else x₂)] := by
  let ts := [k, x₁, y₁, x₂, y₂]
  let M0 := max (max (listMaxVar Γ') (max n.maxVar tSeq.maxVar))
    (max (max k.maxVar x₁.maxVar) (max y₁.maxVar (max x₂.maxVar (max y₂.maxVar 12)))) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ' < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tSeq.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk : k.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx1 : x₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy1 : y₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx2 : x₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy2 : y₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  have hts : ∀ t ∈ ts, t.maxVar < M := fun t ht => by
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
  refine withEqList M ts hts
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      cases isY <;> dsimp [SigmaB0Form.maxVar] <;> omega) ?_
  let Γw := eqDefs M ts ++ Γ'
  let subW : ∀ {γ}, γ ∈ Γ' → γ ∈ Γw := fun hγ => List.mem_append_right (eqDefs M ts) hγ
  have eK : V0AlphaProof Γw [.eq (.var M) k] := gAxIn (.eq (.var M) k) List.mem_cons_self List.mem_cons_self
  have eX1 : V0AlphaProof Γw [.eq (.var (M + 1)) x₁] :=
    gAxIn (.eq (.var (M + 1)) x₁) (.tail _ List.mem_cons_self) List.mem_cons_self
  have eY1 : V0AlphaProof Γw [.eq (.var (M + 2)) y₁] :=
    gAxIn (.eq (.var (M + 2)) y₁) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self
  have eX2 : V0AlphaProof Γw [.eq (.var (M + 3)) x₂] :=
    gAxIn (.eq (.var (M + 3)) x₂) (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self
  have eY2 : V0AlphaProof Γw [.eq (.var (M + 4)) y₂] :=
    gAxIn (.eq (.var (M + 4)) y₂) (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self
  have q1 := seqPtAtCong c n k x₁ y₁ (.var M) (.var (M + 1)) (.var (M + 2))
    (seqEqSym _ _ eK) (seqEqSym _ _ eX1) (seqEqSym _ _ eY1) (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hP1)
  have q2 := seqPtAtCong c n k x₂ y₂ (.var M) (.var (M + 3)) (.var (M + 4))
    (seqEqSym _ _ eK) (seqEqSym _ _ eX2) (seqEqSym _ _ eY2) (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hP2)
  have hkM := seqLtEq (.var M) k tSeq eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hk)
  have u8 := bAllLVar 8 M tSeq (seqUniqueAtWith 9 10 11 12 c n (.var 8)) rfl
    (Nat.lt_of_le_of_lt (seqUniqueAtWith_maxVar_le 9 10 11 12 c n (.var 8)) (by dsimp [NumTerm.maxVar]; omega))
    hkM (gSubsetSeq (fun γ h => subW (sub γ h)) (fun _ h => h) hUnq)
  simp only [seqUniqueAtWith, bAll_substNumRaw_ne (by omega : (9 : Nat) ≠ 8),
    bAll_substNumRaw_ne (by omega : (10 : Nat) ≠ 8), bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 8),
    bAll_substNumRaw_ne (by omega : (12 : Nat) ≠ 8), add_substNum, one_substNum,
    imp_substNumRaw, and_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : (9 : Nat) ≠ 8),
    substNum_var_ne (by omega : (10 : Nat) ≠ 8), substNum_var_ne (by omega : (11 : Nat) ≠ 8),
    substNum_var_ne (by omega : (12 : Nat) ≠ 8), subst_var_lt hn] at u8
  have u9 := bAllLVar 9 (M + 1) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var 9) (.var 10)).maxVar ≤ M :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 9) (.var 10)) (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var M) (.var 11) (.var 12)).maxVar ≤ M :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 11) (.var 12)) (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      imp_maxVar_le (and_maxVar_le h1 h2)
        (and_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
          (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))) (seqPtBounds q1).1 u8
  simp only [bAll_substNumRaw_ne (by omega : (10 : Nat) ≠ 9),
    bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 9), bAll_substNumRaw_ne (by omega : (12 : Nat) ≠ 9),
    add_substNum, one_substNum, imp_substNumRaw, and_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 9),
    substNum_var_ne (by omega : (10 : Nat) ≠ 9), substNum_var_ne (by omega : (11 : Nat) ≠ 9),
    substNum_var_ne (by omega : (12 : Nat) ≠ 9), subst_var_lt (by omega : n.maxVar < 9)] at u9
  have u10 := bAllLVar 10 (M + 2) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var (M + 1)) (.var 10)).maxVar ≤ M + 1 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 1)) (.var 10)) (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var M) (.var 11) (.var 12)).maxVar ≤ M + 1 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 11) (.var 12)) (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      imp_maxVar_le (and_maxVar_le h1 h2)
        (and_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
          (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))) (seqPtBounds q1).2 u9
  simp only [bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 10),
    bAll_substNumRaw_ne (by omega : (12 : Nat) ≠ 10), add_substNum, one_substNum,
    imp_substNumRaw, and_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 10),
    substNum_var_ne (by omega : M + 1 ≠ 10), substNum_var_ne (by omega : (11 : Nat) ≠ 10),
    substNum_var_ne (by omega : (12 : Nat) ≠ 10), subst_var_lt (by omega : n.maxVar < 10)] at u10
  have u11 := bAllLVar 11 (M + 3) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var (M + 1)) (.var (M + 2))).maxVar ≤ M + 2 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 1)) (.var (M + 2)))
        (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var M) (.var 11) (.var 12)).maxVar ≤ M + 2 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 11) (.var 12)) (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <|
      bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      imp_maxVar_le (and_maxVar_le h1 h2)
        (and_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
          (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))) (seqPtBounds q2).1 u10
  simp only [bAll_substNumRaw_ne (by omega : (12 : Nat) ≠ 11), add_substNum, one_substNum,
    imp_substNumRaw, and_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 11),
    substNum_var_ne (by omega : M + 1 ≠ 11), substNum_var_ne (by omega : M + 2 ≠ 11),
    substNum_var_ne (by omega : (12 : Nat) ≠ 11), subst_var_lt (by omega : n.maxVar < 11)] at u11
  have u12 := bAllLVar 12 (M + 4) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var (M + 1)) (.var (M + 2))).maxVar ≤ M + 3 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 1)) (.var (M + 2)))
        (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var M) (.var (M + 3)) (.var 12)).maxVar ≤ M + 3 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 3)) (.var 12))
        (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <| imp_maxVar_le (and_maxVar_le h1 h2)
      (and_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
        (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))) (seqPtBounds q2).2 u11
  simp only [imp_substNumRaw, and_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 12),
    substNum_var_ne (by omega : M + 1 ≠ 12), substNum_var_ne (by omega : M + 2 ≠ 12),
    substNum_var_ne (by omega : M + 3 ≠ 12), subst_var_lt (by omega : n.maxVar < 12)] at u12
  have hAnd := v0AlphaMp u12 (V0AlphaProof.andR _ _ q1 q2)
  cases isY
  · exact seqEqTrans x₁ (.var (M + 3)) x₂
      (seqEqTrans x₁ (.var (M + 1)) (.var (M + 3)) (seqEqSym _ _ eX1) (v0AlphaAndE₁ hAnd)) eX2
  · exact seqEqTrans y₁ (.var (M + 4)) y₂
      (seqEqTrans y₁ (.var (M + 2)) (.var (M + 4)) (seqEqSym _ _ eY1) (v0AlphaAndE₂ hAnd)) eY2

private def seqSpecDistinctPt {Γ Γ' : List SigmaB0Form} (c : Nat) (n tSeq : NumTerm)
    (hn : n.maxVar < 8) (ht : tSeq.maxVar < 8)
    (hDst : V0AlphaProof Γ [seqDistinctWith 8 9 10 11 c n tSeq])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (i j x y : NumTerm)
    (hi : V0AlphaProof Γ' [.lt i tSeq]) (hj : V0AlphaProof Γ' [.lt j tSeq])
    (hNe : V0AlphaProof Γ' [.neg (.eq i j)]) (hP : V0AlphaProof Γ' [seqPtAt c n i x y]) :
    V0AlphaProof Γ' [.neg (seqPtAt c n j x y)] := by
  let ts := [i, j, x, y]
  let M0 := max (max (listMaxVar Γ') (max n.maxVar tSeq.maxVar))
    (max (max i.maxVar j.maxVar) (max x.maxVar (max y.maxVar 12))) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ' < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tSeq.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMi : i.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMj : j.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx : x.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy : y.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  have hts : ∀ t ∈ ts, t.maxVar < M := fun t ht => by
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  refine withEqList M ts hts (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      have h := seqPtAt_maxVar_le c n j x y
      dsimp [SigmaB0Form.maxVar] at h ⊢; omega) ?_
  let Γw := eqDefs M ts ++ Γ'
  let subW : ∀ {γ}, γ ∈ Γ' → γ ∈ Γw := fun hγ => List.mem_append_right (eqDefs M ts) hγ
  have eI : V0AlphaProof Γw [.eq (.var M) i] := gAxIn (.eq (.var M) i) List.mem_cons_self List.mem_cons_self
  have eJ : V0AlphaProof Γw [.eq (.var (M + 1)) j] :=
    gAxIn (.eq (.var (M + 1)) j) (.tail _ List.mem_cons_self) List.mem_cons_self
  have eX : V0AlphaProof Γw [.eq (.var (M + 2)) x] :=
    gAxIn (.eq (.var (M + 2)) x) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self
  have eY : V0AlphaProof Γw [.eq (.var (M + 3)) y] :=
    gAxIn (.eq (.var (M + 3)) y) (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self
  have hiM := seqLtEq (.var M) i tSeq eI (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hi)
  have hjM := seqLtEq (.var (M + 1)) j tSeq eJ (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hj)
  have qI := seqPtAtCong c n i x y (.var M) (.var (M + 2)) (.var (M + 3))
    (seqEqSym _ _ eI) (seqEqSym _ _ eX) (seqEqSym _ _ eY)
    (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hP)
  have d8 := bAllL' M hiM (gSubsetSeq (fun γ h => subW (sub γ h)) (fun _ h => h) hDst) rfl
    (Nat.lt_of_le_of_lt (seqDistinctInner_maxVar_le 8 9 10 11 c n tSeq) (by omega))
  simp only [bAll_substNumRaw_ne (by omega : (9 : Nat) ≠ 8),
    bAll_substNumRaw_ne (by omega : (10 : Nat) ≠ 8), bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 8),
    add_substNum, one_substNum, imp_substNumRaw, and_substNumRaw, neg_substNumRaw, eq_substNumRaw,
    seqPtAt_substNumRaw, substNum_var_same, substNum_var_ne (by omega : (9 : Nat) ≠ 8),
    substNum_var_ne (by omega : (10 : Nat) ≠ 8), substNum_var_ne (by omega : (11 : Nat) ≠ 8),
    subst_var_lt ht, subst_var_lt hn] at d8
  have d9 := bAllL' (M + 1) hjM d8 rfl
    (Nat.lt_succ_of_le <|
      bAll_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
      bAll_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
      imp_maxVar_le (N := M) (and_maxVar_le
        (neg_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))
        (Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 10) (.var 11)) (by dsimp [NumTerm.maxVar]; omega)))
        (neg_maxVar_le (Nat.le_trans (seqPtAt_maxVar_le c n (.var 9) (.var 10) (.var 11))
          (by dsimp [NumTerm.maxVar]; omega))))
  simp only [bAll_substNumRaw_ne (by omega : (10 : Nat) ≠ 9),
    bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 9), add_substNum, one_substNum,
    imp_substNumRaw, and_substNumRaw, neg_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 9),
    substNum_var_ne (by omega : (10 : Nat) ≠ 9), substNum_var_ne (by omega : (11 : Nat) ≠ 9),
    subst_var_lt (by omega : n.maxVar < 9)] at d9
  have d10 := bAllLVar 10 (M + 2) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var 10) (.var 11)).maxVar ≤ M + 1 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var 10) (.var 11)) (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var (M + 1)) (.var 10) (.var 11)).maxVar ≤ M + 1 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var (M + 1)) (.var 10) (.var 11))
        (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <| bAll_maxVar_le (by omega) (add_one_maxVar_le (by omega)) <|
      imp_maxVar_le (and_maxVar_le (neg_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega)
        (by dsimp [NumTerm.maxVar]; omega))) h1) (neg_maxVar_le h2)) (seqPtBounds qI).1 d9
  simp only [bAll_substNumRaw_ne (by omega : (11 : Nat) ≠ 10), add_substNum, one_substNum,
    imp_substNumRaw, and_substNumRaw, neg_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 10),
    substNum_var_ne (by omega : M + 1 ≠ 10), substNum_var_ne (by omega : (11 : Nat) ≠ 10),
    subst_var_lt (by omega : n.maxVar < 10)] at d10
  have d11 := bAllLVar 11 (M + 3) (.add n .one) _ rfl (by
    have h1 : (seqPtAt c n (.var M) (.var (M + 2)) (.var 11)).maxVar ≤ M + 2 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var (M + 2)) (.var 11))
        (by dsimp [NumTerm.maxVar]; omega)
    have h2 : (seqPtAt c n (.var (M + 1)) (.var (M + 2)) (.var 11)).maxVar ≤ M + 2 :=
      Nat.le_trans (seqPtAt_maxVar_le c n (.var (M + 1)) (.var (M + 2)) (.var 11))
        (by dsimp [NumTerm.maxVar]; omega)
    refine Nat.lt_succ_of_le <| imp_maxVar_le
      (and_maxVar_le (neg_maxVar_le (eq_maxVar_le (by dsimp [NumTerm.maxVar]; omega)
        (by dsimp [NumTerm.maxVar]; omega))) h1) (neg_maxVar_le h2)) (seqPtBounds qI).2 d10
  simp only [imp_substNumRaw, and_substNumRaw, neg_substNumRaw, eq_substNumRaw, seqPtAt_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 11),
    substNum_var_ne (by omega : M + 1 ≠ 11), substNum_var_ne (by omega : M + 2 ≠ 11),
    subst_var_lt (by omega : n.maxVar < 11)] at d11
  have hNeM : V0AlphaProof Γw [.neg (.eq (.var M) (.var (M + 1)))] :=
    v0AlphaNegContra (.eq i j) (.eq (.var M) (.var (M + 1)))
      (seqEqTrans i (.var (M + 1)) j
        (seqEqTrans i (.var M) (.var (M + 1)) (V0AlphaProof.weakL _ (seqEqSym _ _ eI))
          (gAxIn (.eq (.var M) (.var (M + 1))) List.mem_cons_self List.mem_cons_self))
        (V0AlphaProof.weakL _ eJ))
      (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hNe)
  have hNegM := v0AlphaMp d11 (V0AlphaProof.andR _ _ hNeM qI)
  exact v0AlphaNegContra _ _ (seqPtAtCong c n j x y (.var (M + 1)) (.var (M + 2)) (.var (M + 3))
    (V0AlphaProof.weakL _ (seqEqSym _ _ eJ)) (V0AlphaProof.weakL _ (seqEqSym _ _ eX))
    (V0AlphaProof.weakL _ (seqEqSym _ _ eY)) (gAxIn _ List.mem_cons_self List.mem_cons_self)) hNegM

private def seqSpecStepAdj {Γ Γ' : List SigmaB0Form} (c : Nat) (n tSeq : NumTerm)
    (hn : n.maxVar < 8) (ht : tSeq.maxVar < 8)
    (hUnq : V0AlphaProof Γ [.bAll 8 tSeq (seqUniqueAtWith 9 10 11 12 c n (.var 8))])
    (hStp : V0AlphaProof Γ [.bAll 8 tSeq (.imp (.lt (.add (.var 8) .one) tSeq)
      (seqStepEdgeWith 9 10 11 12 c n (.var 8) (.add (.var 8) .one)))])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (k k' x₁ y₁ x₂ y₂ : NumTerm)
    (hk : V0AlphaProof Γ' [.lt k tSeq]) (hk' : V0AlphaProof Γ' [.lt k' tSeq])
    (hSucc : V0AlphaProof Γ' [.eq (.add k .one) k'])
    (hP1 : V0AlphaProof Γ' [seqPtAt c n k x₁ y₁]) (hP2 : V0AlphaProof Γ' [seqPtAt c n k' x₂ y₂]) :
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₂ y₂] := by
  let M0 := max (max (listMaxVar Γ') (max n.maxVar tSeq.maxVar))
    (max (max k.maxVar k'.maxVar) (max (max x₁.maxVar y₁.maxVar) (max x₂.maxVar (max y₂.maxVar 12)))) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ' < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tSeq.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk : k.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk' : k'.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx1 : x₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy1 : y₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx2 : x₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy2 : y₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  refine withEqList M [k] (fun t ht => by simp at ht; subst ht; exact hMk)
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Nat.lt_of_le_of_lt (seqAdjTerms_maxVar_le x₁ y₁ x₂ y₂) (by omega)) ?_
  let Γw := eqDefs M [k] ++ Γ'
  have hΓw : listMaxVar Γw < M + 1 := by
    dsimp only [Γw]; rw [listMaxVar_append]
    exact Nat.max_lt.mpr ⟨eqDefs_listMaxVar_lt (fun t ht => by simp at ht; subst ht; omega)
      (by simp) (by omega), by omega⟩
  let subW : ∀ {γ}, γ ∈ Γ' → γ ∈ Γw := fun hγ => List.mem_append_right (eqDefs M [k]) hγ
  have eK : V0AlphaProof Γw [.eq (.var M) k] := gAxIn (.eq (.var M) k) List.mem_cons_self List.mem_cons_self
  have hkM := seqLtEq (.var M) k tSeq eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hk)
  have hSuccM : V0AlphaProof Γw [.eq (.add (.var M) .one) k'] :=
    v0AlphaCut2 eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hSucc)
      (v0AlphaArith2 (.eq (.var M) k) (.eq (.add k .one) k') (.eq (.add (.var M) .one) k')
        rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
        fun ρ L a b => decide_eq_true (by
          have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
          simp only [NumTerm.evalLen] at ha hb ⊢; omega))
  have hLtSucc := seqLtEq (.add (.var M) .one) k' tSeq hSuccM (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hk')
  have s8 := bAllL' M hkM (gSubsetSeq (fun γ h => subW (sub γ h)) (fun _ h => h) hStp) rfl
    (Nat.lt_of_le_of_lt (imp_maxVar_le (N := M - 1)
      (lt_maxVar_le (add_one_maxVar_le (var_maxVar_le (by omega))) (by omega))
      (Nat.le_trans (seqStepEdgeWith_maxVar_le 9 10 11 12 c n (.var 8) (.add (.var 8) .one))
        (by dsimp [NumTerm.maxVar]; omega))) (by omega))
  simp only [imp_substNumRaw, lt_substNumRaw, add_substNum, one_substNum, seqStepEdgeWith,
    bEx_substNumRaw_ne (by omega : (9 : Nat) ≠ 8), bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 8),
    bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 8), bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 8),
    and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : (9 : Nat) ≠ 8),
    substNum_var_ne (by omega : (10 : Nat) ≠ 8), substNum_var_ne (by omega : (11 : Nat) ≠ 8),
    substNum_var_ne (by omega : (12 : Nat) ≠ 8), subst_var_lt hn, subst_var_lt ht] at s8
  refine gCutSelf _ (v0AlphaMp s8 hLtSucc) ?_
  have hBdyBase : ∀ {N : Nat} (vx1 vy1 vx2 vy2 : Nat),
      M ≤ N → vx1 ≤ N → vy1 ≤ N → vx2 ≤ N → vy2 ≤ N →
      ((seqPtAt c n (.var M) (.var vx1) (.var vy1)).and
        ((seqPtAt c n (.add (.var M) .one) (.var vx2) (.var vy2)).and
          (seqAdjTerms (.var vx1) (.var vy1) (.var vx2) (.var vy2)))).maxVar ≤ N :=
    fun {N} vx1 vy1 vx2 vy2 hM hx1 hy1 hx2 hy2 =>
      and_maxVar_le (Nat.le_trans (seqPtAt_maxVar_le c n (.var M) (.var vx1) (.var vy1))
        (by dsimp [NumTerm.maxVar]; omega))
        (and_maxVar_le (Nat.le_trans (seqPtAt_maxVar_le c n (.add (.var M) .one) (.var vx2) (.var vy2))
          (by dsimp [NumTerm.maxVar]; omega))
          (Nat.le_trans (seqAdjTerms_maxVar_le (.var vx1) (.var vy1) (.var vx2) (.var vy2))
            (by dsimp [NumTerm.maxVar]; omega)))
  have hΓw' : listMaxVar (eqDefs M [k] ++ Γ') < M + 1 := hΓw
  have hMΔ : listMaxVar [seqAdjTerms x₁ y₁ x₂ y₂] < M :=
    listMaxVar_lt_of_all (by omega) fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Nat.lt_of_le_of_lt (seqAdjTerms_maxVar_le x₁ y₁ x₂ y₂) (by omega)
  refine bExL' (M + 1) (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    hBdyBase 9 10 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
    hΓw'⟩, Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 9),
    bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 9), bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 9),
    add_substNum, one_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 9),
    substNum_var_ne (by omega : (10 : Nat) ≠ 9), substNum_var_ne (by omega : (11 : Nat) ≠ 9),
    substNum_var_ne (by omega : (12 : Nat) ≠ 9), subst_var_lt (by omega : n.maxVar < 9)]
  refine gSwap01 ?_
  refine bExL' (M + 2) (by
    rw [listMaxVar_cons]
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) 10 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (lt_maxVar_le (N := M + 1) (var_maxVar_le (by omega))
        (add_one_maxVar_le (by omega))) (by omega), Nat.lt_trans hΓw' (by omega)⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 10),
    bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 10), add_substNum, one_substNum,
    and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 10), substNum_var_ne (by omega : M + 1 ≠ 10),
    substNum_var_ne (by omega : (11 : Nat) ≠ 10), substNum_var_ne (by omega : (12 : Nat) ≠ 10),
    subst_var_lt (by omega : n.maxVar < 10)]
  refine gSwap01 ?_
  refine bExL' (M + 3) (by
    rw [listMaxVar_cons, listMaxVar_cons]
    have hL1 : (SigmaB0Form.lt (.var (M + 2)) (n.add .one)).maxVar < M + 3 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 2) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL2 : (SigmaB0Form.lt (.var (M + 1)) (n.add .one)).maxVar < M + 3 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 2) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 2) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 2) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) (M + 2) 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨hL1, Nat.max_lt.mpr ⟨hL2, Nat.lt_trans hΓw' (by omega)⟩⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 11), add_substNum, one_substNum,
    and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 11), substNum_var_ne (by omega : M + 1 ≠ 11),
    substNum_var_ne (by omega : M + 2 ≠ 11), substNum_var_ne (by omega : (12 : Nat) ≠ 11),
    subst_var_lt (by omega : n.maxVar < 11)]
  refine gSwap01 ?_
  refine bExL' (M + 4) (by
    rw [listMaxVar_cons, listMaxVar_cons, listMaxVar_cons]
    have hL1 : (SigmaB0Form.lt (.var (M + 3)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL2 : (SigmaB0Form.lt (.var (M + 2)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL3 : (SigmaB0Form.lt (.var (M + 1)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 3) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) (M + 2) (M + 3) 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨hL1, Nat.max_lt.mpr ⟨hL2, Nat.max_lt.mpr ⟨hL3, Nat.lt_trans hΓw' (by omega)⟩⟩⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [add_substNum, one_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 12), substNum_var_ne (by omega : M + 1 ≠ 12),
    substNum_var_ne (by omega : M + 2 ≠ 12), substNum_var_ne (by omega : M + 3 ≠ 12),
    subst_var_lt (by omega : n.maxVar < 12)]
  refine withSecondAnd3 fun q1Raw q2Raw qAdj => ?_
  have q1K := seqPtAtCong c n (.var M) (.var (M + 1)) (.var (M + 2)) k (.var (M + 1)) (.var (M + 2))
    (gSubsetSeq (fun _ h => liftTail5 h) (fun _ h => h) eK) (v0AlphaEqRefl _) (v0AlphaEqRefl _) q1Raw
  have q2K := seqPtAtCong c n (.add (.var M) .one) (.var (M + 3)) (.var (M + 4)) k'
    (.var (M + 3)) (.var (M + 4)) (gSubsetSeq (fun _ h => liftTail5 h) (fun _ h => h) hSuccM)
    (v0AlphaEqRefl _) (v0AlphaEqRefl _) q2Raw
  have uX1 := seqSpecUniqSide c n tSeq hn hUnq (fun _ h => liftTail5 (subW (sub _ h))) false k
    (.var (M + 1)) (.var (M + 2)) x₁ y₁
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hk) q1K
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hP1)
  have uY1 := seqSpecUniqSide c n tSeq hn hUnq (fun _ h => liftTail5 (subW (sub _ h))) true k
    (.var (M + 1)) (.var (M + 2)) x₁ y₁
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hk) q1K
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hP1)
  have uX2 := seqSpecUniqSide c n tSeq hn hUnq (fun _ h => liftTail5 (subW (sub _ h))) false k'
    (.var (M + 3)) (.var (M + 4)) x₂ y₂
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hk') q2K
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hP2)
  have uY2 := seqSpecUniqSide c n tSeq hn hUnq (fun _ h => liftTail5 (subW (sub _ h))) true k'
    (.var (M + 3)) (.var (M + 4)) x₂ y₂
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hk') q2K
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hP2)
  exact seqAdjTermsCong (.var (M + 1)) (.var (M + 2)) (.var (M + 3)) (.var (M + 4))
    x₁ y₁ x₂ y₂ uX1 uY1 uX2 uY2 qAdj

private def seqSpecOfCore {Γ : List SigmaB0Form} (c : Nat) (n tSeq : NumTerm)
    (hn : n.maxVar < 8) (ht : tSeq.maxVar < 8)
    (hPos : V0AlphaProof Γ [.lt .zero tSeq])
    (hHas : V0AlphaProof Γ [.bAll 8 tSeq (seqHasPtWith 9 10 c n (.var 8))])
    (hUnq : V0AlphaProof Γ [.bAll 8 tSeq (seqUniqueAtWith 9 10 11 12 c n (.var 8))])
    (hDst : V0AlphaProof Γ [seqDistinctWith 8 9 10 11 c n tSeq])
    (hStp : V0AlphaProof Γ [.bAll 8 tSeq (.imp (.lt (.add (.var 8) .one) tSeq)
      (seqStepEdgeWith 9 10 11 12 c n (.var 8) (.add (.var 8) .one)))]) :
    SeqSpec Γ :=
  { c := c, n := n, tSeq := tSeq, hPos := hPos
    elimPt := @fun _ _ => seqSpecElimPt c n tSeq hn hHas
    uniqPt := @fun _ sub k x₁ y₁ x₂ y₂ hk hP1 hP2 =>
      ⟨seqSpecUniqSide c n tSeq hn hUnq sub false k x₁ y₁ x₂ y₂ hk hP1 hP2,
       seqSpecUniqSide c n tSeq hn hUnq sub true k x₁ y₁ x₂ y₂ hk hP1 hP2⟩
    distinctPt := @fun _ => seqSpecDistinctPt c n tSeq hn ht hDst
    stepAdj := @fun _ => seqSpecStepAdj c n tSeq hn ht hUnq hStp }

/-- Constructs a `SeqSpec Γ` from `isSeqCurveBForm n tB` (`hn : n.maxVar < 8`, `ht : tB.maxVar < 8`). -/
def seqSpecOfIsSeqCurveB {Γ : List SigmaB0Form} (n tB : NumTerm)
    (hn : n.maxVar < 8) (ht : tB.maxVar < 8)
    (hCurve : V0AlphaProof Γ [isSeqCurveBForm n tB]) : SeqSpec Γ :=
  let hLe4 := v0AlphaAndE₁ hCurve
  let hPos : V0AlphaProof Γ [.lt .zero tB] :=
    v0AlphaCut1 hLe4 (v0AlphaArith1 (.le (numConst 4) tB) (.lt .zero tB) rfl rfl List.mem_cons_self
      fun ρ L h => decide_eq_true (by
        have a := of_decide_eq_true h; simp only [numConst_evalLen, NumTerm.evalLen] at a ⊢; omega))
  let h2 := v0AlphaAndE₂ hCurve
  let h3 := v0AlphaAndE₂ h2
  let hHas := v0AlphaAndE₁ h3
  let h4 := v0AlphaAndE₂ h3
  let hUnq := v0AlphaAndE₁ h4
  let h5 := v0AlphaAndE₂ h4
  let hDst := v0AlphaAndE₁ h5
  let hStp := v0AlphaAndE₁ (v0AlphaAndE₂ h5)
  seqSpecOfCore 0 n tB hn ht hPos hHas hUnq hDst hStp

/-- Extracts wrap-around adjacency `seqAdjTerms x₁ y₁ x₀ y₀` from `isSeqCurveBForm n tB`
whenever `k + 1 = tB`. -/
def seqCurveBWrapEdge {Γ : List SigmaB0Form} (n tB : NumTerm)
    (hn : n.maxVar < 8) (ht : tB.maxVar < 8)
    (hCurve : V0AlphaProof Γ [isSeqCurveBForm n tB]) (k x₁ y₁ x₀ y₀ : NumTerm)
    (hk : V0AlphaProof Γ [.lt k tB]) (hLast : V0AlphaProof Γ [.eq (.add k .one) tB])
    (hPk : V0AlphaProof Γ [seqPtAt 0 n k x₁ y₁])
    (hP0 : V0AlphaProof Γ [seqPtAt 0 n .zero x₀ y₀]) :
    V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₀ y₀] := by
  let S := seqSpecOfIsSeqCurveB n tB hn ht hCurve
  have hWrap : V0AlphaProof Γ [.bAll 8 tB (.imp (.eq (.add (.var 8) .one) tB)
      (seqStepEdgeWith 9 10 11 12 0 n (.var 8) .zero))] :=
    v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ hCurve)))))
  let M0 := max (max (listMaxVar Γ) (max n.maxVar tB.maxVar))
    (max (max k.maxVar x₁.maxVar) (max y₁.maxVar (max x₀.maxVar (max y₀.maxVar 12)))) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tB.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk : k.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx1 : x₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy1 : y₁.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx0 : x₀.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy0 : y₀.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  refine withEqList M [k] (fun t ht => by simp at ht; subst ht; exact hMk)
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Nat.lt_of_le_of_lt (seqAdjTerms_maxVar_le x₁ y₁ x₀ y₀) (by omega)) ?_
  let Γw := eqDefs M [k] ++ Γ
  have hΓw : listMaxVar Γw < M + 1 := by
    dsimp only [Γw]; rw [listMaxVar_append]
    exact Nat.max_lt.mpr ⟨eqDefs_listMaxVar_lt (fun t ht => by simp at ht; subst ht; omega)
      (by simp) (by omega), by omega⟩
  let subW : ∀ {γ}, γ ∈ Γ → γ ∈ Γw := fun hγ => List.mem_append_right (eqDefs M [k]) hγ
  have eK : V0AlphaProof Γw [.eq (.var M) k] := gAxIn (.eq (.var M) k) List.mem_cons_self List.mem_cons_self
  have hkM := seqLtEq (.var M) k tB eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hk)
  have hSuccM : V0AlphaProof Γw [.eq (.add (.var M) .one) tB] :=
    v0AlphaCut2 eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hLast)
      (v0AlphaArith2 (.eq (.var M) k) (.eq (.add k .one) tB) (.eq (.add (.var M) .one) tB)
        rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
        fun ρ L a b => decide_eq_true (by
          have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
          simp only [NumTerm.evalLen] at ha hb ⊢; omega))
  have w8 := bAllL' M hkM (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hWrap) rfl
    (Nat.lt_of_le_of_lt (imp_maxVar_le (N := M - 1)
      (eq_maxVar_le (add_one_maxVar_le (var_maxVar_le (by omega))) (by omega))
      (Nat.le_trans (seqStepEdgeWith_maxVar_le 9 10 11 12 0 n (.var 8) .zero)
        (by dsimp [NumTerm.maxVar]; omega))) (by omega))
  simp only [imp_substNumRaw, eq_substNumRaw, add_substNum, one_substNum, zero_substNum,
    seqStepEdgeWith,
    bEx_substNumRaw_ne (by omega : (9 : Nat) ≠ 8), bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 8),
    bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 8), bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 8),
    and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : (9 : Nat) ≠ 8),
    substNum_var_ne (by omega : (10 : Nat) ≠ 8), substNum_var_ne (by omega : (11 : Nat) ≠ 8),
    substNum_var_ne (by omega : (12 : Nat) ≠ 8), subst_var_lt hn, subst_var_lt ht] at w8
  refine gCutSelf _ (v0AlphaMp w8 hSuccM) ?_
  have hBdyBase : ∀ {N : Nat} (vx1 vy1 vx2 vy2 : Nat),
      M ≤ N → vx1 ≤ N → vy1 ≤ N → vx2 ≤ N → vy2 ≤ N →
      ((seqPtAt 0 n (.var M) (.var vx1) (.var vy1)).and
        ((seqPtAt 0 n .zero (.var vx2) (.var vy2)).and
          (seqAdjTerms (.var vx1) (.var vy1) (.var vx2) (.var vy2)))).maxVar ≤ N :=
    fun {N} vx1 vy1 vx2 vy2 hM hx1 hy1 hx2 hy2 =>
      and_maxVar_le (Nat.le_trans (seqPtAt_maxVar_le 0 n (.var M) (.var vx1) (.var vy1))
        (by dsimp [NumTerm.maxVar]; omega))
        (and_maxVar_le (Nat.le_trans (seqPtAt_maxVar_le 0 n .zero (.var vx2) (.var vy2))
          (by dsimp [NumTerm.maxVar]; omega))
          (Nat.le_trans (seqAdjTerms_maxVar_le (.var vx1) (.var vy1) (.var vx2) (.var vy2))
            (by dsimp [NumTerm.maxVar]; omega)))
  have hΓw' : listMaxVar (eqDefs M [k] ++ Γ) < M + 1 := hΓw
  have hMΔ : listMaxVar [seqAdjTerms x₁ y₁ x₀ y₀] < M :=
    listMaxVar_lt_of_all (by omega) fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Nat.lt_of_le_of_lt (seqAdjTerms_maxVar_le x₁ y₁ x₀ y₀) (by omega)
  refine bExL' (M + 1) (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    bEx_maxVar_le (N := M) (by omega) (add_one_maxVar_le (by omega)) <|
    hBdyBase 9 10 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
    hΓw'⟩, Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (10 : Nat) ≠ 9),
    bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 9), bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 9),
    add_substNum, one_substNum, zero_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 9),
    substNum_var_ne (by omega : (10 : Nat) ≠ 9), substNum_var_ne (by omega : (11 : Nat) ≠ 9),
    substNum_var_ne (by omega : (12 : Nat) ≠ 9), subst_var_lt (by omega : n.maxVar < 9)]
  refine gSwap01 ?_
  refine bExL' (M + 2) (by
    rw [listMaxVar_cons]
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 1) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) 10 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (lt_maxVar_le (N := M + 1) (var_maxVar_le (by omega))
        (add_one_maxVar_le (by omega))) (by omega), Nat.lt_trans hΓw' (by omega)⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (11 : Nat) ≠ 10),
    bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 10),
    add_substNum, one_substNum, zero_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 10), substNum_var_ne (by omega : M + 1 ≠ 10),
    substNum_var_ne (by omega : (11 : Nat) ≠ 10), substNum_var_ne (by omega : (12 : Nat) ≠ 10),
    subst_var_lt (by omega : n.maxVar < 10)]
  refine gSwap01 ?_
  refine bExL' (M + 3) (by
    rw [listMaxVar_cons, listMaxVar_cons]
    have hL1 : (SigmaB0Form.lt (.var (M + 2)) (n.add .one)).maxVar < M + 3 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 2) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL2 : (SigmaB0Form.lt (.var (M + 1)) (n.add .one)).maxVar < M + 3 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 2) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 2) (by omega) (add_one_maxVar_le (by omega)) <|
      bEx_maxVar_le (N := M + 2) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) (M + 2) 11 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨hL1, Nat.max_lt.mpr ⟨hL2, Nat.lt_trans hΓw' (by omega)⟩⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [bEx_substNumRaw_ne (by omega : (12 : Nat) ≠ 11),
    add_substNum, one_substNum, zero_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 11), substNum_var_ne (by omega : M + 1 ≠ 11),
    substNum_var_ne (by omega : M + 2 ≠ 11), substNum_var_ne (by omega : (12 : Nat) ≠ 11),
    subst_var_lt (by omega : n.maxVar < 11)]
  refine gSwap01 ?_
  refine bExL' (M + 4) (by
    rw [listMaxVar_cons, listMaxVar_cons, listMaxVar_cons]
    have hL1 : (SigmaB0Form.lt (.var (M + 3)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL2 : (SigmaB0Form.lt (.var (M + 2)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    have hL3 : (SigmaB0Form.lt (.var (M + 1)) (n.add .one)).maxVar < M + 4 :=
      Nat.lt_of_le_of_lt
        (lt_maxVar_le (N := M + 3) (var_maxVar_le (by omega)) (add_one_maxVar_le (by omega))) (by omega)
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_succ_of_le <|
      bEx_maxVar_le (N := M + 3) (by omega) (add_one_maxVar_le (by omega)) <|
      hBdyBase (M + 1) (M + 2) (M + 3) 12 (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.max_lt.mpr ⟨hL1, Nat.max_lt.mpr ⟨hL2, Nat.max_lt.mpr ⟨hL3, Nat.lt_trans hΓw' (by omega)⟩⟩⟩⟩,
      Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [zero_substNum, and_substNumRaw, seqPtAt_substNumRaw, seqAdjTerms_substNumRaw,
    substNum_var_same, substNum_var_ne (by omega : M ≠ 12), substNum_var_ne (by omega : M + 1 ≠ 12),
    substNum_var_ne (by omega : M + 2 ≠ 12), substNum_var_ne (by omega : M + 3 ≠ 12),
    subst_var_lt (by omega : n.maxVar < 12)]
  refine withSecondAnd3 fun q1Raw q2Raw qAdj => ?_
  have q1K := seqPtAtCong 0 n (.var M) (.var (M + 1)) (.var (M + 2)) k (.var (M + 1)) (.var (M + 2))
    (gSubsetSeq (fun _ h => liftTail5 h) (fun _ h => h) eK) (v0AlphaEqRefl _) (v0AlphaEqRefl _) q1Raw
  have ⟨uX1, uY1⟩ := S.uniqPt (fun _ h => liftTail5 (subW h)) k (.var (M + 1)) (.var (M + 2)) x₁ y₁
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hk) q1K
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hPk)
  have ⟨uX2, uY2⟩ := S.uniqPt (fun _ h => liftTail5 (subW h)) .zero (.var (M + 3)) (.var (M + 4)) x₀ y₀
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) S.hPos) q2Raw
    (gSubsetSeq (fun _ h => liftTail5 (subW h)) (fun _ h => h) hP0)
  exact seqAdjTermsCong (.var (M + 1)) (.var (M + 2)) (.var (M + 3)) (.var (M + 4))
    x₁ y₁ x₀ y₀ uX1 uY1 uX2 uY2 qAdj

/-- Constructs a `SeqSpec Γ` from `connectsRSeqForm n tR x₁ y₁ x₂ y₂`
(`hn : n.maxVar < 8`, `ht : tR.maxVar < 8`). -/
def seqSpecOfConnectsR {Γ : List SigmaB0Form} (n tR x₁ y₁ x₂ y₂ : NumTerm)
    (hn : n.maxVar < 8) (ht : tR.maxVar < 8)
    (hConn : V0AlphaProof Γ [connectsRSeqForm n tR x₁ y₁ x₂ y₂]) : SeqSpec Γ :=
  let c1 := v0AlphaAndE₂ hConn
  let hLe2 := v0AlphaAndE₁ c1
  let hPos : V0AlphaProof Γ [.lt .zero tR] :=
    v0AlphaCut1 hLe2 (v0AlphaArith1 (.le (numConst 2) tR) (.lt .zero tR) rfl rfl List.mem_cons_self
      fun ρ L h => decide_eq_true (by
        have a := of_decide_eq_true h; simp only [numConst_evalLen, NumTerm.evalLen] at a ⊢; omega))
  let c2 := v0AlphaAndE₂ c1
  let c3 := v0AlphaAndE₂ c2
  let hHas := v0AlphaAndE₁ c3
  let c4 := v0AlphaAndE₂ c3
  let hUnq := v0AlphaAndE₁ c4
  let c5 := v0AlphaAndE₂ c4
  let hDst := v0AlphaAndE₁ c5
  let hStp := v0AlphaAndE₁ (v0AlphaAndE₂ c5)
  seqSpecOfCore 1 n tR hn ht hPos hHas hUnq hDst hStp

/-- Extracts start point `(x₁, y₁)` at `0` and end point `(x₂, y₂)` at `k` (`k + 1 = tR`)
from `connectsRSeqForm`. -/
def seqRedEndpoints {Γ : List SigmaB0Form} (n tR x₁ y₁ x₂ y₂ : NumTerm)
    (hn : n.maxVar < 8) (ht : tR.maxVar < 8) (hx : x₂.maxVar < 8) (hy : y₂.maxVar < 8)
    (hConn : V0AlphaProof Γ [connectsRSeqForm n tR x₁ y₁ x₂ y₂]) :
    V0AlphaProof Γ [seqPtAt 1 n .zero x₁ y₁] ×
    (∀ k : NumTerm, V0AlphaProof Γ [.lt k tR] → V0AlphaProof Γ [.eq (.add k .one) tR] →
      V0AlphaProof Γ [seqPtAt 1 n k x₂ y₂]) := by
  let c7 := v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂ (v0AlphaAndE₂
    (v0AlphaAndE₂ (v0AlphaAndE₂ hConn))))))
  refine ⟨v0AlphaAndE₁ c7, fun k hk hLast => ?_⟩
  have hAllEnd : V0AlphaProof Γ [.bAll 8 tR (.imp (.eq (.add (.var 8) .one) tR)
      (seqPtAt 1 n (.var 8) x₂ y₂))] := v0AlphaAndE₂ c7
  let M0 := max (max (listMaxVar Γ) (max n.maxVar tR.maxVar))
    (max (max k.maxVar x₂.maxVar) (max y₂.maxVar 12)) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ < M := by rw [hMeq]; dsimp [M0]; omega
  have hMn : n.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : tR.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMk : k.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMx2 : x₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMy2 : y₂.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hM12 : 12 < M := by rw [hMeq]; dsimp [M0]; omega
  refine withEqList M [k] (fun t ht' => by simp at ht'; subst ht'; exact hMk)
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Nat.lt_of_le_of_lt (seqPtAt_maxVar_le 1 n k x₂ y₂) (by omega)) ?_
  let Γw := eqDefs M [k] ++ Γ
  let subW : ∀ {γ}, γ ∈ Γ → γ ∈ Γw := fun hγ => List.mem_append_right (eqDefs M [k]) hγ
  have eK : V0AlphaProof Γw [.eq (.var M) k] := gAxIn (.eq (.var M) k) List.mem_cons_self List.mem_cons_self
  have hkM := seqLtEq (.var M) k tR eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hk)
  have hLastM : V0AlphaProof Γw [.eq (.add (.var M) .one) tR] :=
    v0AlphaCut2 eK (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hLast)
      (v0AlphaArith2 (.eq (.var M) k) (.eq (.add k .one) tR) (.eq (.add (.var M) .one) tR)
        rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
        fun ρ L a b => decide_eq_true (by
          have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
          simp only [NumTerm.evalLen] at ha hb ⊢; omega))
  have e8 := bAllL' M hkM (gSubsetSeq (fun _ h => subW h) (fun _ h => h) hAllEnd) rfl
    (Nat.lt_of_le_of_lt (imp_maxVar_le (N := M - 1)
      (eq_maxVar_le (add_one_maxVar_le (var_maxVar_le (by omega))) (by omega))
      (Nat.le_trans (seqPtAt_maxVar_le 1 n (.var 8) x₂ y₂) (by dsimp [NumTerm.maxVar]; omega))) (by omega))
  simp only [imp_substNumRaw, eq_substNumRaw, add_substNum, one_substNum, seqPtAt_substNumRaw,
    substNum_var_same, subst_var_lt ht, subst_var_lt hn, subst_var_lt hx, subst_var_lt hy] at e8
  exact seqPtAtCong 1 n (.var M) x₂ y₂ k x₂ y₂ eK (v0AlphaEqRefl _) (v0AlphaEqRefl _)
    (v0AlphaMp e8 hLastM)

/-! ## Section 4C-3: Abstract `PathSpec`, Geometry Operations, and Discrete IVT -/

private theorem memTail3 {a b c : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: Γ := .tail _ (.tail _ (.tail _ h))
private theorem memTail4 {a b c d : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: Γ := .tail _ (memTail3 h)
private theorem memTail6 {a b c d e f : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: f :: Γ := memTail3 (memTail3 h)
private theorem memTail7 {a b c d e f g : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: f :: g :: Γ := .tail _ (memTail6 h)
private theorem memTail8 {a b c d e f g k : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: f :: g :: k :: Γ := .tail _ (memTail7 h)
private theorem memTail9 {a b c d e f g k l : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: f :: g :: k :: l :: Γ := memTail3 (memTail6 h)
private theorem memTail10 {a b c d e f g k l m : SigmaB0Form} {Γ : List SigmaB0Form} {γ : SigmaB0Form}
    (h : γ ∈ Γ) : γ ∈ a :: b :: c :: d :: e :: f :: g :: k :: l :: m :: Γ := .tail _ (memTail9 h)
private def gWeak3 (a b c : SigmaB0Form) {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: Γ) Δ := gSubsetSeq (fun _ => memTail3) (fun _ h' => h') h
private def gWeak4 (a b c d : SigmaB0Form) {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: Γ) Δ := gSubsetSeq (fun _ => memTail4) (fun _ h' => h') h
private def gWeak5 (a b c d e : SigmaB0Form) {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: e :: Γ) Δ := gSubsetSeq (fun _ => liftTail5) (fun _ h' => h') h
private def gWeak6 (a b c d e f : SigmaB0Form) {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: e :: f :: Γ) Δ := gSubsetSeq (fun _ => memTail6) (fun _ h' => h') h
private def v0AlphaOrOfList2 {Γ : List SigmaB0Form} {A B : SigmaB0Form}
    (h : V0AlphaProof Γ [A, B]) : V0AlphaProof Γ [.or A B] :=
  V0AlphaProof.contrR (.or A B) (V0AlphaProof.orR₂ A B
    (V0AlphaProof.exchR (Δ₁ := []) (.or A B) B (V0AlphaProof.orR₁ A B h)))

private def v0AlphaArith3 {Γ : List SigmaB0Form} (a₁ a₂ a₃ b : SigmaB0Form)
    (h1 : a₁.isArithAtom = true) (h2 : a₂.isArithAtom = true) (h3 : a₃.isArithAtom = true)
    (hb : b.isArithAtom = true) (hm1 : a₁ ∈ Γ) (hm2 : a₂ ∈ Γ) (hm3 : a₃ ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true →
      satArithAtom ρ L a₃ = true → satArithAtom ρ L b = true) : V0AlphaProof Γ [b] :=
  gSubsetSeq (fun _ hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (fun _ hx => hx)
    (v0AlphaArith [a₁, a₂, a₃] [b]
      (fun _ hφ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (rfl | rfl | rfl) | rfl <;> assumption)
      fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self)) (hΓ _ (.tail _ (.tail _ List.mem_cons_self)))⟩)

private def v0AlphaArith4 {Γ : List SigmaB0Form} (a₁ a₂ a₃ a₄ b : SigmaB0Form)
    (h1 : a₁.isArithAtom = true) (h2 : a₂.isArithAtom = true) (h3 : a₃.isArithAtom = true)
    (h4 : a₄.isArithAtom = true) (hb : b.isArithAtom = true)
    (hm1 : a₁ ∈ Γ) (hm2 : a₂ ∈ Γ) (hm3 : a₃ ∈ Γ) (hm4 : a₄ ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true →
      satArithAtom ρ L a₃ = true → satArithAtom ρ L a₄ = true → satArithAtom ρ L b = true) : V0AlphaProof Γ [b] :=
  gSubsetSeq (fun _ hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption) (fun _ hx => hx)
    (v0AlphaArith [a₁, a₂, a₃, a₄] [b]
      (fun _ hφ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (rfl | rfl | rfl | rfl) | rfl <;> assumption)
      fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self)) (hΓ _ (.tail _ (.tail _ List.mem_cons_self)))
        (hΓ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩)

private def v0AlphaArith5 {Γ : List SigmaB0Form} (a₁ a₂ a₃ a₄ a₅ b : SigmaB0Form)
    (h1 : a₁.isArithAtom = true) (h2 : a₂.isArithAtom = true) (h3 : a₃.isArithAtom = true)
    (h4 : a₄.isArithAtom = true) (h5 : a₅.isArithAtom = true) (hb : b.isArithAtom = true)
    (hm1 : a₁ ∈ Γ) (hm2 : a₂ ∈ Γ) (hm3 : a₃ ∈ Γ) (hm4 : a₄ ∈ Γ) (hm5 : a₅ ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true →
      satArithAtom ρ L a₃ = true → satArithAtom ρ L a₄ = true → satArithAtom ρ L a₅ = true →
      satArithAtom ρ L b = true) : V0AlphaProof Γ [b] :=
  gSubsetSeq (fun _ hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (fun _ hx => hx)
    (v0AlphaArith [a₁, a₂, a₃, a₄, a₅] [b]
      (fun _ hφ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (rfl | rfl | rfl | rfl | rfl) | rfl <;> assumption)
      fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self)) (hΓ _ (.tail _ (.tail _ List.mem_cons_self)))
        (hΓ _ (memTail3 List.mem_cons_self)) (hΓ _ (memTail4 List.mem_cons_self))⟩)

private def bExR' {Γ : List SigmaB0Form} {x : Nat} {b : NumTerm} {φ : SigmaB0Form} (s : NumTerm)
    (hnb : modPNoBind x s (toModP 2 φ) = true)
    (hlt : V0AlphaProof Γ [.lt s b]) (hbody : V0AlphaProof Γ [φ.substNumRaw x s]) :
    V0AlphaProof Γ [.bEx x b φ] :=
  v0AlphaBExR x b s φ hnb hlt hbody

/-- Boolean check that no variable satisfying `binds` occurs in `NumTerm` `t`. -/
def termAvoids (binds : Nat → Bool) : NumTerm → Bool
  | .var v => !(binds v)
  | .zero | .one | .len _ => true
  | .add a b | .mul a b => termAvoids binds a && termAvoids binds b

private theorem termAvoids_tail {b₁ b₂ : Nat → Bool} (h : ∀ v, b₁ v = true → b₂ v = true) :
    ∀ t : NumTerm, termAvoids b₂ t = true → termAvoids b₁ t = true
  | .var v, hv => by
      simp only [termAvoids, Bool.not_eq_true'] at hv ⊢
      exact Bool.eq_false_iff.mpr fun ht => by simp [h v ht] at hv
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, hab | .mul a b, hab => by
      dsimp only [termAvoids] at hab ⊢
      obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hab
      exact (Bool.and_eq_true _ _).mpr ⟨termAvoids_tail h a ha, termAvoids_tail h b hb⟩

private theorem hasVar_false_of_termAvoids {b : Nat → Bool} {fv : Nat} (hfv : b fv = true) :
    ∀ t : NumTerm, termAvoids b t = true → numTermHasVar fv t = false
  | .var v, hv => decide_eq_false fun h => by subst h; simp [termAvoids, hfv] at hv
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b', hab | .mul a b', hab => by
      dsimp only [termAvoids, numTermHasVar] at hab ⊢
      obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hab
      rw [hasVar_false_of_termAvoids hfv a ha, hasVar_false_of_termAvoids hfv b' hb]; rfl

private theorem substNum_of_hasVar_false {v : Nat} {s : NumTerm} :
    ∀ t : NumTerm, numTermHasVar v t = false → t.substNum v s = t
  | .var x, h => by
      dsimp only [numTermHasVar] at h
      exact substNum_var_ne (fun e => by subst e; simp at h)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [numTermHasVar, NumTerm.substNum] at h ⊢
      obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
      rw [substNum_of_hasVar_false a ha, substNum_of_hasVar_false b hb]

private theorem bindsLt_var_avoids {b : Nat → Bool} {bHi v : Nat} (hLt : ∀ u, bHi ≤ u → b u = false)
    (hv : bHi ≤ v) : termAvoids b (.var v) = true := by
  simp [termAvoids, hLt v hv]

private theorem bindsConsLt {b : Nat → Bool} {fv bHi : Nat} (hLt : ∀ v, bHi ≤ v → b v = false)
    (hfv : bHi ≤ fv) (v : Nat) (hv : fv + 1 ≤ v) : ((v == fv) || b v) = false := by
  simp [beq_false_of_ne (by omega : v ≠ fv), hLt v (by omega)]

private def v0AlphaCmp2 {Γ : List SigmaB0Form} (A B : SigmaB0Form)
    (hA : A.isArithAtom = true) (hB : B.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L A = true ∨ satArithAtom ρ L B = true) :
    V0AlphaProof Γ [.or A B] :=
  v0AlphaOrOfList2 (gSubsetSeq (fun _ h => by cases h) (fun _ h => h)
    (v0AlphaArith [] [A, B]
      (fun _ h => by
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> assumption)
      fun ρ L _ => by
        rcases hv ρ L with h | h
        · exact ⟨A, List.mem_cons_self, h⟩
        · exact ⟨B, .tail _ List.mem_cons_self, h⟩))

private def v0AlphaDiffWit {Γ Δ : List SigmaB0Form} (s t : NumTerm)
    (hle : V0AlphaProof Γ [.le t s])
    (hGoal : ∀ d : Nat, max (max (listMaxVar Γ) (listMaxVar Δ)) (max s.maxVar t.maxVar) < d →
      V0AlphaProof (.lt (.var d) (.add s .one) :: .eq (.add t (.var d)) s :: Γ) Δ) :
    V0AlphaProof Γ Δ := by
  let M0 := max (max (listMaxVar Γ) (listMaxVar Δ)) (max s.maxVar t.maxVar) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hMΓ : listMaxVar Γ < M := by rw [hMeq]; dsimp [M0]; omega
  have hMΔ : listMaxVar Δ < M := by rw [hMeq]; dsimp [M0]; omega
  have hMs : s.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  have hMt : t.maxVar < M := by rw [hMeq]; dsimp [M0]; omega
  refine withEqList M [s, t] (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> omega)
    (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) hMΓ)
    (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) hMΔ) ?_
  let Γw := eqDefs M [s, t] ++ Γ
  have hΓw : listMaxVar Γw < M + 2 := by
    dsimp only [Γw]; rw [listMaxVar_append]
    exact Nat.max_lt.mpr ⟨eqDefs_listMaxVar_lt (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> omega)
      (by simp) (by omega), by omega⟩
  have eS : V0AlphaProof Γw [.eq (.var M) s] := gAxIn _ List.mem_cons_self List.mem_cons_self
  have eT : V0AlphaProof Γw [.eq (.var (M + 1)) t] := gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self
  have hLeM : V0AlphaProof Γw [.le (.var (M + 1)) (.var M)] :=
    v0AlphaCut3 eS eT (gSubsetSeq (fun _ h => List.mem_append_right _ h) (fun _ h => h) hle)
      (v0AlphaArith3 (.eq (.var M) s) (.eq (.var (M + 1)) t) (.le t s) (.le (.var (M + 1)) (.var M))
        rfl rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
        fun ρ L ha hb hc => by
          have a := of_decide_eq_true ha; have b := of_decide_eq_true hb; have c := of_decide_eq_true hc
          dsimp only [satArithAtom, NumTerm.evalLen] at a b c ⊢; exact decide_eq_true (by omega))
  let xu := M + 2; let xd := M + 3
  let φ : SigmaB0Form := .imp (.le (.var (M + 1)) (.var xu))
    (.bEx xd (.add (.var xu) .one) (.eq (.add (.var (M + 1)) (.var xd)) (.var xu)))
  have h0 : V0AlphaProof Γw [φ.substNumRaw xu .zero] := by
    simp only [φ, imp_substNumRaw, le_substNumRaw, bEx_substNumRaw_ne (by omega : xd ≠ xu),
      eq_substNumRaw, add_substNum, one_substNum, substNum_var_same,
      substNum_var_ne (by omega : M + 1 ≠ xu), substNum_var_ne (by omega : xd ≠ xu)]
    refine v0AlphaImpR ?_
    refine bExR' .zero rfl (gSubsetSeq (fun _ h => by cases h) (fun _ h => h)
      (v0AlphaArith0 (.lt .zero (.add .zero .one)) rfl fun ρ L => by
        dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))) ?_
    simp only [eq_substNumRaw, add_substNum, substNum_var_same, substNum_var_ne (by omega : M + 1 ≠ xd)]
    exact v0AlphaArith1 (.le (.var (M + 1)) .zero) (.eq (.add (.var (M + 1)) .zero) .zero)
      rfl rfl List.mem_cons_self fun ρ L h => by
        have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
        exact decide_eq_true (by omega)
  have hs : V0AlphaProof (φ :: Γw) [φ.substNumRaw xu (.add (.var xu) .one)] := by
    simp only [φ, imp_substNumRaw, le_substNumRaw, bEx_substNumRaw_ne (by omega : xd ≠ xu),
      eq_substNumRaw, add_substNum, one_substNum, substNum_var_same,
      substNum_var_ne (by omega : M + 1 ≠ xu), substNum_var_ne (by omega : xd ≠ xu)]
    refine v0AlphaImpR ?_
    have hCmp0 : V0AlphaProof [.le (.var (M + 1)) (.add (.var xu) .one)]
        [.or (.eq (.var (M + 1)) (.add (.var xu) .one)) (.le (.var (M + 1)) (.var xu))] :=
      v0AlphaOrOfList2 (v0AlphaArith [.le (.var (M + 1)) (.add (.var xu) .one)]
        [.eq (.var (M + 1)) (.add (.var xu) .one), .le (.var (M + 1)) (.var xu)]
        (fun _ h => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                       rcases h with rfl | rfl | rfl <;> rfl)
        fun ρ L hΓ => by
          have ha := of_decide_eq_true (hΓ _ List.mem_cons_self)
          dsimp only [satArithAtom, NumTerm.evalLen] at ha
          by_cases he : ρ (M + 1) = ρ xu + 1
          · exact ⟨_, List.mem_cons_self, by dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true he⟩
          · exact ⟨_, .tail _ List.mem_cons_self, by
              dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)
    refine v0AlphaCases (gSubsetSeq (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)
        (fun _ h => h) hCmp0) ?_ ?_
    · refine bExR' .zero rfl (gSubsetSeq (fun _ h => by cases h) (fun _ h => h)
        (v0AlphaArith0 (.lt .zero (.add (.add (.var xu) .one) .one)) rfl fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))) ?_
      simp only [eq_substNumRaw, add_substNum, one_substNum, substNum_var_same,
        substNum_var_ne (by omega : M + 1 ≠ xd), substNum_var_ne (by omega : xu ≠ xd)]
      exact v0AlphaArith1 (.eq (.var (M + 1)) (.add (.var xu) .one))
        (.eq (.add (.var (M + 1)) .zero) (.add (.var xu) .one)) rfl rfl List.mem_cons_self
        fun ρ L h => by
          have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
          exact decide_eq_true (by omega)
    · refine gCutSelf (.bEx xd (.add (.var xu) .one) (.eq (.add (.var (M + 1)) (.var xd)) (.var xu)))
        (v0AlphaMp (gAxIn φ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
          (gAxIn (.le (.var (M + 1)) (.var xu)) List.mem_cons_self List.mem_cons_self)) ?_
      refine bExL' (M + 4) (by
        have h1 : (SigmaB0Form.bEx xd (.add (.var xu) .one) (.eq (.add (.var (M + 1)) (.var xd)) (.var xu))).maxVar <
            M + 4 := by dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        have h2 : (SigmaB0Form.le (.var (M + 1)) (.var xu)).maxVar < M + 4 := by
          dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        have h3 : (SigmaB0Form.le (.var (M + 1)) (.add (.var xu) .one)).maxVar < M + 4 := by
          dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        have h4 : φ.maxVar < M + 4 := by dsimp [φ, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        have h5 : (SigmaB0Form.bEx xd (.add (.add (.var xu) .one) .one)
            (.eq (.add (.var (M + 1)) (.var xd)) (.add (.var xu) .one))).maxVar < M + 4 := by
          dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        iterate 4 rw [listMaxVar_cons]
        exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨h1, Nat.max_lt.mpr ⟨h2, Nat.max_lt.mpr ⟨h3,
          Nat.max_lt.mpr ⟨h4, Nat.lt_trans hΓw (by omega)⟩⟩⟩⟩,
          Nat.max_lt.mpr ⟨h5, by dsimp [listMaxVar]; omega⟩⟩) ?_
      simp only [eq_substNumRaw, add_substNum, substNum_var_same, substNum_var_ne (by omega : M + 1 ≠ xd),
        substNum_var_ne (by omega : xu ≠ xd)]
      refine bExR' (.add (.var (M + 4)) .one) rfl (v0AlphaArith1 (.lt (.var (M + 4)) (.add (.var xu) .one))
        (.lt (.add (.var (M + 4)) .one) (.add (.add (.var xu) .one) .one)) rfl rfl List.mem_cons_self
        fun ρ L h => by
          have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
          exact decide_eq_true (by omega)) ?_
      simp only [eq_substNumRaw, add_substNum, one_substNum, substNum_var_same,
        substNum_var_ne (by omega : M + 1 ≠ xd), substNum_var_ne (by omega : xu ≠ xd)]
      exact v0AlphaArith1 (.eq (.add (.var (M + 1)) (.var (M + 4))) (.var xu))
        (.eq (.add (.var (M + 1)) (.add (.var (M + 4)) .one)) (.add (.var xu) .one))
        rfl rfl (.tail _ List.mem_cons_self) fun ρ L h => by
          have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
          exact decide_eq_true (by omega)
  have hnb0 : modPNoBind xu .zero (toModP 2 φ) = true := by
    dsimp only [φ, SigmaB0Form.imp, toModP, modPNoBind, numTermHasVar]
    simp only [decide_eq_true (by omega : xd ≠ xu), Bool.not_false, Bool.and_true]
  have hnbs : modPNoBind xu (.add (.var xu) .one) (toModP 2 φ) = true := by
    dsimp only [φ, SigmaB0Form.imp, toModP, modPNoBind, numTermHasVar]
    simp only [decide_eq_true (by omega : xd ≠ xu), decide_eq_false (by omega : xu ≠ xd),
      Bool.not_false, Bool.and_true, Bool.or_false]
  have hnbt : modPNoBind xu (.var M) (toModP 2 φ) = true := by
    dsimp only [φ, SigmaB0Form.imp, toModP, modPNoBind, numTermHasVar]
    simp only [decide_eq_true (by omega : xd ≠ xu), decide_eq_false (by omega : M ≠ xd),
      Bool.not_false, Bool.and_true]
  have hi := v0AlphaInd xu (.var M) φ (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by omega))
    hnb0 hnbs hnbt h0 hs
  simp only [φ, imp_substNumRaw, le_substNumRaw, bEx_substNumRaw_ne (by omega : xd ≠ xu),
    eq_substNumRaw, add_substNum, one_substNum, substNum_var_same,
    substNum_var_ne (by omega : M + 1 ≠ xu), substNum_var_ne (by omega : xd ≠ xu)] at hi
  refine gCutSelf _ (v0AlphaMp hi hLeM) ?_
  refine bExL' (M + 5) (by
    have h1 : (SigmaB0Form.bEx xd (.add (.var M) .one)
        (.eq (.add (.var (M + 1)) (.var xd)) (.var M))).maxVar < M + 5 :=
      Nat.lt_succ_of_le (bEx_maxVar_le (N := M + 4) (by omega)
        (add_one_maxVar_le (N := M + 4) (by dsimp [NumTerm.maxVar]; omega))
        (eq_maxVar_le (N := M + 4) (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)))
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨h1, Nat.lt_trans hΓw (by omega)⟩, Nat.lt_trans hMΔ (by omega)⟩) ?_
  simp only [eq_substNumRaw, add_substNum, substNum_var_same, substNum_var_ne (by omega : M + 1 ≠ xd),
    substNum_var_ne (by omega : M ≠ xd)]
  let Γw' := SigmaB0Form.lt (.var (M + 5)) (.add (.var M) .one) ::
    .eq (.add (.var (M + 1)) (.var (M + 5))) (.var M) :: Γw
  have hLtS : V0AlphaProof Γw' [.lt (.var (M + 5)) (.add s .one)] :=
    v0AlphaCut2 (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (gSubsetSeq (fun _ h => .tail _ (.tail _ h)) (fun _ h => h) eS)
      (v0AlphaArith2 (.lt (.var (M + 5)) (.add (.var M) .one)) (.eq (.var M) s)
        (.lt (.var (M + 5)) (.add s .one)) rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
        fun ρ L ha hb => by
          have a := of_decide_eq_true ha; have b := of_decide_eq_true hb
          dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega))
  have hEqSum : V0AlphaProof Γw' [.eq (.add t (.var (M + 5))) s] :=
    v0AlphaCut3 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
      (gSubsetSeq (fun _ h => .tail _ (.tail _ h)) (fun _ h => h) eS)
      (gSubsetSeq (fun _ h => .tail _ (.tail _ h)) (fun _ h => h) eT)
      (v0AlphaArith3 (.eq (.add (.var (M + 1)) (.var (M + 5))) (.var M)) (.eq (.var M) s)
        (.eq (.var (M + 1)) t) (.eq (.add t (.var (M + 5))) s) rfl rfl rfl rfl
        List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
        fun ρ L ha hb hc => by
          have a := of_decide_eq_true ha; have b := of_decide_eq_true hb; have c := of_decide_eq_true hc
          dsimp only [satArithAtom, NumTerm.evalLen] at a b c ⊢; exact decide_eq_true (by omega))
  refine gCutSelf (.lt (.var (M + 5)) (.add s .one)) hLtS
    (gCutSelf (.eq (.add t (.var (M + 5))) s) (V0AlphaProof.weakL _ hEqSum) ?_)
  exact gSubsetSeq (fun _ h => by
    rcases List.mem_cons.mp h with rfl | h1
    · exact .tail _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h2)))))) (fun _ h => h)
    (hGoal (M + 5) (by omega))

private def v0AlphaDiffWitAbove {Γ Δ : List SigmaB0Form} (minVar : Nat) (s t : NumTerm)
    (hle : V0AlphaProof Γ [.le t s])
    (hGoal : ∀ d : Nat, max (max (listMaxVar Γ) (listMaxVar Δ)) (max minVar (max s.maxVar t.maxVar)) < d →
      V0AlphaProof (.lt (.var d) (.add s .one) :: .eq (.add t (.var d)) s :: Γ) Δ) :
    V0AlphaProof Γ Δ := by
  let sent : SigmaB0Form := .lt (.var minVar) .zero
  refine V0AlphaProof.cut sent ?_
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => by cases h)
      (.ofV0 (.basicLtZero (.var minVar))))
  refine v0AlphaDiffWit s t hle fun d hd => ?_
  have hsMV : sent.maxVar = minVar := by dsimp only [sent, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  rw [listMaxVar_cons, hsMV] at hd
  exact V0AlphaProof.weakR sent (hGoal d (by omega))

private def v0AlphaZeroLtBot {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ [.lt .zero .zero]) :
    V0AlphaProof Γ Δ :=
  gSubsetSeq (fun _ h => h) (fun _ h => by cases h)
    (V0AlphaProof.cut (.lt .zero .zero) h
      (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => by cases h)
        (.ofV0 (.basicLtZero .zero))))

private def seqAdjCases {Γ Δ : List SigmaB0Form} (x₁ y₁ x₂ y₂ : NumTerm)
    (hAdj : V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ y₂])
    (hEast : V0AlphaProof (.eq (.add x₁ .one) x₂ :: .eq y₁ y₂ :: Γ) Δ)
    (hWest : V0AlphaProof (.eq (.add x₂ .one) x₁ :: .eq y₁ y₂ :: Γ) Δ)
    (hNorth : V0AlphaProof (.eq x₁ x₂ :: .eq (.add y₁ .one) y₂ :: Γ) Δ)
    (hSouth : V0AlphaProof (.eq x₁ x₂ :: .eq (.add y₂ .one) y₁ :: Γ) Δ) : V0AlphaProof Γ Δ := by
  let splitAnd (a b : SigmaB0Form) (k : V0AlphaProof (a :: b :: Γ) Δ) :
      V0AlphaProof (.and a b :: Γ) Δ :=
    V0AlphaProof.contrL (.and a b) (V0AlphaProof.andL₁ a b (V0AlphaProof.exchL (Γ₁ := []) (.and a b) a
      (V0AlphaProof.andL₂ a b (V0AlphaProof.exchL (Γ₁ := []) a b k))))
  refine gCutSelf (seqAdjTerms x₁ y₁ x₂ y₂) hAdj ?_
  refine V0AlphaProof.orL _ _ (splitAnd _ _ hEast) (V0AlphaProof.orL _ _ (splitAnd _ _ hWest)
    (V0AlphaProof.orL _ _ (splitAnd _ _ hNorth) (splitAnd _ _ hSouth)))

private def seqAdjSymm {Γ : List SigmaB0Form} (x₁ y₁ x₂ y₂ : NumTerm)
    (hAdj : V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ y₂]) : V0AlphaProof Γ [seqAdjTerms x₂ y₂ x₁ y₁] := by
  let mkEq (a b c d : SigmaB0Form)
      (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
      (hc : c.isArithAtom = true) (hd : d.isArithAtom = true)
      (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true →
        satArithAtom ρ L c = true ∧ satArithAtom ρ L d = true) :
      V0AlphaProof (a :: b :: Γ) [.and c d] :=
    V0AlphaProof.andR c d
      (v0AlphaArith2 a b c ha hb hc List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v => (hv ρ L u v).1)
      (v0AlphaArith2 a b d ha hb hd List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v => (hv ρ L u v).2)
  refine seqAdjCases x₁ y₁ x₂ y₂ hAdj ?_ ?_ ?_ ?_
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₁ _ _ (mkEq _ _ (.eq (.add x₁ .one) x₂) (.eq y₂ y₁)
      rfl rfl rfl rfl fun ρ L u v => ⟨u, by
        have a := of_decide_eq_true v; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
        exact decide_eq_true (by omega)⟩))
  · refine V0AlphaProof.orR₁ _ _ (mkEq _ _ (.eq (.add x₂ .one) x₁) (.eq y₂ y₁) rfl rfl rfl rfl fun ρ L u v =>
      ⟨u, by have a := of_decide_eq_true v; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
             exact decide_eq_true (by omega)⟩)
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (mkEq _ _ (.eq x₂ x₁)
      (.eq (.add y₁ .one) y₂) rfl rfl rfl rfl fun ρ L u v => ⟨by
        have a := of_decide_eq_true u; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
        exact decide_eq_true (by omega), v⟩)))
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₁ _ _ (mkEq _ _ (.eq x₂ x₁)
      (.eq (.add y₂ .one) y₁) rfl rfl rfl rfl fun ρ L u v => ⟨by
        have a := of_decide_eq_true u; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
        exact decide_eq_true (by omega), v⟩)))

private def seqAdjStepBounds {Γ : List SigmaB0Form} (isY : Bool) (x₁ y₁ x₂ y₂ : NumTerm)
    (hAdj : V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ y₂]) :
    V0AlphaProof Γ [.le (if isY then y₁ else x₁) (.add (if isY then y₂ else x₂) .one)] ×
    V0AlphaProof Γ [.le (if isY then y₂ else x₂) (.add (if isY then y₁ else x₁) .one)] := by
  let c1 := if isY then y₁ else x₁; let c2 := if isY then y₂ else x₂
  let mk (goal : SigmaB0Form) (hg : goal.isArithAtom = true)
      (hv : ∀ ρ L : Nat → Nat,
        (satArithAtom ρ L (.eq (.add x₁ .one) x₂) = true ∧ satArithAtom ρ L (.eq y₁ y₂) = true →
          satArithAtom ρ L goal = true) ∧
        (satArithAtom ρ L (.eq (.add x₂ .one) x₁) = true ∧ satArithAtom ρ L (.eq y₁ y₂) = true →
          satArithAtom ρ L goal = true) ∧
        (satArithAtom ρ L (.eq x₁ x₂) = true ∧ satArithAtom ρ L (.eq (.add y₁ .one) y₂) = true →
          satArithAtom ρ L goal = true) ∧
        (satArithAtom ρ L (.eq x₁ x₂) = true ∧ satArithAtom ρ L (.eq (.add y₂ .one) y₁) = true →
          satArithAtom ρ L goal = true)) : V0AlphaProof Γ [goal] :=
    seqAdjCases x₁ y₁ x₂ y₂ hAdj
      (v0AlphaArith2 _ _ goal rfl rfl hg List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v =>
        (hv ρ L).1 ⟨u, v⟩)
      (v0AlphaArith2 _ _ goal rfl rfl hg List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v =>
        (hv ρ L).2.1 ⟨u, v⟩)
      (v0AlphaArith2 _ _ goal rfl rfl hg List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v =>
        (hv ρ L).2.2.1 ⟨u, v⟩)
      (v0AlphaArith2 _ _ goal rfl rfl hg List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v =>
        (hv ρ L).2.2.2 ⟨u, v⟩)
  refine ⟨mk (.le c1 (.add c2 .one)) rfl ?_, mk (.le c2 (.add c1 .one)) rfl ?_⟩
  all_goals
    intro ρ L
    cases isY <;> dsimp only [c1, c2] <;>
      simp only [↓reduceIte, Bool.false_eq_true, satArithAtom, NumTerm.evalLen] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact fun ⟨a, b⟩ => by
        have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; exact decide_eq_true (by omega)

/-- Uniform abstract path specification in `V0AlphaProof` generalizing both concrete
`SeqSpec` curves/paths and syntactic derived paths (`rev`, `flipY`, `rot`, `merge`). -/
structure PathSpec (Γ : List SigmaB0Form) where
  -- Predicate asserting vertex index `k` of the path lies at grid coordinate `(x, y)`.
  ptAt : NumTerm → NumTerm → NumTerm → SigmaB0Form
  -- Grid side length `n`.
  n : NumTerm
  -- Number of vertices `tLen` along the path.
  tLen : NumTerm
  -- Strict upper bound exceeding `n.maxVar`, `tLen.maxVar`, and all internal binders of `ptAt`.
  bHi : Nat
  -- Predicate identifying variables bound internally inside `ptAt` (always `< bHi`).
  bindsVar : Nat → Bool
  -- All internal binders of `ptAt` lie strictly below `bHi`.
  bindsLt : ∀ v, bHi ≤ v → bindsVar v = false
  -- Variable bound for grid size `n`.
  hn : n.maxVar < bHi
  -- Variable bound for sequence length `tLen`.
  ht : tLen.maxVar < bHi
  -- Maximum variable index bound preserved across all applications of `ptAt`.
  ptMaxVar : ∀ {N : Nat} {k x y : NumTerm}, bHi ≤ N →
    k.maxVar < N → x.maxVar < N → y.maxVar < N → (ptAt k x y).maxVar < N
  -- Capture-freedom for any variable `v ≥ bHi` and binder-avoiding term `s`.
  ptNoBind : ∀ (v : Nat) (s k x y : NumTerm), bHi ≤ v → termAvoids bindsVar s = true →
    modPNoBind v s (toModP 2 (ptAt k x y)) = true
  -- Variable `v ≥ bHi` is never bound inside `ptAt`.
  ptNotBound : ∀ (v : Nat) (k x y : NumTerm), bHi ≤ v → notBoundModP v (toModP 2 (ptAt k x y)) = true
  -- Raw substitution into `ptAt` distributes over `k, x, y` for `v ≥ bHi`.
  ptSubstRaw : ∀ (v : Nat) (s k x y : NumTerm), bHi ≤ v →
    (ptAt k x y).substNumRaw v s = ptAt (k.substNum v s) (x.substNum v s) (y.substNum v s)
  -- Coordinate congruence for `ptAt`.
  ptCong : ∀ {Γ' : List SigmaB0Form} (k₁ x₁ y₁ k₂ x₂ y₂ : NumTerm),
    termAvoids bindsVar k₁ = true → termAvoids bindsVar x₁ = true → termAvoids bindsVar y₁ = true →
    termAvoids bindsVar k₂ = true → termAvoids bindsVar x₂ = true → termAvoids bindsVar y₂ = true →
    V0AlphaProof Γ' [.eq k₁ k₂] → V0AlphaProof Γ' [.eq x₁ x₂] → V0AlphaProof Γ' [.eq y₁ y₂] →
    V0AlphaProof Γ' [ptAt k₁ x₁ y₁] → V0AlphaProof Γ' [ptAt k₂ x₂ y₂]
  -- Extracts `x ≤ n` and `y ≤ n` from `ptAt`.
  ptBounds : ∀ {Γ' : List SigmaB0Form} {k x y : NumTerm},
    termAvoids bindsVar k = true → termAvoids bindsVar x = true → termAvoids bindsVar y = true →
    V0AlphaProof Γ' [ptAt k x y] → V0AlphaProof Γ' [.le x n] × V0AlphaProof Γ' [.le y n]
  -- Positivity `0 < tLen`.
  hPos : V0AlphaProof Γ [.lt .zero tLen]
  -- Unpacks fresh coordinates `(vx, vy)` for any index `k < tLen`.
  elimPt : ∀ {Γ' Δ : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k : NumTerm),
    termAvoids bindsVar k = true → V0AlphaProof Γ' [.lt k tLen] →
    (∀ (vx vy : Nat), max (max (listMaxVar Γ') (listMaxVar Δ)) (max bHi k.maxVar) < vx → vx < vy →
      V0AlphaProof (ptAt k (.var vx) (.var vy) :: Γ') Δ) → V0AlphaProof Γ' Δ
  -- Uniqueness of `(x, y)` at any `k < tLen`.
  uniqPt : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k x₁ y₁ x₂ y₂ : NumTerm),
    termAvoids bindsVar k = true → termAvoids bindsVar x₁ = true → termAvoids bindsVar y₁ = true →
    termAvoids bindsVar x₂ = true → termAvoids bindsVar y₂ = true → V0AlphaProof Γ' [.lt k tLen] →
    V0AlphaProof Γ' [ptAt k x₁ y₁] → V0AlphaProof Γ' [ptAt k x₂ y₂] →
    V0AlphaProof Γ' [.eq x₁ x₂] × V0AlphaProof Γ' [.eq y₁ y₂]
  -- Distinct path indices `i ≠ j < tLen` cannot share grid coordinates.
  distinctPt : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (i j x y : NumTerm),
    termAvoids bindsVar i = true → termAvoids bindsVar j = true →
    termAvoids bindsVar x = true → termAvoids bindsVar y = true →
    V0AlphaProof Γ' [.lt i tLen] → V0AlphaProof Γ' [.lt j tLen] → V0AlphaProof Γ' [.neg (.eq i j)] →
    V0AlphaProof Γ' [ptAt i x y] → V0AlphaProof Γ' [.neg (ptAt j x y)]
  -- Adjacent indices `k + 1 = k'` (`< tLen`) produce adjacent grid coordinates.
  stepAdj : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k k' x₁ y₁ x₂ y₂ : NumTerm),
    termAvoids bindsVar k = true → termAvoids bindsVar k' = true →
    termAvoids bindsVar x₁ = true → termAvoids bindsVar y₁ = true →
    termAvoids bindsVar x₂ = true → termAvoids bindsVar y₂ = true →
    V0AlphaProof Γ' [.lt k tLen] → V0AlphaProof Γ' [.lt k' tLen] → V0AlphaProof Γ' [.eq (.add k .one) k'] →
    V0AlphaProof Γ' [ptAt k x₁ y₁] → V0AlphaProof Γ' [ptAt k' x₂ y₂] →
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₂ y₂]

/-- Closed discrete simple grid curve extending `PathSpec` with `4 ≤ tLen` and cyclic wrap-around
adjacency from `tLen - 1` to `0`. -/
structure ClosedPathSpec (Γ : List SigmaB0Form) extends PathSpec Γ where
  -- Minimum cycle length `4 ≤ tLen`.
  hGe4 : V0AlphaProof Γ [.le (numConst 4) tLen]
  -- Wrap-around Manhattan adjacency from `k` (`k + 1 = tLen`) to `0`.
  wrapAdj : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k x₁ y₁ x₀ y₀ : NumTerm),
    termAvoids bindsVar k = true → termAvoids bindsVar x₁ = true → termAvoids bindsVar y₁ = true →
    termAvoids bindsVar x₀ = true → termAvoids bindsVar y₀ = true →
    V0AlphaProof Γ' [.lt k tLen] → V0AlphaProof Γ' [.eq (.add k .one) tLen] →
    V0AlphaProof Γ' [ptAt k x₁ y₁] → V0AlphaProof Γ' [ptAt .zero x₀ y₀] →
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₀ y₀]

private def pathElimPtAbove {Γ Γ' Δ : List SigmaB0Form} (P : PathSpec Γ)
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (minVar : Nat) (k : NumTerm)
    (hkA : termAvoids P.bindsVar k = true) (hk : V0AlphaProof Γ' [.lt k P.tLen])
    (hGoal : ∀ (vx vy : Nat),
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max (max P.bHi minVar) k.maxVar) < vx → vx < vy →
      V0AlphaProof (P.ptAt k (.var vx) (.var vy) :: Γ') Δ) :
    V0AlphaProof Γ' Δ := by
  let sent : SigmaB0Form := .lt (.var minVar) .zero
  refine V0AlphaProof.cut sent ?_
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => by cases h)
      (.ofV0 (.basicLtZero (.var minVar))))
  refine P.elimPt sub k hkA hk fun vx vy hv hlt => ?_
  have hsMV : sent.maxVar = minVar := by dsimp only [sent, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  rw [listMaxVar_cons, hsMV] at hv
  exact V0AlphaProof.weakR sent (hGoal vx vy (by omega) hlt)

/-- Weakens a `PathSpec Γ` to a larger context `Γ'`. -/
def PathSpec.weaken {Γ Γ' : List SigmaB0Form} (P : PathSpec Γ) (sub : ∀ γ ∈ Γ, γ ∈ Γ') : PathSpec Γ' :=
  { P with
    hPos := gSubsetSeq sub (fun _ h => h) P.hPos
    elimPt := @fun _ _ s' => P.elimPt (fun γ h => s' γ (sub γ h))
    uniqPt := @fun _ s' => P.uniqPt (fun γ h => s' γ (sub γ h))
    distinctPt := @fun _ s' => P.distinctPt (fun γ h => s' γ (sub γ h))
    stepAdj := @fun _ s' => P.stepAdj (fun γ h => s' γ (sub γ h)) }

/-- Weakens a `ClosedPathSpec Γ` to a larger context `Γ'`. -/
def ClosedPathSpec.weaken {Γ Γ' : List SigmaB0Form} (P : ClosedPathSpec Γ)
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') : ClosedPathSpec Γ' :=
  { P.toPathSpec.weaken sub with
    hGe4 := gSubsetSeq sub (fun _ h => h) P.hGe4
    wrapAdj := @fun _ s' => P.wrapAdj (fun γ h => s' γ (sub γ h)) }

/-- Lifts any concrete `SeqSpec Γ` (`S.n.maxVar < bHi`, `S.tSeq.maxVar < bHi`) into a `PathSpec Γ`. -/
def PathSpec.ofSeqSpec {Γ : List SigmaB0Form} (S : SeqSpec Γ) (bHi : Nat)
    (hn : S.n.maxVar < bHi) (ht : S.tSeq.maxVar < bHi) : PathSpec Γ :=
  { ptAt := seqPtAt S.c S.n, n := S.n, tLen := S.tSeq, bHi := bHi
    bindsVar := fun _ => false, bindsLt := fun _ _ => rfl, hn := hn, ht := ht
    ptMaxVar := fun hN hk hx hy => Nat.lt_of_le_of_lt (seqPtAt_maxVar_le S.c S.n _ _ _)
      (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le hn hN, hk⟩, Nat.max_lt.mpr ⟨hx, hy⟩⟩)
    ptNoBind := fun v s k x y _ _ => modPNoBind_qfree v s _ (seqPtAt_isQFree _ _ _ _ _)
    ptNotBound := fun v k x y _ => by simp only [seqPtAt, toModP, notBoundModP, Bool.and_true]
    ptSubstRaw := fun v s k x y hv => by
      rw [seqPtAt_substNumRaw, subst_var_lt (Nat.lt_of_lt_of_le hn hv)]
    ptCong := fun k₁ x₁ y₁ k₂ x₂ y₂ _ _ _ _ _ _ => seqPtAtCong S.c S.n k₁ x₁ y₁ k₂ x₂ y₂
    ptBounds := fun _ _ _ hp => ⟨v0AlphaAndE₁ hp, v0AlphaAndE₁ (v0AlphaAndE₂ hp)⟩
    hPos := S.hPos
    elimPt := @fun _ _ s' k _ hk hg =>
      gCutSelf (.eq (.var bHi) (.var bHi)) (v0AlphaEqRefl (.var bHi))
        (S.elimPt (fun γ h => .tail _ (s' γ h)) k (V0AlphaProof.weakL _ hk) fun vx vy hv hlt =>
          gSubsetSeq (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h1; · exact List.mem_cons_self
            exact .tail _ (.tail _ h1)) (fun _ h => h)
            (hg vx vy (by
              have h1 := hv
              rw [listMaxVar_cons] at h1
              dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h1
              omega) hlt))
    uniqPt := @fun _ s' k x₁ y₁ x₂ y₂ _ _ _ _ _ => S.uniqPt s' k x₁ y₁ x₂ y₂
    distinctPt := @fun _ s' i j x y _ _ _ _ => S.distinctPt s' i j x y
    stepAdj := @fun _ s' k k' x₁ y₁ x₂ y₂ _ _ _ _ _ _ => S.stepAdj s' k k' x₁ y₁ x₂ y₂ }

/-- Constructs a `ClosedPathSpec Γ` directly from `isSeqCurveBForm n tB`. -/
def ClosedPathSpec.ofIsSeqCurveB {Γ : List SigmaB0Form} (n tB : NumTerm)
    (hn : n.maxVar < 8) (ht : tB.maxVar < 8) (hCurve : V0AlphaProof Γ [isSeqCurveBForm n tB]) :
    ClosedPathSpec Γ :=
  { toPathSpec := PathSpec.ofSeqSpec (seqSpecOfIsSeqCurveB n tB hn ht hCurve) 13
      (Nat.lt_trans hn (by omega)) (Nat.lt_trans ht (by omega))
    hGe4 := v0AlphaAndE₁ hCurve
    wrapAdj := @fun _ sub k x₁ y₁ x₀ y₀ _ _ _ _ _ hk hLast hPk hP0 =>
      seqCurveBWrapEdge n tB hn ht (gSubsetSeq sub (fun _ h => h) hCurve) k x₁ y₁ x₀ y₀ hk hLast hPk hP0 }

private def pathUnpackAnd {Γ' Δ : List SigmaB0Form} (fv bLo : Nat) (bnd : NumTerm)
    (body : SigmaB0Form) (condM ptM : Nat → SigmaB0Form) (hP : V0AlphaProof Γ' [.bEx fv bnd body])
    (hSub : ∀ j : Nat, body.substNumRaw fv (.var j) = .and (condM j) (ptM j))
    (hGoal : ∀ j : Nat, max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) bLo) < j →
      V0AlphaProof (.lt (.var j) bnd :: condM j :: ptM j :: Γ') Δ) : V0AlphaProof Γ' Δ := by
  let M0 := max (max (listMaxVar Γ') (listMaxVar Δ))
    (max (fv + 1) (max bLo (SigmaB0Form.bEx fv bnd body).maxVar)) + 1
  rcases (⟨M0, rfl⟩ : Σ' M : Nat, M = M0) with ⟨M, hMeq⟩
  have hBound : max (max (SigmaB0Form.bEx fv bnd body).maxVar (listMaxVar Γ')) (listMaxVar Δ) < M := by
    rw [hMeq]; dsimp only [M0]; omega
  refine gCutSelf (.bEx fv bnd body) hP (bExL' M hBound ?_)
  rw [hSub M]
  have hAnd : V0AlphaProof (.lt (.var M) bnd :: (condM M).and (ptM M) :: Γ') [(condM M).and (ptM M)] :=
    gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self
  have hE := v0AlphaAndE₁ hAnd
  have hA := v0AlphaAndE₂ hAnd
  refine gCutSelf (condM M) hE (gCutSelf (ptM M) (V0AlphaProof.weakL _ hA) ?_)
  exact gSubsetSeq (fun _ h => by
    rcases List.mem_cons.mp h with rfl | h1; · exact .tail _ (.tail _ List.mem_cons_self)
    rcases List.mem_cons.mp h1 with rfl | h2; · exact .tail _ List.mem_cons_self
    rcases List.mem_cons.mp h2 with rfl | h3; · exact List.mem_cons_self
    exact memTail4 h3) (fun _ h => h)
    (hGoal M (by rw [hMeq]; dsimp only [M0]; omega))

private def pathExtBinds (b : Nat → Bool) (fv v : Nat) : Bool := (v == fv) || b v

private theorem pathExtBinds_self (b : Nat → Bool) (fv : Nat) : pathExtBinds b fv fv = true := by
  simp [pathExtBinds]

private theorem pathExtBinds_tail {b : Nat → Bool} {fv : Nat} {t : NumTerm}
    (h : termAvoids (pathExtBinds b fv) t = true) : termAvoids b t = true :=
  termAvoids_tail (fun _ h1 => by simp [pathExtBinds, h1]) _ h

private def pathRevPt {Γ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (k x y : NumTerm) : SigmaB0Form :=
  .bEx fv P.tLen (.and (.eq (.add (.add k (.var fv)) .one) P.tLen) (P.ptAt (.var fv) x y))

private def pathRevUnp {Γ Γ' Δ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv)
    (k x y : NumTerm) (hk : termAvoids (pathExtBinds P.bindsVar fv) k = true)
    (hx : termAvoids (pathExtBinds P.bindsVar fv) x = true)
    (hy : termAvoids (pathExtBinds P.bindsVar fv) y = true) (hP : V0AlphaProof Γ' [pathRevPt P fv k x y])
    (hG : ∀ j : Nat,
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) (max k.maxVar (max x.maxVar y.maxVar))) < j →
      V0AlphaProof (.lt (.var j) P.tLen :: .eq (.add (.add k (.var j)) .one) P.tLen ::
        P.ptAt (.var j) x y :: Γ') Δ) : V0AlphaProof Γ' Δ :=
  pathUnpackAnd fv (max k.maxVar (max x.maxVar y.maxVar)) P.tLen _
    (fun j => .eq (.add (.add k (.var j)) .one) P.tLen) (fun j => P.ptAt (.var j) x y) hP
    (fun j => by
      have hBfv := pathExtBinds_self P.bindsVar fv
      simp only [and_substNumRaw, eq_substNumRaw, add_substNum, one_substNum,
        substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv k hk),
        subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv), substNum_var_same,
        P.ptSubstRaw fv (.var j) (.var fv) x y hfv,
        substNum_of_hasVar_false x (hasVar_false_of_termAvoids hBfv x hx),
        substNum_of_hasVar_false y (hasVar_false_of_termAvoids hBfv y hy)]) hG

/-- Reverses vertex order `k ↦ (tLen - 1) - k` on a `PathSpec Γ`, using `fv` (`P.bHi ≤ fv`)
as internal quantifier variable. -/
def PathSpec.rev {Γ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv) : PathSpec Γ :=
  let binds' := pathExtBinds P.bindsVar fv
  let ptRev := pathRevPt P fv
  have hBfv' := pathExtBinds_self P.bindsVar fv
  have ptMV : ∀ {N : Nat} {k x y : NumTerm}, fv + 1 ≤ N → k.maxVar < N → x.maxVar < N → y.maxVar < N →
      (ptRev k x y).maxVar < N := @fun N _k _x _y hN hk hx hy => by
    dsimp only [ptRev, pathRevPt]
    have hP := P.ptMaxVar (N := N) (k := .var fv) (x := _x) (y := _y)
      (by omega : P.bHi ≤ N) (by dsimp [NumTerm.maxVar]; omega) hx hy
    have ht : P.tLen.maxVar < N := Nat.lt_of_lt_of_le P.ht (by omega)
    exact Nat.lt_of_le_of_lt (bEx_maxVar_le (N := N - 1) (by omega) (Nat.le_sub_one_of_lt ht)
      (and_maxVar_le (eq_maxVar_le (add_one_maxVar_le (N := N - 1) (Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hk,
        by dsimp [NumTerm.maxVar]; omega⟩)) (Nat.le_sub_one_of_lt ht)) (Nat.le_sub_one_of_lt hP))) (by omega)
  have ptNB : ∀ (v : Nat) (s k x y : NumTerm), fv + 1 ≤ v → termAvoids binds' s = true →
      modPNoBind v s (toModP 2 (ptRev k x y)) = true := fun v s k x y hv hs => by
    have hns : numTermHasVar fv s = false := hasVar_false_of_termAvoids hBfv' s hs
    have hPs := P.ptNoBind v s (.var fv) x y (by omega) (pathExtBinds_tail hs)
    simpa [ptRev, pathRevPt, toModP, modPNoBind, decide_eq_true (by omega : fv ≠ v), hns] using hPs
  have ptNbd : ∀ (v : Nat) (k x y : NumTerm), fv + 1 ≤ v →
      notBoundModP v (toModP 2 (ptRev k x y)) = true := fun v k x y hv => by
    simpa [ptRev, pathRevPt, toModP, notBoundModP, decide_eq_true (by omega : fv ≠ v)] using
      P.ptNotBound v (.var fv) x y (by omega)
  have ptSR : ∀ (v : Nat) (s k x y : NumTerm), fv + 1 ≤ v →
      (ptRev k x y).substNumRaw v s = ptRev (k.substNum v s) (x.substNum v s) (y.substNum v s) := fun v s k x y hv => by
    have htlt : P.tLen.maxVar < v := Nat.lt_of_lt_of_le P.ht (by omega)
    dsimp only [ptRev, pathRevPt]
    rw [bEx_substNumRaw_ne (by omega : fv ≠ v), subst_var_lt htlt, and_substNumRaw, eq_substNumRaw, add_substNum,
      add_substNum, one_substNum, substNum_var_ne (by omega : fv ≠ v), subst_var_lt htlt,
      P.ptSubstRaw v s (.var fv) x y (by omega), substNum_var_ne (by omega : fv ≠ v)]
  let unp {Γ' Δ : List SigmaB0Form} := @pathRevUnp Γ Γ' Δ P fv hfv
  { ptAt := pathRevPt P fv, n := P.n, tLen := P.tLen, bHi := fv + 1
    bindsVar := pathExtBinds P.bindsVar fv, bindsLt := bindsConsLt P.bindsLt hfv
    hn := Nat.lt_of_lt_of_le P.hn (by omega), ht := Nat.lt_of_lt_of_le P.ht (by omega)
    ptMaxVar := ptMV, ptNoBind := ptNB, ptNotBound := ptNbd, ptSubstRaw := ptSR
    ptCong := fun {Γ'} k₁ x₁ y₁ k₂ x₂ y₂ hk₁ hx₁ hy₁ hk₂ hx₂ hy₂ hk hx hy hP => by
      refine unp k₁ x₁ y₁ hk₁ hx₁ hy₁ hP fun j _hj => ?_
      have hnb := by
        simpa [toModP, modPNoBind] using
          P.ptNoBind fv (.var j) (.var fv) x₂ y₂ hfv (bindsLt_var_avoids P.bindsLt (by omega))
      refine bExR' (.var j) hnb (gAxIn (.lt (.var j) P.tLen) List.mem_cons_self List.mem_cons_self) ?_
      simp only [and_substNumRaw, eq_substNumRaw, add_substNum, one_substNum,
        substNum_of_hasVar_false k₂ (hasVar_false_of_termAvoids hBfv' k₂ hk₂),
        subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv), substNum_var_same,
        P.ptSubstRaw fv (.var j) (.var fv) x₂ y₂ hfv,
        substNum_of_hasVar_false x₂ (hasVar_false_of_termAvoids hBfv' x₂ hx₂),
        substNum_of_hasVar_false y₂ (hasVar_false_of_termAvoids hBfv' y₂ hy₂)]
      refine V0AlphaProof.andR _ _ ?_ ?_
      · exact v0AlphaCut2 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self) (gWeak3 _ _ _ hk)
          (v0AlphaArith2 (.eq (.add (.add k₁ (.var j)) .one) P.tLen) (.eq k₁ k₂)
            (.eq (.add (.add k₂ (.var j)) .one) P.tLen) rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
            fun ρ L u v => by
              have a := of_decide_eq_true u; have b := of_decide_eq_true v
              dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega))
      · exact P.ptCong (.var j) x₁ y₁ (.var j) x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
          (pathExtBinds_tail hx₁) (pathExtBinds_tail hy₁) (bindsLt_var_avoids P.bindsLt (by omega))
          (pathExtBinds_tail hx₂) (pathExtBinds_tail hy₂)
          (v0AlphaEqRefl _) (gWeak3 _ _ _ hx) (gWeak3 _ _ _ hy)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    ptBounds := fun {Γ' k x y} hk hx hy hP => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.le (if isY then y else x) P.n] := by
        refine unp k x y hk hx hy hP fun _j _hj => ?_
        cases isY
        · exact (P.ptBounds (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx)
            (pathExtBinds_tail hy) (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).1
        · exact (P.ptBounds (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx)
            (pathExtBinds_tail hy) (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).2
      exact ⟨mk false, mk true⟩
    hPos := P.hPos
    elimPt := @fun Γ' Δ sub k hkA hk hGoal => by
      have hLe : V0AlphaProof Γ' [.le (.add k .one) P.tLen] :=
        v0AlphaCut1 hk (v0AlphaArith1 (.lt k P.tLen) (.le (.add k .one) P.tLen) rfl rfl List.mem_cons_self
          fun ρ L h => by
            have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
            exact decide_eq_true (by omega))
      refine v0AlphaDiffWitAbove (fv + 1) P.tLen (.add k .one) hLe fun j _hj => ?_
      refine pathElimPtAbove P (fun γ h => .tail _ (.tail _ (sub γ h))) (max (fv + 1) k.maxVar) (.var j)
        (bindsLt_var_avoids P.bindsLt (by omega))
        (v0AlphaArith1 (.eq (.add (.add k .one) (.var j)) P.tLen) (.lt (.var j) P.tLen) rfl rfl
          (.tail _ List.mem_cons_self) fun ρ L h => by
            have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
            exact decide_eq_true (by omega))
        fun vx vy hv hlt => ?_
      iterate 2 rw [listMaxVar_cons] at hv
      refine gCutSelf (ptRev k (.var vx) (.var vy)) ?_ ?_
      · have hnb : modPNoBind fv (.var j) (toModP 2 (.and (.eq (.add (.add k (.var fv)) .one) P.tLen)
            (P.ptAt (.var fv) (.var vx) (.var vy)))) = true := by
          simpa [toModP, modPNoBind] using
            P.ptNoBind fv (.var j) (.var fv) (.var vx) (.var vy) hfv (bindsLt_var_avoids P.bindsLt (by omega))
        refine bExR' (.var j) hnb
          (v0AlphaArith1 (.eq (.add (.add k .one) (.var j)) P.tLen) (.lt (.var j) P.tLen) rfl rfl
            (.tail _ (.tail _ List.mem_cons_self)) fun ρ L h => by
              have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
              exact decide_eq_true (by omega)) ?_
        simp only [and_substNumRaw, eq_substNumRaw, add_substNum, one_substNum,
          substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv' k hkA),
          subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv), substNum_var_same,
          P.ptSubstRaw fv (.var j) (.var fv) (.var vx) (.var vy) hfv,
          substNum_var_ne (by omega : vx ≠ fv), substNum_var_ne (by omega : vy ≠ fv)]
        refine V0AlphaProof.andR _ _ ?_ (gAxIn _ List.mem_cons_self List.mem_cons_self)
        exact v0AlphaArith1 (.eq (.add (.add k .one) (.var j)) P.tLen)
          (.eq (.add (.add k (.var j)) .one) P.tLen) rfl rfl
          (.tail _ (.tail _ List.mem_cons_self)) fun ρ L h => by
            have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
            exact decide_eq_true (by omega)
      · exact gSubsetSeq (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1; · exact List.mem_cons_self
          exact memTail4 h1) (fun _ h => h) (hGoal vx vy (by omega) hlt)
    uniqPt := @fun Γ' sub k x₁ y₁ x₂ y₂ hkA hx₁A hy₁A hx₂A hy₂A hk hP1 hP2 => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.eq (if isY then y₁ else x₁) (if isY then y₂ else x₂)] := by
        refine unp k x₁ y₁ hkA hx₁A hy₁A hP1 fun j₁ _hj₁ => ?_
        refine unp k x₂ y₂ hkA hx₂A hy₂A (gWeak3 _ _ _ hP2) fun j₂ _hj₂ => ?_
        let Γu := SigmaB0Form.lt (.var j₂) P.tLen :: .eq (.add (.add k (.var j₂)) .one) P.tLen ::
          P.ptAt (.var j₂) x₂ y₂ :: .lt (.var j₁) P.tLen ::
          .eq (.add (.add k (.var j₁)) .one) P.tLen :: P.ptAt (.var j₁) x₁ y₁ :: Γ'
        have ⟨ux, uy⟩ := @P.uniqPt Γu (fun γ h => memTail6 (sub γ h))
          (.var j₁) x₁ y₁ x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx₁A)
          (pathExtBinds_tail hy₁A) (pathExtBinds_tail hx₂A) (pathExtBinds_tail hy₂A)
          (gAxIn (.lt (.var j₁) P.tLen) (memTail3 List.mem_cons_self) List.mem_cons_self)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
          (P.ptCong (.var j₂) x₂ y₂ (.var j₁) x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
            (pathExtBinds_tail hx₂A) (pathExtBinds_tail hy₂A) (bindsLt_var_avoids P.bindsLt (by omega))
            (pathExtBinds_tail hx₂A) (pathExtBinds_tail hy₂A)
            (v0AlphaArith2 (.eq (.add (.add k (.var j₁)) .one) P.tLen)
              (.eq (.add (.add k (.var j₂)) .one) P.tLen) (.eq (.var j₂) (.var j₁)) rfl rfl rfl
              (memTail4 List.mem_cons_self) (.tail _ List.mem_cons_self) fun ρ L u v => by
                have a := of_decide_eq_true u; have b := of_decide_eq_true v
                dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega))
            (v0AlphaEqRefl _) (v0AlphaEqRefl _)
            (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self))
        cases isY
        · exact ux
        · exact uy
      exact ⟨mk false, mk true⟩
    distinctPt := @fun Γ' sub i j x y hiA hjA hxA hyA hi hj hNe hPi => by
      refine V0AlphaProof.negR _ ?_
      refine unp i x y hiA hxA hyA (V0AlphaProof.weakL _ hPi) fun j₁ _hj₁ => ?_
      refine unp j x y hjA hxA hyA (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self) fun j₂ _hj₂ => ?_
      refine v0AlphaBotPair (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self) ?_
      exact P.distinctPt (fun γ h => memTail7 (sub γ h))
        (.var j₁) (.var j₂) x y (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega))
        (pathExtBinds_tail hxA) (pathExtBinds_tail hyA)
        (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self)
        (gAxIn _ List.mem_cons_self List.mem_cons_self)
        (v0AlphaNegContra (.eq i j) (.eq (.var j₁) (.var j₂))
          (v0AlphaArith3 (.eq (.var j₁) (.var j₂)) (.eq (.add (.add i (.var j₁)) .one) P.tLen)
            (.eq (.add (.add j (.var j₂)) .one) P.tLen) (.eq i j) rfl rfl rfl rfl List.mem_cons_self
            (liftTail5 List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self)) fun ρ L a b c => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega))
          (gSubsetSeq (fun _ => memTail7) (fun _ h => h) hNe))
        (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
    stepAdj := @fun Γ' sub k k' x₁ y₁ x₂ y₂ hkA hk'A hx₁A hy₁A hx₂A hy₂A _hk _hk' hSucc hP1 hP2 => by
      refine unp k x₁ y₁ hkA hx₁A hy₁A hP1 fun j₁ _hj₁ => ?_
      refine unp k' x₂ y₂ hk'A hx₂A hy₂A (gWeak3 _ _ _ hP2) fun j₂ _hj₂ => ?_
      exact seqAdjSymm x₂ y₂ x₁ y₁ (P.stepAdj (fun γ h => memTail6 (sub γ h))
        (.var j₂) (.var j₁) x₂ y₂ x₁ y₁ (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx₂A) (pathExtBinds_tail hy₂A)
        (pathExtBinds_tail hx₁A) (pathExtBinds_tail hy₁A)
        (gAxIn _ List.mem_cons_self List.mem_cons_self)
        (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self)
        (v0AlphaCut3 (gWeak6 _ _ _ _ _ _ hSucc)
          (gAxIn _ (memTail4 List.mem_cons_self) List.mem_cons_self)
          (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
          (v0AlphaArith3 (.eq (.add k .one) k') (.eq (.add (.add k (.var j₁)) .one) P.tLen)
            (.eq (.add (.add k' (.var j₂)) .one) P.tLen) (.eq (.add (.var j₂) .one) (.var j₁))
            rfl rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
            fun ρ L a b c => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega)))
        (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)) }

/-- Reverses a `ClosedPathSpec Γ` while preserving cyclic wrap-around adjacency. -/
def ClosedPathSpec.rev {Γ : List SigmaB0Form} (P : ClosedPathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv) :
    ClosedPathSpec Γ :=
  ClosedPathSpec.mk (P.toPathSpec.rev fv hfv) (by dsimp only [PathSpec.rev]; exact P.hGe4)
    (@fun Γ' sub k x₁ y₁ x₀ y₀ hkA hx₁A hy₁A hx₀A hy₀A _hk hLast hPk hP0 => by
      dsimp only [PathSpec.rev] at hkA hx₁A hy₁A hx₀A hy₀A _hk hLast hPk hP0
      refine pathRevUnp P.toPathSpec fv hfv k x₁ y₁ hkA hx₁A hy₁A hPk fun j₁ _hj₁ => ?_
      refine pathRevUnp P.toPathSpec fv hfv .zero x₀ y₀ rfl hx₀A hy₀A (gWeak3 _ _ _ hP0) fun j₀ _hj₀ => ?_
      exact seqAdjSymm x₀ y₀ x₁ y₁ (P.wrapAdj (fun γ h => memTail6 (sub γ h))
        (.var j₀) x₀ y₀ x₁ y₁ (bindsLt_var_avoids P.bindsLt (by omega))
        (pathExtBinds_tail hx₀A) (pathExtBinds_tail hy₀A) (pathExtBinds_tail hx₁A) (pathExtBinds_tail hy₁A)
        (gAxIn _ List.mem_cons_self List.mem_cons_self)
        (v0AlphaArith1 (.eq (.add (.add .zero (.var j₀)) .one) P.tLen)
          (.eq (.add (.var j₀) .one) P.tLen) rfl rfl (.tail _ List.mem_cons_self) fun ρ L h => by
            have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
            exact decide_eq_true (by omega))
        (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        (P.ptCong (.var j₁) x₁ y₁ .zero x₁ y₁ (bindsLt_var_avoids P.bindsLt (by omega))
          (pathExtBinds_tail hx₁A) (pathExtBinds_tail hy₁A) rfl (pathExtBinds_tail hx₁A) (pathExtBinds_tail hy₁A)
          (v0AlphaCut2 (gWeak6 _ _ _ _ _ _ hLast)
            (gAxIn (.eq (.add (.add k (.var j₁)) .one) P.tLen) (memTail4 List.mem_cons_self) List.mem_cons_self)
            (v0AlphaArith2 (.eq (.add k .one) P.tLen) (.eq (.add (.add k (.var j₁)) .one) P.tLen)
              (.eq (.var j₁) .zero) rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L a b => by
                have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
                dsimp only [satArithAtom, NumTerm.evalLen] at ha hb ⊢; exact decide_eq_true (by omega)))
          (v0AlphaEqRefl _) (v0AlphaEqRefl _)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self))))

private def seqAdjFlipY {Γ : List SigmaB0Form} (n y₁ y₁' y₂ y₂' x₁ x₂ : NumTerm)
    (h1 : V0AlphaProof Γ [.eq (.add y₁ y₁') n]) (h2 : V0AlphaProof Γ [.eq (.add y₂ y₂') n])
    (hAdj : V0AlphaProof Γ [seqAdjTerms x₁ y₁' x₂ y₂']) : V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ y₂] := by
  let mk (goal : SigmaB0Form) (hg : goal.isArithAtom = true)
      (a₁ a₂ : SigmaB0Form) (h₁ : a₁.isArithAtom = true) (h₂ : a₂.isArithAtom = true)
      (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L (.eq (.add y₁ y₁') n) = true →
        satArithAtom ρ L (.eq (.add y₂ y₂') n) = true →
        satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true → satArithAtom ρ L goal = true) :
      V0AlphaProof (a₁ :: a₂ :: .eq (.add y₁ y₁') n :: .eq (.add y₂ y₂') n :: Γ) [goal] :=
    v0AlphaArith4 (.eq (.add y₁ y₁') n) (.eq (.add y₂ y₂') n) a₁ a₂ goal rfl rfl h₁ h₂ hg
      (.tail _ (.tail _ List.mem_cons_self)) (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
      List.mem_cons_self (.tail _ List.mem_cons_self) hv
  refine gCutSelf _ h2 (gCutSelf _ (V0AlphaProof.weakL _ h1) ?_)
  refine seqAdjCases x₁ y₁' x₂ y₂' (V0AlphaProof.weakL _ (V0AlphaProof.weakL _ hAdj)) ?_ ?_ ?_ ?_
  · refine V0AlphaProof.orR₁ _ _ (V0AlphaProof.andR _ _ (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (mk (.eq y₁ y₂) rfl _ _ rfl rfl fun ρ L u v a b => by
        have au := of_decide_eq_true u; have av := of_decide_eq_true v
        have aa := of_decide_eq_true a; have ab := of_decide_eq_true b
        dsimp only [satArithAtom, NumTerm.evalLen] at au av aa ab ⊢; exact decide_eq_true (by omega)))
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₁ _ _ (V0AlphaProof.andR _ _
      (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (mk (.eq y₁ y₂) rfl _ _ rfl rfl fun ρ L u v a b => by
        have au := of_decide_eq_true u; have av := of_decide_eq_true v
        have aa := of_decide_eq_true a; have ab := of_decide_eq_true b
        dsimp only [satArithAtom, NumTerm.evalLen] at au av aa ab ⊢; exact decide_eq_true (by omega))))
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.andR _ _
      (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (mk (.eq (.add y₂ .one) y₁) rfl _ _ rfl rfl fun ρ L u v a b => by
        have au := of_decide_eq_true u; have av := of_decide_eq_true v
        have aa := of_decide_eq_true a; have ab := of_decide_eq_true b
        dsimp only [satArithAtom, NumTerm.evalLen] at au av aa ab ⊢; exact decide_eq_true (by omega)))))
  · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.orR₁ _ _ (V0AlphaProof.andR _ _
      (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (mk (.eq (.add y₁ .one) y₂) rfl _ _ rfl rfl fun ρ L u v a b => by
        have au := of_decide_eq_true u; have av := of_decide_eq_true v
        have aa := of_decide_eq_true a; have ab := of_decide_eq_true b
        dsimp only [satArithAtom, NumTerm.evalLen] at au av aa ab ⊢; exact decide_eq_true (by omega)))))

private def pathFlipYPt {Γ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (k x y : NumTerm) : SigmaB0Form :=
  .bEx fv (.add P.n .one) (.and (.eq (.add y (.var fv)) P.n) (P.ptAt k x (.var fv)))

private def pathFlipYUnp {Γ Γ' Δ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv)
    (k x y : NumTerm) (hk : termAvoids (pathExtBinds P.bindsVar fv) k = true)
    (hx : termAvoids (pathExtBinds P.bindsVar fv) x = true)
    (hy : termAvoids (pathExtBinds P.bindsVar fv) y = true) (hP : V0AlphaProof Γ' [pathFlipYPt P fv k x y])
    (hG : ∀ y' : Nat,
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) (max k.maxVar (max x.maxVar y.maxVar))) < y' →
      V0AlphaProof (.lt (.var y') (.add P.n .one) :: .eq (.add y (.var y')) P.n ::
        P.ptAt k x (.var y') :: Γ') Δ) : V0AlphaProof Γ' Δ :=
  pathUnpackAnd fv (max k.maxVar (max x.maxVar y.maxVar)) (.add P.n .one) _
    (fun y' => .eq (.add y (.var y')) P.n) (fun y' => P.ptAt k x (.var y')) hP
    (fun y' => by
      have hBfv := pathExtBinds_self P.bindsVar fv
      simp only [and_substNumRaw, eq_substNumRaw, add_substNum,
        substNum_of_hasVar_false y (hasVar_false_of_termAvoids hBfv y hy),
        subst_var_lt (Nat.lt_of_lt_of_le P.hn hfv), substNum_var_same,
        P.ptSubstRaw fv (.var y') k x (.var fv) hfv,
        substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv k hk),
        substNum_of_hasVar_false x (hasVar_false_of_termAvoids hBfv x hx)]) hG

/-- Reflects the vertical coordinate `(x, y) ↦ (x, n - y)` of a `PathSpec Γ`, using `fv` (`P.bHi ≤ fv`)
as internal quantifier variable. -/
def PathSpec.flipY {Γ : List SigmaB0Form} (P : PathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv) : PathSpec Γ :=
  let binds' := pathExtBinds P.bindsVar fv
  let ptF := pathFlipYPt P fv
  have hBfv' := pathExtBinds_self P.bindsVar fv
  have ptMV : ∀ {N : Nat} {k x y : NumTerm}, fv + 1 ≤ N → k.maxVar < N → x.maxVar < N → y.maxVar < N →
      (ptF k x y).maxVar < N := @fun N _k _x _y hN hk hx hy => by
    dsimp only [ptF, pathFlipYPt]
    have hP := P.ptMaxVar (N := N) (k := _k) (x := _x) (y := .var fv)
      (by omega : P.bHi ≤ N) hk hx (by dsimp [NumTerm.maxVar]; omega)
    have hn : P.n.maxVar < N := Nat.lt_of_lt_of_le P.hn (by omega)
    exact Nat.lt_of_le_of_lt (bEx_maxVar_le (N := N - 1) (by omega) (add_one_maxVar_le (N := N - 1)
        (Nat.le_sub_one_of_lt hn))
      (and_maxVar_le (eq_maxVar_le (Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hy,
        by dsimp [NumTerm.maxVar]; omega⟩) (Nat.le_sub_one_of_lt hn)) (Nat.le_sub_one_of_lt hP))) (by omega)
  have ptNB : ∀ (v : Nat) (s k x y : NumTerm), fv + 1 ≤ v → termAvoids binds' s = true →
      modPNoBind v s (toModP 2 (ptF k x y)) = true := fun v s k x y hv hs => by
    have hns : numTermHasVar fv s = false := hasVar_false_of_termAvoids hBfv' s hs
    have hPs := P.ptNoBind v s k x (.var fv) (by omega) (pathExtBinds_tail hs)
    simpa [ptF, pathFlipYPt, toModP, modPNoBind, decide_eq_true (by omega : fv ≠ v), hns] using hPs
  have ptNbd : ∀ (v : Nat) (k x y : NumTerm), fv + 1 ≤ v →
      notBoundModP v (toModP 2 (ptF k x y)) = true := fun v k x y hv => by
    simpa [ptF, pathFlipYPt, toModP, notBoundModP, decide_eq_true (by omega : fv ≠ v)] using
      P.ptNotBound v k x (.var fv) (by omega)
  have ptSR : ∀ (v : Nat) (s k x y : NumTerm), fv + 1 ≤ v →
      (ptF k x y).substNumRaw v s = ptF (k.substNum v s) (x.substNum v s) (y.substNum v s) := fun v s k x y hv => by
    have hnlt : P.n.maxVar < v := Nat.lt_of_lt_of_le P.hn (by omega)
    dsimp only [ptF, pathFlipYPt]
    rw [bEx_substNumRaw_ne (by omega : fv ≠ v), add_substNum, one_substNum, subst_var_lt hnlt, and_substNumRaw,
      eq_substNumRaw, add_substNum, substNum_var_ne (by omega : fv ≠ v), subst_var_lt hnlt,
      P.ptSubstRaw v s k x (.var fv) (by omega), substNum_var_ne (by omega : fv ≠ v)]
  let unp {Γ' Δ : List SigmaB0Form} := @pathFlipYUnp Γ Γ' Δ P fv hfv
  { ptAt := pathFlipYPt P fv, n := P.n, tLen := P.tLen, bHi := fv + 1
    bindsVar := pathExtBinds P.bindsVar fv, bindsLt := bindsConsLt P.bindsLt hfv
    hn := Nat.lt_of_lt_of_le P.hn (by omega), ht := Nat.lt_of_lt_of_le P.ht (by omega)
    ptMaxVar := ptMV, ptNoBind := ptNB, ptNotBound := ptNbd, ptSubstRaw := ptSR
    ptCong := fun {Γ'} k₁ x₁ y₁ k₂ x₂ y₂ hk₁ hx₁ hy₁ hk₂ hx₂ hy₂ hk hx hy hP => by
      refine unp k₁ x₁ y₁ hk₁ hx₁ hy₁ hP fun y' _hy' => ?_
      have hnb := by
        simpa [toModP, modPNoBind] using
          P.ptNoBind fv (.var y') k₂ x₂ (.var fv) hfv (bindsLt_var_avoids P.bindsLt (by omega))
      refine bExR' (.var y') hnb (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_
      simp only [and_substNumRaw, eq_substNumRaw, add_substNum,
        substNum_of_hasVar_false y₂ (hasVar_false_of_termAvoids hBfv' y₂ hy₂),
        subst_var_lt (Nat.lt_of_lt_of_le P.hn hfv), substNum_var_same,
        P.ptSubstRaw fv (.var y') k₂ x₂ (.var fv) hfv,
        substNum_of_hasVar_false k₂ (hasVar_false_of_termAvoids hBfv' k₂ hk₂),
        substNum_of_hasVar_false x₂ (hasVar_false_of_termAvoids hBfv' x₂ hx₂)]
      refine V0AlphaProof.andR _ _ ?_ ?_
      · exact v0AlphaCut2 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self) (gWeak3 _ _ _ hy)
          (v0AlphaArith2 (.eq (.add y₁ (.var y')) P.n) (.eq y₁ y₂) (.eq (.add y₂ (.var y')) P.n)
            rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u v => by
              have a := of_decide_eq_true u; have b := of_decide_eq_true v
              dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega))
      · exact P.ptCong k₁ x₁ (.var y') k₂ x₂ (.var y') (pathExtBinds_tail hk₁) (pathExtBinds_tail hx₁)
          (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hk₂) (pathExtBinds_tail hx₂)
          (bindsLt_var_avoids P.bindsLt (by omega)) (gWeak3 _ _ _ hk) (gWeak3 _ _ _ hx) (v0AlphaEqRefl _)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    ptBounds := fun {Γ' k x y} hk hx hy hP => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.le (if isY then y else x) P.n] :=
        unp k x y hk hx hy hP fun _y' _hy' => by
          cases isY
          · exact (P.ptBounds (pathExtBinds_tail hk) (pathExtBinds_tail hx) (bindsLt_var_avoids P.bindsLt (by omega))
              (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).1
          · exact v0AlphaArith1 (.eq (.add y (.var _y')) P.n) (.le y P.n) rfl rfl (.tail _ List.mem_cons_self)
              fun ρ L h => by
                have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
                exact decide_eq_true (by omega)
      exact ⟨mk false, mk true⟩
    hPos := P.hPos
    elimPt := @fun Γ' Δ sub k hkA hk hGoal => by
      refine pathElimPtAbove P sub (fv + 1) k (pathExtBinds_tail hkA) hk fun vx vy' _hv _hlt => ?_
      refine v0AlphaDiffWitAbove (max (fv + 1) vx) P.n (.var vy')
        (P.ptBounds (pathExtBinds_tail hkA) (bindsLt_var_avoids P.bindsLt (by omega))
          (bindsLt_var_avoids P.bindsLt (by omega)) (gAxIn _ List.mem_cons_self List.mem_cons_self)).2
        fun vy _hvy => ?_
      refine gCutSelf (ptF k (.var vx) (.var vy)) ?_ ?_
      · have hnb : modPNoBind fv (.var vy') (toModP 2 (.and (.eq (.add (.var vy) (.var fv)) P.n)
            (P.ptAt k (.var vx) (.var fv)))) = true := by
          simpa [toModP, modPNoBind] using
            P.ptNoBind fv (.var vy') k (.var vx) (.var fv) hfv (bindsLt_var_avoids P.bindsLt (by omega))
        refine bExR' (.var vy') hnb ?_ ?_
        · exact v0AlphaCut1
            (P.ptBounds (pathExtBinds_tail hkA) (bindsLt_var_avoids P.bindsLt (by omega))
              (bindsLt_var_avoids P.bindsLt (by omega))
              (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).2
            (v0AlphaArith1 (.le (.var vy') P.n) (.lt (.var vy') (.add P.n .one)) rfl rfl
              List.mem_cons_self fun ρ L h => by
                have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
                exact decide_eq_true (by omega))
        simp only [and_substNumRaw, eq_substNumRaw, add_substNum,
          substNum_var_ne (by omega : vy ≠ fv), subst_var_lt (Nat.lt_of_lt_of_le P.hn hfv),
          substNum_var_same, P.ptSubstRaw fv (.var vy') k (.var vx) (.var fv) hfv,
          substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv' k hkA),
          substNum_var_ne (by omega : vx ≠ fv)]
        refine V0AlphaProof.andR _ _ ?_ (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        exact v0AlphaArith1 (.eq (.add (.var vy') (.var vy)) P.n)
          (.eq (.add (.var vy) (.var vy')) P.n) rfl rfl (.tail _ List.mem_cons_self) fun ρ L h => by
            have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
            exact decide_eq_true (by omega)
      · exact gSubsetSeq (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1; · exact List.mem_cons_self
          exact memTail4 h1) (fun _ h => h) (hGoal vx vy (by omega) (by omega))
    uniqPt := @fun Γ' sub k x₁ y₁ x₂ y₂ hkA hx₁A hy₁A hx₂A hy₂A hk hP1 hP2 => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.eq (if isY then y₁ else x₁) (if isY then y₂ else x₂)] :=
        unp k x₁ y₁ hkA hx₁A hy₁A hP1 fun y₁' _hy₁' =>
          unp k x₂ y₂ hkA hx₂A hy₂A (gWeak3 _ _ _ hP2) fun y₂' _hy₂' => by
          cases isY
          · exact (P.uniqPt (fun γ h => memTail6 (sub γ h))
              k x₁ (.var y₁') x₂ (.var y₂') (pathExtBinds_tail hkA) (pathExtBinds_tail hx₁A)
              (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx₂A)
              (bindsLt_var_avoids P.bindsLt (by omega)) (gWeak6 _ _ _ _ _ _ hk)
              (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
              (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).1
          · exact v0AlphaCut3
              (P.uniqPt (fun γ h => memTail6 (sub γ h))
                k x₁ (.var y₁') x₂ (.var y₂') (pathExtBinds_tail hkA) (pathExtBinds_tail hx₁A)
                (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx₂A)
                (bindsLt_var_avoids P.bindsLt (by omega)) (gWeak6 _ _ _ _ _ _ hk)
                (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
                (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).2
              (gAxIn _ (memTail4 List.mem_cons_self) List.mem_cons_self)
              (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
              (v0AlphaArith3 (.eq (.var y₁') (.var y₂')) (.eq (.add y₁ (.var y₁')) P.n)
                (.eq (.add y₂ (.var y₂')) P.n) (.eq y₁ y₂) rfl rfl rfl rfl
                List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
                fun ρ L a b c => by
                  have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
                  dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega))
      exact ⟨mk false, mk true⟩
    distinctPt := @fun Γ' sub i j x y hiA hjA hxA hyA hi hj hNe hPi => by
      refine V0AlphaProof.negR _ ?_
      refine unp i x y hiA hxA hyA (V0AlphaProof.weakL _ hPi) fun y₁' _hy₁' => ?_
      refine unp j x y hjA hxA hyA (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self) fun y₂' _hy₂' => ?_
      exact v0AlphaBotPair
        (P.ptCong j x (.var y₂') j x (.var y₁') (pathExtBinds_tail hjA) (pathExtBinds_tail hxA)
          (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hjA) (pathExtBinds_tail hxA)
          (bindsLt_var_avoids P.bindsLt (by omega)) (v0AlphaEqRefl _) (v0AlphaEqRefl _)
          (v0AlphaArith2 (.eq (.add y (.var y₁')) P.n) (.eq (.add y (.var y₂')) P.n) (.eq (.var y₂') (.var y₁'))
            rfl rfl rfl (memTail4 List.mem_cons_self) (.tail _ List.mem_cons_self) fun ρ L a b => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb ⊢; exact decide_eq_true (by omega))
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self))
        (P.distinctPt (fun γ h => memTail7 (sub γ h))
          i j x (.var y₁') (pathExtBinds_tail hiA) (pathExtBinds_tail hjA) (pathExtBinds_tail hxA)
          (bindsLt_var_avoids P.bindsLt (by omega))
          (gSubsetSeq (fun _ => memTail7) (fun _ h => h) hi)
          (gSubsetSeq (fun _ => memTail7) (fun _ h => h) hj)
          (gSubsetSeq (fun _ => memTail7) (fun _ h => h) hNe)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self))
    stepAdj := @fun Γ' sub k k' x₁ y₁ x₂ y₂ hkA hk'A hx₁A hy₁A hx₂A hy₂A hk hk' hSucc hP1 hP2 => by
      refine unp k x₁ y₁ hkA hx₁A hy₁A hP1 fun y₁' _hy₁' => ?_
      refine unp k' x₂ y₂ hk'A hx₂A hy₂A (gWeak3 _ _ _ hP2) fun y₂' _hy₂' => ?_
      exact seqAdjFlipY P.n y₁ (.var y₁') y₂ (.var y₂') x₁ x₂
        (gAxIn _ (memTail4 List.mem_cons_self) List.mem_cons_self)
        (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
        (P.stepAdj (fun γ h => memTail6 (sub γ h))
          k k' x₁ (.var y₁') x₂ (.var y₂') (pathExtBinds_tail hkA) (pathExtBinds_tail hk'A)
          (pathExtBinds_tail hx₁A) (bindsLt_var_avoids P.bindsLt (by omega))
          (pathExtBinds_tail hx₂A) (bindsLt_var_avoids P.bindsLt (by omega))
          (gWeak6 _ _ _ _ _ _ hk) (gWeak6 _ _ _ _ _ _ hk') (gWeak6 _ _ _ _ _ _ hSucc)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)) }

/-- Reflects the vertical coordinate `(x, y) ↦ (x, n - y)` of a `ClosedPathSpec Γ`. -/
def ClosedPathSpec.flipY {Γ : List SigmaB0Form} (P : ClosedPathSpec Γ) (fv : Nat) (hfv : P.bHi ≤ fv) :
    ClosedPathSpec Γ :=
  ClosedPathSpec.mk (P.toPathSpec.flipY fv hfv) (by dsimp only [PathSpec.flipY]; exact P.hGe4)
    (@fun Γ' sub k x₁ y₁ x₀ y₀ hkA hx₁A hy₁A hx₀A hy₀A hk hLast hPk hP0 => by
      dsimp only [PathSpec.flipY] at hkA hx₁A hy₁A hx₀A hy₀A hk hLast hPk hP0
      refine pathFlipYUnp P.toPathSpec fv hfv k x₁ y₁ hkA hx₁A hy₁A hPk fun y₁' _hy₁' => ?_
      refine pathFlipYUnp P.toPathSpec fv hfv .zero x₀ y₀ rfl hx₀A hy₀A (gWeak3 _ _ _ hP0) fun y₀' _hy₀' => ?_
      exact seqAdjFlipY P.n y₁ (.var y₁') y₀ (.var y₀') x₁ x₀
        (gAxIn _ (memTail4 List.mem_cons_self) List.mem_cons_self)
        (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
        (P.wrapAdj (fun γ h => memTail6 (sub γ h))
          k x₁ (.var y₁') x₀ (.var y₀') (pathExtBinds_tail hkA) (pathExtBinds_tail hx₁A)
          (bindsLt_var_avoids P.bindsLt (by omega)) (pathExtBinds_tail hx₀A)
          (bindsLt_var_avoids P.bindsLt (by omega)) (gWeak6 _ _ _ _ _ _ hk) (gWeak6 _ _ _ _ _ _ hLast)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)))

private def pathRotBinds {Γ : List SigmaB0Form} (P : ClosedPathSpec Γ) (fv : Nat) : Nat → Bool :=
  fun v => (v == fv) || P.bindsVar v

private def pathRotPt {Γ : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (k x y : NumTerm) : SigmaB0Form :=
  .bEx fv P.tLen (.and (.or (.eq (.add s k) (.var fv)) (.eq (.add s k) (.add (.var fv) P.tLen)))
    (P.ptAt (.var fv) x y))

private def pathRotUnp {Γ Γ' Δ : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (hfv : P.bHi ≤ fv) (hs : s.maxVar < P.bHi) (k x y : NumTerm)
    (hk : termAvoids (pathRotBinds P fv) k = true)
    (hx : termAvoids (pathRotBinds P fv) x = true)
    (hy : termAvoids (pathRotBinds P fv) y = true)
    (hP : V0AlphaProof Γ' [pathRotPt P s fv k x y])
    (hG : ∀ j : Nat,
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) (max k.maxVar (max x.maxVar y.maxVar))) < j →
      V0AlphaProof (.lt (.var j) P.tLen ::
        .or (.eq (.add s k) (.var j)) (.eq (.add s k) (.add (.var j) P.tLen)) ::
        P.ptAt (.var j) x y :: Γ') Δ) :
    V0AlphaProof Γ' Δ := by
  have hBfv' : pathRotBinds P fv fv = true := by simp [pathRotBinds]
  exact pathUnpackAnd fv (max k.maxVar (max x.maxVar y.maxVar)) P.tLen _
    (fun j => .or (.eq (.add s k) (.var j)) (.eq (.add s k) (.add (.var j) P.tLen)))
    (fun j => P.ptAt (.var j) x y) hP
    (fun j => by simp only [and_substNumRaw, or_substNumRaw, eq_substNumRaw, add_substNum,
      subst_var_lt (Nat.lt_of_lt_of_le hs hfv),
      substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv' k hk),
      substNum_var_same, subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv), P.ptSubstRaw fv (.var j) (.var fv) x y hfv,
      substNum_of_hasVar_false x (hasVar_false_of_termAvoids hBfv' x hx),
      substNum_of_hasVar_false y (hasVar_false_of_termAvoids hBfv' y hy)]) hG

private def pathRotElimPt {Γ Γ' Δ : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (hfv : P.bHi ≤ fv) (hs : s.maxVar < P.bHi) (hsLt : V0AlphaProof Γ [.lt s P.tLen])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (k : NumTerm) (hkA : termAvoids (pathRotBinds P fv) k = true)
    (hk : V0AlphaProof Γ' [.lt k P.tLen])
    (hGoal : ∀ (vx vy : Nat),
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) k.maxVar) < vx → vx < vy →
      V0AlphaProof (pathRotPt P s fv k (.var vx) (.var vy) :: Γ') Δ) :
    V0AlphaProof Γ' Δ := by
  have hBfv' : pathRotBinds P fv fv = true := by simp [pathRotBinds]
  have hCmp : V0AlphaProof Γ' [.or (.lt (.add s k) P.tLen) (.le P.tLen (.add s k))] :=
    v0AlphaCmp2 _ _ rfl rfl fun ρ L => by
      by_cases h : NumTerm.evalLen ρ L (.add s k) < NumTerm.evalLen ρ L P.tLen
      · exact .inl (by dsimp [satArithAtom]; exact decide_eq_true h)
      · exact .inr (by dsimp [satArithAtom]; exact decide_eq_true (by omega))
  refine v0AlphaCases hCmp ?_ ?_
  · refine v0AlphaDiffWitAbove (fv + 1) (.add s k) .zero
      (gSubsetSeq (fun _ h => by cases h) (fun _ h => h) (v0AlphaArith0 (.le .zero (.add s k)) rfl
        fun ρ L => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)))
      fun j hj => ?_
    have hj_gt : fv + 1 < j := Nat.lt_of_le_of_lt ((Nat.le_max_left (fv + 1) _).trans (Nat.le_max_right _ _)) hj
    have hPbJ : P.bHi ≤ j := Nat.le_of_lt (Nat.lt_of_le_of_lt hfv (Nat.lt_trans (Nat.lt_succ_self fv) hj_gt))
    refine pathElimPtAbove P.toPathSpec (fun γ h => memTail3 (sub γ h)) (max (fv + 1) k.maxVar) (.var j)
      (bindsLt_var_avoids P.bindsLt hPbJ)
      (v0AlphaArith2 (.eq (.add .zero (.var j)) (.add s k)) (.lt (.add s k) P.tLen) (.lt (.var j) P.tLen)
        rfl rfl rfl (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
        fun ρ L u v => by
          have a := of_decide_eq_true u; have b := of_decide_eq_true v
          dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega))
      fun vx vy hv hlt => ?_
    iterate 3 rw [listMaxVar_cons] at hv
    have hvG : max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) k.maxVar) < vx :=
      Nat.lt_of_le_of_lt (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨((Nat.le_max_right _ (listMaxVar Γ')).trans (Nat.le_max_right _ _)).trans
           ((Nat.le_max_right _ _).trans ((Nat.le_max_left _ (listMaxVar Δ)).trans (Nat.le_max_left _ _))),
         (Nat.le_max_right _ (listMaxVar Δ)).trans (Nat.le_max_left _ _)⟩,
        ((Nat.le_max_left _ (NumTerm.var j).maxVar).trans (Nat.le_max_right _ _)).trans'
          (Nat.le_max_right P.bHi _)⟩) hv
    have hfx : fv < vx := Nat.lt_of_lt_of_le (Nat.lt_succ_self fv)
      (Nat.le_trans (Nat.le_max_left (fv + 1) k.maxVar) (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hvG)))
    refine gCutSelf (pathRotPt P s fv k (.var vx) (.var vy)) ?_ ?_
    · have hnb : modPNoBind fv (.var j) (toModP 2 (.and
          (.or (.eq (.add s k) (.var fv)) (.eq (.add s k) (.add (.var fv) P.tLen)))
          (P.ptAt (.var fv) (.var vx) (.var vy)))) = true := by
        simpa [toModP, modPNoBind] using
          P.ptNoBind fv (.var j) (.var fv) (.var vx) (.var vy) hfv (bindsLt_var_avoids P.bindsLt hPbJ)
      refine bExR' (.var j) hnb ?_ ?_
      · exact v0AlphaArith2 (.eq (.add .zero (.var j)) (.add s k)) (.lt (.add s k) P.tLen)
          (.lt (.var j) P.tLen) rfl rfl rfl (.tail _ (.tail _ List.mem_cons_self))
          (memTail3 List.mem_cons_self) fun ρ L u v => by
            have a := of_decide_eq_true u; have b := of_decide_eq_true v
            dsimp only [satArithAtom, NumTerm.evalLen] at a b ⊢; exact decide_eq_true (by omega)
      simp only [and_substNumRaw, or_substNumRaw, eq_substNumRaw, add_substNum,
        subst_var_lt (Nat.lt_of_lt_of_le hs hfv),
        substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv' k hkA),
        substNum_var_same, subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv),
        P.ptSubstRaw fv (.var j) (.var fv) (.var vx) (.var vy) hfv,
        substNum_var_ne (Nat.ne_of_gt hfx), substNum_var_ne (Nat.ne_of_gt (Nat.lt_trans hfx hlt))]
      refine V0AlphaProof.andR _ _ (V0AlphaProof.orR₁ _ _ ?_) (gAxIn _ List.mem_cons_self List.mem_cons_self)
      exact v0AlphaArith1 (.eq (.add .zero (.var j)) (.add s k)) (.eq (.add s k) (.var j)) rfl rfl
        (.tail _ (.tail _ List.mem_cons_self)) fun ρ L u => by
          have a := of_decide_eq_true u; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
          exact decide_eq_true (by omega)
    · exact gSubsetSeq (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h1; · exact List.mem_cons_self
        exact liftTail5 h1) (fun _ h => h) (hGoal vx vy hvG hlt)
  · refine v0AlphaDiffWitAbove (fv + 1) (.add s k) P.tLen
      (gAxIn _ List.mem_cons_self List.mem_cons_self) fun j hj => ?_
    have hj_gt : fv + 1 < j := Nat.lt_of_le_of_lt ((Nat.le_max_left (fv + 1) _).trans (Nat.le_max_right _ _)) hj
    have hPbJ : P.bHi ≤ j := Nat.le_of_lt (Nat.lt_of_le_of_lt hfv (Nat.lt_trans (Nat.lt_succ_self fv) hj_gt))
    refine pathElimPtAbove P.toPathSpec (fun γ h => memTail3 (sub γ h)) (max (fv + 1) k.maxVar) (.var j)
      (bindsLt_var_avoids P.bindsLt hPbJ)
      (v0AlphaCut3 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
        (gWeak3 _ _ _ (gSubsetSeq sub (fun _ h => h) hsLt)) (gWeak3 _ _ _ hk)
        (v0AlphaArith3 (.eq (.add P.tLen (.var j)) (.add s k)) (.lt s P.tLen) (.lt k P.tLen)
          (.lt (.var j) P.tLen) rfl rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
          (.tail _ (.tail _ List.mem_cons_self)) fun ρ L u v w => by
            have a := of_decide_eq_true u; have b := of_decide_eq_true v; have c := of_decide_eq_true w
            dsimp only [satArithAtom, NumTerm.evalLen] at a b c ⊢; exact decide_eq_true (by omega)))
      fun vx vy hv hlt => ?_
    iterate 3 rw [listMaxVar_cons] at hv
    have hvG : max (max (listMaxVar Γ') (listMaxVar Δ)) (max (fv + 1) k.maxVar) < vx :=
      Nat.lt_of_le_of_lt (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨((Nat.le_max_right _ (listMaxVar Γ')).trans (Nat.le_max_right _ _)).trans
           ((Nat.le_max_right _ _).trans ((Nat.le_max_left _ (listMaxVar Δ)).trans (Nat.le_max_left _ _))),
         (Nat.le_max_right _ (listMaxVar Δ)).trans (Nat.le_max_left _ _)⟩,
        ((Nat.le_max_left _ (NumTerm.var j).maxVar).trans (Nat.le_max_right _ _)).trans'
          (Nat.le_max_right P.bHi _)⟩) hv
    have hfx : fv < vx := Nat.lt_of_lt_of_le (Nat.lt_succ_self fv)
      (Nat.le_trans (Nat.le_max_left (fv + 1) k.maxVar) (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hvG)))
    refine gCutSelf (pathRotPt P s fv k (.var vx) (.var vy)) ?_ ?_
    · have hnb : modPNoBind fv (.var j) (toModP 2 (.and
          (.or (.eq (.add s k) (.var fv)) (.eq (.add s k) (.add (.var fv) P.tLen)))
          (P.ptAt (.var fv) (.var vx) (.var vy)))) = true := by
        simpa [toModP, modPNoBind] using
          P.ptNoBind fv (.var j) (.var fv) (.var vx) (.var vy) hfv (bindsLt_var_avoids P.bindsLt hPbJ)
      refine bExR' (.var j) hnb ?_ ?_
      · exact v0AlphaCut3 (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
          (gWeak4 _ _ _ _ (gSubsetSeq sub (fun _ h => h) hsLt)) (gWeak4 _ _ _ _ hk)
          (v0AlphaArith3 (.eq (.add P.tLen (.var j)) (.add s k)) (.lt s P.tLen) (.lt k P.tLen)
            (.lt (.var j) P.tLen) rfl rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self)
            (.tail _ (.tail _ List.mem_cons_self)) fun ρ L u v w => by
              have a := of_decide_eq_true u; have b := of_decide_eq_true v; have c := of_decide_eq_true w
              dsimp only [satArithAtom, NumTerm.evalLen] at a b c ⊢; exact decide_eq_true (by omega))
      simp only [and_substNumRaw, or_substNumRaw, eq_substNumRaw, add_substNum,
        subst_var_lt (Nat.lt_of_lt_of_le hs hfv),
        substNum_of_hasVar_false k (hasVar_false_of_termAvoids hBfv' k hkA),
        substNum_var_same, subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv),
        P.ptSubstRaw fv (.var j) (.var fv) (.var vx) (.var vy) hfv,
        substNum_var_ne (Nat.ne_of_gt hfx), substNum_var_ne (Nat.ne_of_gt (Nat.lt_trans hfx hlt))]
      refine V0AlphaProof.andR _ _ (V0AlphaProof.orR₂ _ _ ?_) (gAxIn _ List.mem_cons_self List.mem_cons_self)
      exact v0AlphaArith1 (.eq (.add P.tLen (.var j)) (.add s k)) (.eq (.add s k) (.add (.var j) P.tLen)) rfl rfl
        (.tail _ (.tail _ List.mem_cons_self)) fun ρ L u => by
          have a := of_decide_eq_true u; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
          exact decide_eq_true (by omega)
    · exact gSubsetSeq (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h1; · exact List.mem_cons_self
        exact liftTail5 h1) (fun _ h => h) (hGoal vx vy hvG hlt)

private def pathRotStepAdj {Γ Γ' : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (hfv : P.bHi ≤ fv) (hs : s.maxVar < P.bHi) (sub : ∀ γ ∈ Γ, γ ∈ Γ')
    (k k' x₁ y₁ x₂ y₂ : NumTerm)
    (hkA : termAvoids (pathRotBinds P fv) k = true) (hk'A : termAvoids (pathRotBinds P fv) k' = true)
    (hx₁A : termAvoids (pathRotBinds P fv) x₁ = true) (hy₁A : termAvoids (pathRotBinds P fv) y₁ = true)
    (hx₂A : termAvoids (pathRotBinds P fv) x₂ = true) (hy₂A : termAvoids (pathRotBinds P fv) y₂ = true)
    (_hk : V0AlphaProof Γ' [.lt k P.tLen]) (_hk' : V0AlphaProof Γ' [.lt k' P.tLen])
    (hSucc : V0AlphaProof Γ' [.eq (.add k .one) k'])
    (hP1 : V0AlphaProof Γ' [pathRotPt P s fv k x₁ y₁])
    (hP2 : V0AlphaProof Γ' [pathRotPt P s fv k' x₂ y₂]) :
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₂ y₂] := by
  have avTail : ∀ {t : NumTerm}, termAvoids (pathRotBinds P fv) t = true → termAvoids P.bindsVar t = true :=
    fun h => termAvoids_tail (fun _ h1 => by simp [pathRotBinds, h1]) _ h
  refine pathRotUnp P s fv hfv hs k x₁ y₁ hkA hx₁A hy₁A hP1 fun j₁ _hj₁ => ?_
  refine pathRotUnp P s fv hfv hs k' x₂ y₂ hk'A hx₂A hy₂A (gWeak3 _ _ _ hP2) fun j₂ _hj₂ => ?_
  refine gCutSelf (.eq (.add k .one) k') (gWeak6 _ _ _ _ _ _ hSucc) ?_
  refine gCutSelf (.or (.eq (.add (.var j₁) .one) (.var j₂))
      (.and (.eq (.add (.var j₁) .one) P.tLen) (.eq (.var j₂) .zero))) ?_ ?_
  · refine v0AlphaCases (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self) ?_ ?_
    · refine v0AlphaCases (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self) ?_ ?_
      · exact V0AlphaProof.orR₁ _ _ (v0AlphaArith3 _ _ _ _ rfl rfl rfl rfl List.mem_cons_self
          (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self)) fun ρ L a b c => by
            have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
            dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega))
      · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.andR _ _ ?_ ?_) <;>
          exact v0AlphaArith4 _ _ _ _ _ rfl rfl rfl rfl rfl List.mem_cons_self
            (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
            (memTail6 List.mem_cons_self) fun ρ L a b c d => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              have hc := of_decide_eq_true c; have hd := of_decide_eq_true d
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc hd ⊢; exact decide_eq_true (by omega)
    · refine v0AlphaCases (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self) ?_ ?_
      · exact v0AlphaZeroLtBot (v0AlphaArith4 _ _ _ _ (.lt .zero .zero) rfl rfl rfl rfl rfl List.mem_cons_self
          (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
          (memTail3 List.mem_cons_self) fun ρ L a b c d => by
            have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
            have hc := of_decide_eq_true c; have hd := of_decide_eq_true d
            dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc hd; omega)
      · exact V0AlphaProof.orR₁ _ _ (v0AlphaArith3 _ _ _ _ rfl rfl rfl rfl List.mem_cons_self
          (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self)) fun ρ L a b c => by
            have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
            dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega))
  · refine v0AlphaCases (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_ ?_
    · exact P.stepAdj (fun γ h => memTail9 (sub γ h))
        (.var j₁) (.var j₂) x₁ y₁ x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₁A) (avTail hy₁A) (avTail hx₂A) (avTail hy₂A)
        (gAxIn (.lt (.var j₁) P.tLen) (memTail6 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (.lt (.var j₂) P.tLen) (memTail3 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (.eq (.add (.var j₁) .one) (.var j₂)) List.mem_cons_self List.mem_cons_self)
        (gAxIn (P.ptAt (.var j₁) x₁ y₁) (memTail8 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (P.ptAt (.var j₂) x₂ y₂) (liftTail5 List.mem_cons_self) List.mem_cons_self)
    · exact P.wrapAdj (fun γ h => memTail9 (sub γ h))
        (.var j₁) x₁ y₁ x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₁A) (avTail hy₁A)
        (avTail hx₂A) (avTail hy₂A)
        (gAxIn (.lt (.var j₁) P.tLen) (memTail6 List.mem_cons_self) List.mem_cons_self)
        (v0AlphaAndE₁ (gAxIn _ List.mem_cons_self List.mem_cons_self))
        (gAxIn (P.ptAt (.var j₁) x₁ y₁) (memTail8 List.mem_cons_self) List.mem_cons_self)
        (P.ptCong (.var j₂) x₂ y₂ .zero x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
          (avTail hx₂A) (avTail hy₂A) rfl (avTail hx₂A) (avTail hy₂A)
          (v0AlphaAndE₂ (gAxIn _ List.mem_cons_self List.mem_cons_self)) (v0AlphaEqRefl _) (v0AlphaEqRefl _)
          (gAxIn (P.ptAt (.var j₂) x₂ y₂) (liftTail5 List.mem_cons_self) List.mem_cons_self))

private def pathRotWrapAdj {Γ Γ' : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (hfv : P.bHi ≤ fv) (hs : s.maxVar < P.bHi) (hsLt : V0AlphaProof Γ [.lt s P.tLen])
    (sub : ∀ γ ∈ Γ, γ ∈ Γ') (k x₁ y₁ x₀ y₀ : NumTerm)
    (hkA : termAvoids (pathRotBinds P fv) k = true)
    (hx₁A : termAvoids (pathRotBinds P fv) x₁ = true) (hy₁A : termAvoids (pathRotBinds P fv) y₁ = true)
    (hx₀A : termAvoids (pathRotBinds P fv) x₀ = true) (hy₀A : termAvoids (pathRotBinds P fv) y₀ = true)
    (_hk : V0AlphaProof Γ' [.lt k P.tLen]) (hLast : V0AlphaProof Γ' [.eq (.add k .one) P.tLen])
    (hPk : V0AlphaProof Γ' [pathRotPt P s fv k x₁ y₁])
    (hP0 : V0AlphaProof Γ' [pathRotPt P s fv .zero x₀ y₀]) :
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₀ y₀] := by
  have avTail : ∀ {t : NumTerm}, termAvoids (pathRotBinds P fv) t = true → termAvoids P.bindsVar t = true :=
    fun h => termAvoids_tail (fun _ h1 => by simp [pathRotBinds, h1]) _ h
  refine pathRotUnp P s fv hfv hs k x₁ y₁ hkA hx₁A hy₁A hPk fun j₁ _hj₁ => ?_
  refine pathRotUnp P s fv hfv hs .zero x₀ y₀ rfl hx₀A hy₀A (gWeak3 _ _ _ hP0) fun j₀ _hj₀ => ?_
  refine gCutSelf (.eq (.add k .one) P.tLen) (gWeak6 _ _ _ _ _ _ hLast) ?_
  refine gCutSelf (.or (.eq (.add (.var j₁) .one) (.var j₀))
      (.and (.eq (.add (.var j₁) .one) P.tLen) (.eq (.var j₀) .zero))) ?_ ?_
  · let eqS1 := SigmaB0Form.eq (.add s .zero) (.var j₀)
    let eqS2 := SigmaB0Form.eq (.add s .zero) (.add (.var j₀) P.tLen)
    let eqK1 := SigmaB0Form.eq (.add s k) (.var j₁)
    let eqK2 := SigmaB0Form.eq (.add s k) (.add (.var j₁) P.tLen)
    refine v0AlphaCases (gAxIn (.or eqK1 eqK2) (liftTail5 List.mem_cons_self) List.mem_cons_self) ?_ ?_
    · refine v0AlphaCases (gAxIn (.or eqS1 eqS2) (memTail3 List.mem_cons_self) List.mem_cons_self) ?_ ?_
      · refine V0AlphaProof.orR₂ _ _ (V0AlphaProof.andR _ _ ?_ ?_)
        · exact v0AlphaArith4 eqS1 eqK1 (.eq (.add k .one) P.tLen) (.lt (.var j₁) P.tLen)
            (.eq (.add (.var j₁) .one) P.tLen) rfl rfl rfl rfl rfl List.mem_cons_self
            (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
            (memTail6 List.mem_cons_self) fun ρ L a b c d => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              have hc := of_decide_eq_true c; have hd := of_decide_eq_true d
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc hd ⊢; exact decide_eq_true (by omega)
        · exact v0AlphaArith4 eqS1 eqK1 (.eq (.add k .one) P.tLen) (.lt (.var j₁) P.tLen)
            (.eq (.var j₀) .zero) rfl rfl rfl rfl rfl List.mem_cons_self
            (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
            (memTail6 List.mem_cons_self) fun ρ L a b c d => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              have hc := of_decide_eq_true c; have hd := of_decide_eq_true d
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc hd ⊢; exact decide_eq_true (by omega)
      · exact v0AlphaZeroLtBot (v0AlphaCut2 (gAxIn eqS2 List.mem_cons_self List.mem_cons_self)
          (gSubsetSeq (fun _ h => memTail9 (sub _ h)) (fun _ h => h) hsLt)
          (v0AlphaArith2 eqS2 (.lt s P.tLen) (.lt .zero .zero) rfl rfl rfl List.mem_cons_self
            (.tail _ List.mem_cons_self) fun ρ L a b => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb; omega))
    · refine v0AlphaCases (gAxIn (.or eqS1 eqS2) (memTail3 List.mem_cons_self) List.mem_cons_self) ?_ ?_
      · exact V0AlphaProof.orR₁ _ _ (v0AlphaArith3 eqS1 eqK2 (.eq (.add k .one) P.tLen)
          (.eq (.add (.var j₁) .one) (.var j₀)) rfl rfl rfl rfl List.mem_cons_self
          (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self)) fun ρ L a b c => by
            have ha := of_decide_eq_true a; have hb := of_decide_eq_true b; have hc := of_decide_eq_true c
            dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc ⊢; exact decide_eq_true (by omega))
      · exact v0AlphaZeroLtBot (v0AlphaCut2 (gAxIn eqS2 List.mem_cons_self List.mem_cons_self)
          (gSubsetSeq (fun _ h => memTail9 (sub _ h)) (fun _ h => h) hsLt)
          (v0AlphaArith2 eqS2 (.lt s P.tLen) (.lt .zero .zero) rfl rfl rfl List.mem_cons_self
            (.tail _ List.mem_cons_self) fun ρ L a b => by
              have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
              dsimp only [satArithAtom, NumTerm.evalLen] at ha hb; omega))
  · refine v0AlphaCases (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_ ?_
    · exact P.stepAdj (fun γ h => memTail9 (sub γ h))
        (.var j₁) (.var j₀) x₁ y₁ x₀ y₀ (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₁A) (avTail hy₁A) (avTail hx₀A) (avTail hy₀A)
        (gAxIn (.lt (.var j₁) P.tLen) (memTail6 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (.lt (.var j₀) P.tLen) (memTail3 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (.eq (.add (.var j₁) .one) (.var j₀)) List.mem_cons_self List.mem_cons_self)
        (gAxIn (P.ptAt (.var j₁) x₁ y₁) (memTail8 List.mem_cons_self) List.mem_cons_self)
        (gAxIn (P.ptAt (.var j₀) x₀ y₀) (liftTail5 List.mem_cons_self) List.mem_cons_self)
    · exact P.wrapAdj (fun γ h => memTail9 (sub γ h))
        (.var j₁) x₁ y₁ x₀ y₀ (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₁A) (avTail hy₁A)
        (avTail hx₀A) (avTail hy₀A)
        (gAxIn (.lt (.var j₁) P.tLen) (memTail6 List.mem_cons_self) List.mem_cons_self)
        (v0AlphaAndE₁ (gAxIn _ List.mem_cons_self List.mem_cons_self))
        (gAxIn (P.ptAt (.var j₁) x₁ y₁) (memTail8 List.mem_cons_self) List.mem_cons_self)
        (P.ptCong (.var j₀) x₀ y₀ .zero x₀ y₀ (bindsLt_var_avoids P.bindsLt (by omega))
          (avTail hx₀A) (avTail hy₀A) rfl (avTail hx₀A) (avTail hy₀A)
          (v0AlphaAndE₂ (gAxIn _ List.mem_cons_self List.mem_cons_self)) (v0AlphaEqRefl _) (v0AlphaEqRefl _)
          (gAxIn (P.ptAt (.var j₀) x₀ y₀) (liftTail5 List.mem_cons_self) List.mem_cons_self))

/-- Cyclically shifts indices of a `ClosedPathSpec Γ` by `s < P.tLen` (`k ↦ (s + k) mod tLen`),
using `fv` (`P.bHi ≤ fv`) as internal quantifier variable. -/
def ClosedPathSpec.rot {Γ : List SigmaB0Form} (P : ClosedPathSpec Γ) (s : NumTerm) (fv : Nat)
    (hfv : P.bHi ≤ fv) (hs : s.maxVar < P.bHi) (hsLt : V0AlphaProof Γ [.lt s P.tLen]) :
    ClosedPathSpec Γ :=
  let binds' := pathRotBinds P fv
  let ptRot := pathRotPt P s fv
  have hBfv' : binds' fv = true := by simp [binds', pathRotBinds]
  have avTail : ∀ {t : NumTerm}, termAvoids binds' t = true → termAvoids P.bindsVar t = true :=
    fun h => termAvoids_tail (fun _ h1 => by simp [binds', pathRotBinds, h1]) _ h
  { ptAt := ptRot, n := P.n, tLen := P.tLen, bHi := fv + 1
    bindsVar := binds', bindsLt := bindsConsLt P.bindsLt hfv
    hn := Nat.lt_of_lt_of_le P.hn (by omega), ht := Nat.lt_of_lt_of_le P.ht (by omega)
    ptMaxVar := @fun N _k _x _y hN hk hx hy => by
      dsimp only [ptRot, pathRotPt]
      have hP := P.ptMaxVar (N := N) (k := .var fv) (x := _x) (y := _y)
        (by omega : P.bHi ≤ N) (by dsimp [NumTerm.maxVar]; omega) hx hy
      have ht : P.tLen.maxVar < N := Nat.lt_of_lt_of_le P.ht (by omega)
      have hsN : s.maxVar < N := Nat.lt_of_lt_of_le hs (by omega)
      exact Nat.lt_of_le_of_lt (bEx_maxVar_le (N := N - 1) (by omega) (Nat.le_sub_one_of_lt ht) (and_maxVar_le
        (or_maxVar_le
          (eq_maxVar_le (Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hsN, Nat.le_sub_one_of_lt hk⟩)
            (by dsimp [NumTerm.maxVar]; omega))
          (eq_maxVar_le (Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hsN, Nat.le_sub_one_of_lt hk⟩)
            (Nat.max_le.mpr ⟨by dsimp [NumTerm.maxVar]; omega, Nat.le_sub_one_of_lt ht⟩)))
        (Nat.le_sub_one_of_lt hP))) (by omega)
    ptNoBind := fun v t k x y hv ht => by
      have hns : numTermHasVar fv t = false := hasVar_false_of_termAvoids hBfv' t ht
      have hPs := P.ptNoBind v t (.var fv) x y (by omega) (avTail ht)
      simpa [ptRot, pathRotPt, toModP, modPNoBind, decide_eq_true (by omega : fv ≠ v), hns] using hPs
    ptNotBound := fun v k x y hv => by
      simpa [ptRot, pathRotPt, toModP, notBoundModP, decide_eq_true (by omega : fv ≠ v)] using
        P.ptNotBound v (.var fv) x y (by omega)
    ptSubstRaw := fun v t k x y hv => by
      have hslt : s.maxVar < v := Nat.lt_of_lt_of_le hs (by omega)
      have htlt : P.tLen.maxVar < v := Nat.lt_of_lt_of_le P.ht (by omega)
      dsimp only [ptRot, pathRotPt]
      simp only [bEx_substNumRaw_ne (by omega : fv ≠ v), and_substNumRaw, or_substNumRaw, eq_substNumRaw,
        add_substNum, subst_var_lt hslt, subst_var_lt htlt, substNum_var_ne (by omega : fv ≠ v),
        P.ptSubstRaw v t (.var fv) x y (by omega)]
    ptCong := fun {Γ'} k₁ x₁ y₁ k₂ x₂ y₂ hk₁ hx₁ hy₁ hk₂ hx₂ hy₂ hk hx hy hP => by
      refine pathRotUnp P s fv hfv hs k₁ x₁ y₁ hk₁ hx₁ hy₁ hP fun j _hj => ?_
      have hnb : modPNoBind fv (.var j) (toModP 2 (.and
          (.or (.eq (.add s k₂) (.var fv)) (.eq (.add s k₂) (.add (.var fv) P.tLen)))
          (P.ptAt (.var fv) x₂ y₂))) = true := by
        simpa [toModP, modPNoBind] using
          P.ptNoBind fv (.var j) (.var fv) x₂ y₂ hfv (bindsLt_var_avoids P.bindsLt (by omega))
      refine bExR' (.var j) hnb (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_
      simp only [and_substNumRaw, or_substNumRaw, eq_substNumRaw, add_substNum,
        subst_var_lt (Nat.lt_of_lt_of_le hs hfv),
        substNum_of_hasVar_false k₂ (hasVar_false_of_termAvoids hBfv' k₂ hk₂),
        substNum_var_same, subst_var_lt (Nat.lt_of_lt_of_le P.ht hfv), P.ptSubstRaw fv (.var j) (.var fv) x₂ y₂ hfv,
        substNum_of_hasVar_false x₂ (hasVar_false_of_termAvoids hBfv' x₂ hx₂),
        substNum_of_hasVar_false y₂ (hasVar_false_of_termAvoids hBfv' y₂ hy₂)]
      refine V0AlphaProof.andR _ _ ?_ ?_
      · refine v0AlphaCases (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self) ?_ ?_
        · exact V0AlphaProof.orR₁ _ _ (v0AlphaCut2 (gAxIn _ List.mem_cons_self List.mem_cons_self)
            (gWeak4 _ _ _ _ hk)
            (v0AlphaArith2 (.eq (.add s k₁) (.var j)) (.eq k₁ k₂) (.eq (.add s k₂) (.var j))
              rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L a b => by
                have u := of_decide_eq_true a; have v := of_decide_eq_true b
                dsimp only [satArithAtom, NumTerm.evalLen] at u v ⊢; exact decide_eq_true (by omega)))
        · exact V0AlphaProof.orR₂ _ _ (v0AlphaCut2 (gAxIn _ List.mem_cons_self List.mem_cons_self)
            (gWeak4 _ _ _ _ hk)
            (v0AlphaArith2 (.eq (.add s k₁) (.add (.var j) P.tLen)) (.eq k₁ k₂)
              (.eq (.add s k₂) (.add (.var j) P.tLen)) rfl rfl rfl List.mem_cons_self
              (.tail _ List.mem_cons_self) fun ρ L a b => by
                have u := of_decide_eq_true a; have v := of_decide_eq_true b
                dsimp only [satArithAtom, NumTerm.evalLen] at u v ⊢; exact decide_eq_true (by omega)))
      · exact P.ptCong (.var j) x₁ y₁ (.var j) x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
          (avTail hx₁) (avTail hy₁) (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₂) (avTail hy₂)
          (v0AlphaEqRefl _) (gWeak3 _ _ _ hx) (gWeak3 _ _ _ hy)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    ptBounds := fun {Γ' k x y} hk hx hy hP => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.le (if isY then y else x) P.n] := by
        refine pathRotUnp P s fv hfv hs k x y hk hx hy hP fun _j _hj => ?_
        cases isY
        · exact (P.ptBounds (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx) (avTail hy)
            (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).1
        · exact (P.ptBounds (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx) (avTail hy)
            (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)).2
      exact ⟨mk false, mk true⟩
    hPos := P.hPos
    elimPt := @fun _ _ sub k hkA hk hGoal => pathRotElimPt P s fv hfv hs hsLt sub k hkA hk hGoal
    uniqPt := @fun Γ' sub k x₁ y₁ x₂ y₂ hkA hx₁A hy₁A hx₂A hy₂A _hk hP1 hP2 => by
      have mk (isY : Bool) : V0AlphaProof Γ' [.eq (if isY then y₁ else x₁) (if isY then y₂ else x₂)] := by
        refine pathRotUnp P s fv hfv hs k x₁ y₁ hkA hx₁A hy₁A hP1 fun j₁ _hj₁ => ?_
        refine pathRotUnp P s fv hfv hs k x₂ y₂ hkA hx₂A hy₂A (gWeak3 _ _ _ hP2) fun j₂ _hj₂ => ?_
        let d₁ := SigmaB0Form.or (.eq (.add s k) (.var j₁)) (.eq (.add s k) (.add (.var j₁) P.tLen))
        let d₂ := SigmaB0Form.or (.eq (.add s k) (.var j₂)) (.eq (.add s k) (.add (.var j₂) P.tLen))
        let Γu := SigmaB0Form.lt (.var j₂) P.tLen :: d₂ :: P.ptAt (.var j₂) x₂ y₂ ::
          .lt (.var j₁) P.tLen :: d₁ :: P.ptAt (.var j₁) x₁ y₁ :: Γ'
        have hEqJ : V0AlphaProof Γu [.eq (.var j₂) (.var j₁)] := by
          refine v0AlphaCases (gAxIn d₂ (.tail _ List.mem_cons_self) List.mem_cons_self) ?_ ?_ <;>
            refine v0AlphaCases (gAxIn d₁ (liftTail5 List.mem_cons_self) List.mem_cons_self) ?_ ?_ <;>
            exact v0AlphaArith4 _ _ _ _ (.eq (.var j₂) (.var j₁)) rfl rfl rfl rfl rfl
              List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
              (liftTail5 List.mem_cons_self) fun ρ L a b c d => by
                have ha := of_decide_eq_true a; have hb := of_decide_eq_true b
                have hc := of_decide_eq_true c; have hd := of_decide_eq_true d
                dsimp only [satArithAtom, NumTerm.evalLen] at ha hb hc hd ⊢; exact decide_eq_true (by omega)
        have hPt2' := P.ptCong (.var j₂) x₂ y₂ (.var j₁) x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega))
          (avTail hx₂A) (avTail hy₂A) (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₂A) (avTail hy₂A)
          hEqJ (v0AlphaEqRefl _) (v0AlphaEqRefl _)
          (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        have ⟨ux, uy⟩ := @P.uniqPt Γu (fun γ h => memTail6 (sub γ h))
          (.var j₁) x₁ y₁ x₂ y₂ (bindsLt_var_avoids P.bindsLt (by omega)) (avTail hx₁A) (avTail hy₁A)
          (avTail hx₂A) (avTail hy₂A)
          (gAxIn (.lt (.var j₁) P.tLen) (memTail3 List.mem_cons_self) List.mem_cons_self)
          (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self) hPt2'
        cases isY
        · exact ux
        · exact uy
      exact ⟨mk false, mk true⟩
    distinctPt := @fun Γ' sub i j x y hiA hjA hxA hyA hi hj hNe hPi => by
      refine V0AlphaProof.negR _ ?_
      refine pathRotUnp P s fv hfv hs i x y hiA hxA hyA (V0AlphaProof.weakL _ hPi) fun j₁ _hj₁ => ?_
      refine pathRotUnp P s fv hfv hs j x y hjA hxA hyA (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self)
        fun j₂ _hj₂ => ?_
      refine v0AlphaBotPair (gAxIn (P.ptAt (.var j₂) x y) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self) ?_
      refine P.distinctPt (fun γ h => memTail7 (sub γ h))
        (.var j₁) (.var j₂) x y (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega))
        (avTail hxA) (avTail hyA) (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self)
        (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_
        (gAxIn _ (liftTail5 List.mem_cons_self) List.mem_cons_self)
      refine v0AlphaNegContra (.eq i j) (.eq (.var j₁) (.var j₂)) ?_
        (gSubsetSeq (fun _ => memTail7) (fun _ h => h) hNe)
      refine gCutSelf (.lt i P.tLen) (gSubsetSeq (fun _ => memTail8) (fun _ h => h) hi) ?_
      refine gCutSelf (.lt j P.tLen) (gSubsetSeq (fun _ => memTail9) (fun _ h => h) hj) ?_
      refine v0AlphaCases (gAxIn _ (memTail4 List.mem_cons_self) List.mem_cons_self) ?_ ?_ <;>
        refine v0AlphaCases (gAxIn _ (memTail8 List.mem_cons_self) List.mem_cons_self) ?_ ?_ <;>
        exact v0AlphaArith5 _ _ _ _ _ (.eq i j) rfl rfl rfl rfl rfl rfl
          List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
          (memTail3 List.mem_cons_self) (memTail4 List.mem_cons_self) fun ρ L u0 u1 u2 u3 u4 => by
            have h0 := of_decide_eq_true u0; have h1 := of_decide_eq_true u1
            have h2 := of_decide_eq_true u2; have h3 := of_decide_eq_true u3
            have h4 := of_decide_eq_true u4
            dsimp only [satArithAtom, NumTerm.evalLen] at h0 h1 h2 h3 h4 ⊢; exact decide_eq_true (by omega)
    stepAdj := @fun _ sub k k' x₁ y₁ x₂ y₂ hkA hk'A hx₁A hy₁A hx₂A hy₂A hk hk' hSucc hP1 hP2 =>
      pathRotStepAdj P s fv hfv hs sub k k' x₁ y₁ x₂ y₂ hkA hk'A hx₁A hy₁A hx₂A hy₂A hk hk' hSucc hP1 hP2
    hGe4 := P.hGe4
    wrapAdj := @fun _ sub k x₁ y₁ x₀ y₀ hkA hx₁A hy₁A hx₀A hy₀A hk hLast hPk hP0 =>
      pathRotWrapAdj P s fv hfv hs hsLt sub k x₁ y₁ x₀ y₀ hkA hx₁A hy₁A hx₀A hy₀A hk hLast hPk hP0 }

private def v0AlphaLet {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h : V0AlphaProof Γ [φ]) (k : V0AlphaProof Γ [φ] → V0AlphaProof Γ Δ) :
    V0AlphaProof Γ Δ :=
  k h

private theorem ite_substNum (b : Bool) (t f s : NumTerm) (v : Nat) :
    (if b then t else f).substNum v s =
      if b then t.substNum v s else f.substNum v s := by
  cases b <;> rfl

private theorem coordTerm_maxVar_le (isY : Bool) {x y : NumTerm} {N : Nat}
    (hx : x.maxVar ≤ N) (hy : y.maxVar ≤ N) :
    (if isY then y else x).maxVar ≤ N := by
  cases isY <;> assumption

private def w2 {a b : SigmaB0Form} {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: Γ) Δ := V0AlphaProof.weakL _ (V0AlphaProof.weakL _ h)
private def w4 {a b c d : SigmaB0Form} {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: Γ) Δ := V0AlphaProof.weakL _ (V0AlphaProof.weakL _ (w2 h))
private def w5 {a b c d e : SigmaB0Form} {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: e :: Γ) Δ := V0AlphaProof.weakL _ (w4 h)
private def w6 {a b c d e f : SigmaB0Form} {Γ Δ : List SigmaB0Form} (h : V0AlphaProof Γ Δ) :
    V0AlphaProof (a :: b :: c :: d :: e :: f :: Γ) Δ := V0AlphaProof.weakL _ (w5 h)

private def seqCoordIvtWit {Γ : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool)
    (a b m xb yb : NumTerm) (hbA : termAvoids P.bindsVar b = true)
    (hxbA : termAvoids P.bindsVar xb = true) (hybA : termAvoids P.bindsVar yb = true)
    (vx vy : Nat) (hvx : vx < vy) (hPb_vx : P.bHi ≤ vx) (hPb_vy : P.bHi ≤ vy)
    (hnlt : P.n.maxVar < vx) (hb_vx : b.maxVar < vx) (hb_vy : b.maxVar < vy)
    (hm_vx : m.maxVar < vx) (hm_vy : m.maxVar < vy) (hxb_vy : xb.maxVar < vy)
    (hLe : V0AlphaProof Γ [.le a b]) (hPb : V0AlphaProof Γ [P.ptAt b xb yb])
    (hCb : V0AlphaProof Γ [.lt m (if isY then yb else xb)]) :
    V0AlphaProof Γ [.and (.le a b) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt b (.var vx) (.var vy)) (.lt m (if isY then .var vy else .var vx)))))] := by
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  have hbB := P.ptBounds hbA hxbA hybA hPb
  have hnb1 : modPNoBind vx xb (toModP 2 (.bEx vy (.add P.n .one)
      (.and (P.ptAt b (.var vx) (.var vy)) (.lt m (c (.var vx) (.var vy)))))) = true := by
    have hP := P.ptNoBind vx xb b (.var vx) (.var vy) hPb_vx hxbA
    have hny := numTermHasVar_false_of_maxVar_lt xb hxb_vy
    cases isY <;> simpa [c, toModP, modPNoBind, decide_eq_true (by omega : vy ≠ vx), hny] using hP
  have hnb2 : modPNoBind vy yb (toModP 2 (.and (P.ptAt b xb (.var vy))
      (.lt m (c xb (.var vy))))) = true := by
    cases isY <;> simpa [c, toModP, modPNoBind] using P.ptNoBind vy yb b xb (.var vy) hPb_vy hybA
  have hLtXb := v0AlphaCut1 hbB.1 (v0AlphaArith1 (.le xb P.n) (.lt xb (.add P.n .one)) rfl rfl List.mem_cons_self
    fun ρ L h => by
      have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
      exact decide_eq_true (by omega))
  have hLtYb := v0AlphaCut1 hbB.2 (v0AlphaArith1 (.le yb P.n) (.lt yb (.add P.n .one)) rfl rfl List.mem_cons_self
    fun ρ L h => by
      have a := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at a ⊢
      exact decide_eq_true (by omega))
  refine V0AlphaProof.andR _ _ hLe (bExR' xb hnb1 hLtXb ?_)
  simp only [bEx_substNumRaw_ne (by omega : vy ≠ vx), add_substNum, one_substNum, subst_var_lt hnlt,
    and_substNumRaw, lt_substNumRaw, ite_substNum,
    P.ptSubstRaw vx xb b (.var vx) (.var vy) hPb_vx,
    subst_var_lt hb_vx, substNum_var_same, substNum_var_ne (by omega : vy ≠ vx),
    subst_var_lt hm_vx]
  refine bExR' yb hnb2 hLtYb ?_
  simp only [and_substNumRaw, lt_substNumRaw, ite_substNum,
    P.ptSubstRaw vy yb b xb (.var vy) hPb_vy,
    subst_var_lt hb_vy, subst_var_lt hxb_vy,
    substNum_var_same, subst_var_lt hm_vy]
  exact V0AlphaProof.andR _ _ hPb hCb

private def seqCoordIvtNegMk {Γ Γ' : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool) (a m : NumTerm)
    (x₀ vx vy u' zCheck u : Nat)
    (hvx : vx = x₀ + 1) (hvy : vy = x₀ + 2) (hx0u : x₀ + 2 < u') (huz : u' < zCheck) (hzu : zCheck + 2 < u)
    (hpn_x0 : P.n.maxVar < x₀) (ha_x0 : a.maxVar < x₀) (hm_x0 : m.maxVar < x₀) (hbhi_x0 : P.bHi < x₀)
    (hLtUU' : V0AlphaProof Γ' [.lt (.var u) (.var u')])
    (hAll : V0AlphaProof Γ' [.bAll zCheck (.var u') (.neg (.and (.le a (.var zCheck)) (.bEx vx (.add P.n .one)
      (.bEx vy (.add P.n .one) (.and (P.ptAt (.var zCheck) (.var vx) (.var vy))
        (.lt m (if isY then .var vy else .var vx)))))))]) :
    V0AlphaProof Γ' [.neg (.and (.le a (.var u)) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt (.var u) (.var vx) (.var vy)) (.lt m (if isY then .var vy else .var vx))))))] := by
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  let mkP (k : NumTerm) : SigmaB0Form :=
    .and (.le a k) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt k (.var vx) (.var vy)) (.lt m (c (.var vx) (.var vy))))))
  have hPbZ : P.bHi ≤ zCheck := by omega
  have hNeUVx : u ≠ vx := by omega
  have hNeUVy : u ≠ vy := by omega
  have hNbU : modPNoBind zCheck (.var u) (toModP 2 (.neg (mkP (.var zCheck)))) = true := by
    have hP := P.ptNoBind zCheck (.var u) (.var zCheck) (.var vx) (.var vy) hPbZ
      (bindsLt_var_avoids P.bindsLt (by omega))
    cases isY <;> simpa [mkP, c, toModP, modPNoBind, numTermHasVar, decide_eq_true (by omega : vx ≠ zCheck),
      decide_eq_true (by omega : vy ≠ zCheck), hNeUVx, hNeUVy] using hP
  have hSubEq : (SigmaB0Form.neg (mkP (.var zCheck))).substNumRaw zCheck (.var u) = .neg (mkP (.var u)) := by
    have hn : P.n.maxVar < zCheck := Nat.lt_trans hpn_x0 (by omega)
    have haZ : a.maxVar < zCheck := by omega
    have hmZ : m.maxVar < zCheck := by omega
    simp only [neg_substNumRaw, mkP, c, and_substNumRaw, le_substNumRaw, lt_substNumRaw, ite_substNum,
      bEx_substNumRaw_ne (by omega : vx ≠ zCheck), bEx_substNumRaw_ne (by omega : vy ≠ zCheck),
      add_substNum, one_substNum, subst_var_lt haZ, subst_var_lt hn,
      substNum_var_same, P.ptSubstRaw zCheck (.var u) (.var zCheck) (.var vx) (.var vy) hPbZ,
      substNum_var_ne (by omega : vx ≠ zCheck), substNum_var_ne (by omega : vy ≠ zCheck),
      subst_var_lt hmZ]
  rw [← hSubEq]
  exact v0AlphaBAllL zCheck (.var u') (.var u) (.neg (mkP (.var zCheck))) hNbU hLtUU' hAll

private def seqCoordIvtCuLeM {Γ Γ' : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool) (a m : NumTerm)
    (vx vy u xu yu : Nat) (hPb_vx : P.bHi ≤ vx) (hPb_vy : P.bHi ≤ vy) (hvx_vy : vx < vy)
    (hn_vx : P.n.maxVar < vx) (hm_vx : m.maxVar < vx) (hm_vy : m.maxVar < vy)
    (hvu : vx < u) (_hvxu : vx < xu) (hvyxu : vy < xu) (hxuyu : xu < yu) (hvyu : vy < u)
    (hPtU : P.ptAt (.var u) (.var xu) (.var yu) ∈ Γ')
    (hLeAU : V0AlphaProof Γ' [.le a (.var u)])
    (hNegMk : V0AlphaProof Γ' [.neg (.and (.le a (.var u)) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt (.var u) (.var vx) (.var vy)) (.lt m (if isY then .var vy else .var vx))))))]) :
    V0AlphaProof Γ' [.le (if isY then .var yu else .var xu) m] := by
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  have hNeUVx : u ≠ vx := Nat.ne_of_gt hvu
  have hNeUVy : u ≠ vy := Nat.ne_of_gt hvyu
  have hNeXuVy : xu ≠ vy := Nat.ne_of_gt hvyxu
  have hSp : V0AlphaProof Γ' [.or (.le (c (.var xu) (.var yu)) m) (.lt m (c (.var xu) (.var yu)))] :=
    v0AlphaCmp2 _ _ (by cases isY <;> rfl) (by cases isY <;> rfl) fun ρ L => by
      by_cases h : NumTerm.evalLen ρ L (c (.var xu) (.var yu)) ≤ NumTerm.evalLen ρ L m
      · exact .inl (by dsimp [satArithAtom]; exact decide_eq_true h)
      · exact .inr (by dsimp [satArithAtom]; exact decide_eq_true (by omega))
  refine v0AlphaCases hSp (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_
  let hPt : V0AlphaProof (.lt m (c (.var xu) (.var yu)) :: Γ') [P.ptAt (.var u) (.var xu) (.var yu)] :=
    gAxIn _ (.tail _ hPtU) List.mem_cons_self
  have huB := P.ptBounds (bindsLt_var_avoids P.bindsLt (by omega)) (bindsLt_var_avoids P.bindsLt (by omega))
    (bindsLt_var_avoids P.bindsLt (by omega)) hPt
  have hnb1 : modPNoBind vx (.var xu) (toModP 2 (.bEx vy (.add P.n .one)
      (.and (P.ptAt (.var u) (.var vx) (.var vy))
        (.lt m (c (.var vx) (.var vy)))))) = true := by
    have hP := P.ptNoBind vx (.var xu) (.var u) (.var vx) (.var vy) hPb_vx
      (bindsLt_var_avoids P.bindsLt (by omega))
    cases isY <;> simpa [c, toModP, modPNoBind, numTermHasVar, decide_eq_true (Nat.ne_of_gt hvx_vy),
      hNeXuVy] using hP
  have hnb2 : modPNoBind vy (.var yu) (toModP 2 (.and (P.ptAt (.var u) (.var xu) (.var vy))
      (.lt m (c (.var xu) (.var vy))))) = true := by
    cases isY <;> simpa [c, toModP, modPNoBind] using
      P.ptNoBind vy (.var yu) (.var u) (.var xu) (.var vy) hPb_vy (bindsLt_var_avoids P.bindsLt (by omega))
  refine v0AlphaBotPair ?_ (V0AlphaProof.weakL _ hNegMk)
  refine V0AlphaProof.andR _ _ (V0AlphaProof.weakL _ hLeAU)
    (bExR' (.var xu) hnb1 (v0AlphaCut1 huB.1 (v0AlphaArith1 (.le (.var xu) P.n)
      (.lt (.var xu) (.add P.n .one)) rfl rfl List.mem_cons_self fun ρ L h => by
        have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
        exact decide_eq_true (by omega))) ?_)
  simp only [bEx_substNumRaw_ne (Nat.ne_of_gt hvx_vy), add_substNum, one_substNum, subst_var_lt hn_vx,
    and_substNumRaw, lt_substNumRaw, ite_substNum,
    P.ptSubstRaw vx (.var xu) (.var u) (.var vx) (.var vy) hPb_vx,
    substNum_var_ne hNeUVx, substNum_var_same, substNum_var_ne (Nat.ne_of_gt hvx_vy),
    subst_var_lt hm_vx]
  refine bExR' (.var yu) hnb2 (v0AlphaCut1 huB.2 (v0AlphaArith1 (.le (.var yu) P.n)
    (.lt (.var yu) (.add P.n .one)) rfl rfl List.mem_cons_self fun ρ L h => by
      have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
      exact decide_eq_true (by omega))) ?_
  simp only [and_substNumRaw, lt_substNumRaw, ite_substNum,
    P.ptSubstRaw vy (.var yu) (.var u) (.var xu) (.var vy) hPb_vy,
    substNum_var_ne hNeUVy, substNum_var_ne hNeXuVy, substNum_var_same,
    subst_var_lt hm_vy]
  exact V0AlphaProof.andR _ _ hPt (gAxIn _ List.mem_cons_self List.mem_cons_self)

private def seqCoordIvtStepFin {Γ Γ₃ Δ : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool) (a b m : NumTerm)
    (vx vy u' zCheck xu' yu' u xu yu : Nat)
    (hΓ₃ : Γ₃ = P.ptAt (.var u) (.var xu) (.var yu) :: .lt (.var u) (.add (.var u') .one) ::
      .eq (.add .one (.var u)) (.var u') :: .le (.add a .one) (.var u') ::
      SigmaB0Form.lt (.var yu') (.add P.n .one) ::
      .and (P.ptAt (.var u') (.var xu') (.var yu'))
        (.lt m (if isY then .var yu' else .var xu')) ::
      .lt (.var xu') (.add P.n .one) :: .lt (.var u') (.add b .one) ::
      (.and (.le a (.var u')) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
        (.and (P.ptAt (.var u') (.var vx) (.var vy))
          (.lt m (if isY then .var vy else .var vx)))))) ::
      .bAll zCheck (.var u') (.neg (.and (.le a (.var zCheck)) (.bEx vx (.add P.n .one)
        (.bEx vy (.add P.n .one) (.and (P.ptAt (.var zCheck) (.var vx) (.var vy))
          (.lt m (if isY then .var vy else .var vx))))))) :: Γ)
    (hbase_u : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < u)
    (hbase_u' : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < u')
    (hbase_xu : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < xu)
    (hbase_yu : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < yu)
    (hbase_xu' : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < xu')
    (hbase_yu' : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < yu')
    (hPb_u : P.bHi ≤ u) (hPb_u' : P.bHi ≤ u') (hPb_xu : P.bHi ≤ xu) (hPb_yu : P.bHi ≤ yu)
    (hPb_xu' : P.bHi ≤ xu') (hPb_yu' : P.bHi ≤ yu')
    (hLtUT : V0AlphaProof Γ₃ [.lt (.var u) P.tLen])
    (hLtUB : V0AlphaProof Γ₃ [.lt (.var u) b]) (hLeAU : V0AlphaProof Γ₃ [.le a (.var u)])
    (hLtU' : V0AlphaProof Γ₃ [.lt (.var u') P.tLen])
    (hCuLeM : V0AlphaProof Γ₃ [.le (if isY then .var yu else .var xu) m])
    (hGoal : ∀ (u u' xu yu xu' yu' : Nat),
      let base := max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar))
      base < u → base < u' → base < xu → base < yu → base < xu' → base < yu' →
      V0AlphaProof (.lt (.var u) b :: .le a (.var u) :: .eq (.add (.var u) .one) (.var u') ::
        P.ptAt (.var u) (.var xu) (.var yu) :: P.ptAt (.var u') (.var xu') (.var yu') ::
        .eq (if isY then .var yu else .var xu) m ::
        .eq (if isY then .var yu' else .var xu') (.add m .one) :: Γ) Δ) :
    V0AlphaProof Γ₃ Δ := by
  subst hΓ₃
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  let pAnd := (P.ptAt (.var u') (.var xu') (.var yu')).and (.lt m (c (.var xu') (.var yu')))
  refine v0AlphaLet (.eq (.add (.var u) .one) (.var u')) ?_ fun hSuccU => ?_
  · exact v0AlphaArith1 (.eq (.add .one (.var u)) (.var u')) (.eq (.add (.var u) .one) (.var u')) rfl rfl
      (.tail _ (.tail _ List.mem_cons_self)) fun ρ L h => by
        have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
        exact decide_eq_true (by omega)
  refine v0AlphaLet (seqAdjTerms (.var xu) (.var yu) (.var xu') (.var yu')) ?_ fun hAdj => ?_
  · exact P.stepAdj (fun γ h => memTail10 h)
      (.var u) (.var u') (.var xu) (.var yu) (.var xu') (.var yu')
      (bindsLt_var_avoids P.bindsLt hPb_u) (bindsLt_var_avoids P.bindsLt hPb_u')
      (bindsLt_var_avoids P.bindsLt hPb_xu) (bindsLt_var_avoids P.bindsLt hPb_yu)
      (bindsLt_var_avoids P.bindsLt hPb_xu') (bindsLt_var_avoids P.bindsLt hPb_yu')
      hLtUT hLtU' hSuccU (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (w4 (v0AlphaAndE₁ (gAxIn pAnd (.tail _ List.mem_cons_self) List.mem_cons_self)))
  let hStepBd := (seqAdjStepBounds isY (.var xu) (.var yu) (.var xu') (.var yu') hAdj).2
  refine v0AlphaLet (.lt m (c (.var xu') (.var yu')))
    (w4 (v0AlphaAndE₂ (gAxIn pAnd (.tail _ List.mem_cons_self) List.mem_cons_self))) fun hLtMC => ?_
  refine v0AlphaLet (.eq (c (.var xu) (.var yu)) m) ?_ fun hCuEq => ?_
  · exact v0AlphaCut3 hCuLeM hLtMC hStepBd (v0AlphaArith3 (.le (c (.var xu) (.var yu)) m)
      (.lt m (c (.var xu') (.var yu'))) (.le (c (.var xu') (.var yu')) (.add (c (.var xu) (.var yu)) .one))
      (.eq (c (.var xu) (.var yu)) m)
      (by cases isY <;> rfl) (by cases isY <;> rfl) (by cases isY <;> rfl) (by cases isY <;> rfl)
      List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
      fun ρ L a1 a2 a3 => by
        cases isY <;> (
          have h1 := of_decide_eq_true a1; have h2 := of_decide_eq_true a2; have h3 := of_decide_eq_true a3
          dsimp only [c, satArithAtom, NumTerm.evalLen] at h1 h2 h3 ⊢; exact decide_eq_true (by omega)))
  refine v0AlphaLet (.eq (c (.var xu') (.var yu')) (.add m .one)) ?_ fun hCu'Eq => ?_
  · exact v0AlphaCut3 hCuLeM hLtMC hStepBd (v0AlphaArith3 (.le (c (.var xu) (.var yu)) m)
      (.lt m (c (.var xu') (.var yu'))) (.le (c (.var xu') (.var yu')) (.add (c (.var xu) (.var yu)) .one))
      (.eq (c (.var xu') (.var yu')) (.add m .one))
      (by cases isY <;> rfl) (by cases isY <;> rfl) (by cases isY <;> rfl) (by cases isY <;> rfl)
      List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
      fun ρ L a1 a2 a3 => by
        cases isY <;> (
          have h1 := of_decide_eq_true a1; have h2 := of_decide_eq_true a2; have h3 := of_decide_eq_true a3
          dsimp only [c, satArithAtom, NumTerm.evalLen] at h1 h2 h3 ⊢; exact decide_eq_true (by omega)))
  refine gCutSelf (.lt (.var u) b) hLtUB ?_
  refine gCutSelf (.le a (.var u)) (V0AlphaProof.weakL _ hLeAU) ?_
  refine gCutSelf (.eq (.add (.var u) .one) (.var u')) (w2 hSuccU) ?_
  refine gCutSelf (P.ptAt (.var u) (.var xu) (.var yu))
    (gAxIn (P.ptAt (.var u) (.var xu) (.var yu)) (memTail3 List.mem_cons_self) List.mem_cons_self) ?_
  refine gCutSelf (P.ptAt (.var u') (.var xu') (.var yu'))
    (v0AlphaAndE₁ (gAxIn pAnd (memTail9 List.mem_cons_self) List.mem_cons_self)) ?_
  refine gCutSelf (.eq (c (.var xu) (.var yu)) m) (w5 hCuEq) ?_
  refine gCutSelf (.eq (c (.var xu') (.var yu')) (.add m .one)) (w6 hCu'Eq) ?_
  exact gSubsetSeq (fun _ h => by
    rcases List.mem_cons.mp h with rfl | h1; · exact memTail6 List.mem_cons_self
    rcases List.mem_cons.mp h1 with rfl | h2; · exact liftTail5 List.mem_cons_self
    rcases List.mem_cons.mp h2 with rfl | h3; · exact memTail4 List.mem_cons_self
    rcases List.mem_cons.mp h3 with rfl | h4; · exact memTail3 List.mem_cons_self
    rcases List.mem_cons.mp h4 with rfl | h5; · exact .tail _ (.tail _ List.mem_cons_self)
    rcases List.mem_cons.mp h5 with rfl | h6; · exact .tail _ List.mem_cons_self
    rcases List.mem_cons.mp h6 with rfl | h7; · exact List.mem_cons_self
    exact memTail10 (memTail7 h7)) (fun _ h => h)
    (hGoal u u' xu yu xu' yu' hbase_u hbase_u' hbase_xu hbase_yu hbase_xu' hbase_yu')

private def seqCoordIvtStep {Γ Δ : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool) (a b m : NumTerm)
    (x₀ vx vy u' zCheck xu' yu' : Nat)
    (hx₀ : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < x₀)
    (hvx : vx = x₀ + 1) (hvy : vy = x₀ + 2) (hx0u : x₀ + 2 < u') (huz : u' < zCheck)
    (hxu' : xu' = zCheck + 1) (hyu' : yu' = zCheck + 2) (hBLt : V0AlphaProof Γ [.lt b P.tLen])
    (hLtU' : V0AlphaProof
      (SigmaB0Form.lt (.var yu') (.add P.n .one) ::
        .and (P.ptAt (.var u') (.var xu') (.var yu'))
          (.lt m (if isY then .var yu' else .var xu')) ::
        .lt (.var xu') (.add P.n .one) :: .lt (.var u') (.add b .one) ::
        (.and (.le a (.var u')) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
          (.and (P.ptAt (.var u') (.var vx) (.var vy))
            (.lt m (if isY then .var vy else .var vx)))))) ::
        .bAll zCheck (.var u') (.neg (.and (.le a (.var zCheck)) (.bEx vx (.add P.n .one)
          (.bEx vy (.add P.n .one) (.and (P.ptAt (.var zCheck) (.var vx) (.var vy))
            (.lt m (if isY then .var vy else .var vx))))))) :: Γ)
      [.lt (.var u') P.tLen])
    (hGoal : ∀ (u u' xu yu xu' yu' : Nat),
      let base := max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar))
      base < u → base < u' → base < xu → base < yu → base < xu' → base < yu' →
      V0AlphaProof (.lt (.var u) b :: .le a (.var u) :: .eq (.add (.var u) .one) (.var u') ::
        P.ptAt (.var u) (.var xu) (.var yu) :: P.ptAt (.var u') (.var xu') (.var yu') ::
        .eq (if isY then .var yu else .var xu) m ::
        .eq (if isY then .var yu' else .var xu') (.add m .one) :: Γ) Δ) :
    V0AlphaProof
      (.le (.add a .one) (.var u') :: SigmaB0Form.lt (.var yu') (.add P.n .one) ::
        .and (P.ptAt (.var u') (.var xu') (.var yu'))
          (.lt m (if isY then .var yu' else .var xu')) ::
        .lt (.var xu') (.add P.n .one) :: .lt (.var u') (.add b .one) ::
        (.and (.le a (.var u')) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
          (.and (P.ptAt (.var u') (.var vx) (.var vy))
            (.lt m (if isY then .var vy else .var vx)))))) ::
        .bAll zCheck (.var u') (.neg (.and (.le a (.var zCheck)) (.bEx vx (.add P.n .one)
          (.bEx vy (.add P.n .one) (.and (P.ptAt (.var zCheck) (.var vx) (.var vy))
            (.lt m (if isY then .var vy else .var vx))))))) :: Γ) Δ := by
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  let mkP (k : NumTerm) : SigmaB0Form :=
    .and (.le a k) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt k (.var vx) (.var vy)) (.lt m (c (.var vx) (.var vy))))))
  have hpn_x0 : P.n.maxVar < x₀ := Nat.lt_of_lt_of_le P.hn (Nat.le_of_lt
    (Nat.lt_of_le_of_lt ((Nat.le_max_left P.bHi _).trans (Nat.le_max_right _ _)) hx₀))
  have hbhi_x0 : P.bHi < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_left P.bHi _).trans (Nat.le_max_right _ _)) hx₀
  have ha_x0 : a.maxVar < x₀ :=
    Nat.lt_of_le_of_lt (((Nat.le_max_left a.maxVar b.maxVar).trans (Nat.le_max_left _ _)).trans
      ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _))) hx₀
  have hm_x0 : m.maxVar < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_right _ m.maxVar).trans
      ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _))) hx₀
  have hPb_vx : P.bHi ≤ vx := Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hbhi_x0) hvx.symm)
  have hPb_vy : P.bHi ≤ vy := Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hbhi_x0)) hvy.symm)
  have hm_vx : m.maxVar < vx := Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hm_x0) hvx.symm
  have hm_vy : m.maxVar < vy := Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hm_x0)) hvy.symm
  have hvx_vy : vx < vy := by omega
  have hbase_le_x0 : ∀ t, x₀ < t →
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar)) < t :=
    fun _ ht => Nat.lt_trans hx₀ ht
  have hx0_u' : x₀ < u' := Nat.lt_trans (Nat.lt_succ_of_lt (Nat.lt_succ_self x₀)) hx0u
  have hx0_xu' : x₀ < xu' := Nat.lt_trans hx0_u' (by omega)
  have hx0_yu' : x₀ < yu' := Nat.lt_trans hx0_xu' (by omega)
  refine v0AlphaDiffWitAbove yu' (.var u') .one ?_ fun u _hu => ?_
  · exact v0AlphaCut1 (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (v0AlphaArith1 (.le (.add a .one) (.var u')) (.le .one (.var u')) rfl rfl List.mem_cons_self
        fun ρ L h => by
          have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
          exact decide_eq_true (by omega))
  refine v0AlphaLet (.lt (.var u) (.var u')) ?_ fun hLtUU' => ?_
  · exact v0AlphaArith1 (.eq (.add .one (.var u)) (.var u')) (.lt (.var u) (.var u')) rfl rfl
      (.tail _ List.mem_cons_self) fun ρ L h => by
        have ha := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at ha ⊢
        exact decide_eq_true (by omega)
  refine v0AlphaLet (.lt (.var u) b) ?_ fun hLtUB => ?_
  · exact v0AlphaCut2 hLtUU' (gAxIn _ (memTail6 List.mem_cons_self) List.mem_cons_self)
      (v0AlphaArith2 (.lt (.var u) (.var u')) (.lt (.var u') (.add b .one)) (.lt (.var u) b) rfl rfl rfl
        List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u1 u2 => by
          have h1 := of_decide_eq_true u1; have h2 := of_decide_eq_true u2
          dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢; exact decide_eq_true (by omega))
  refine v0AlphaLet (.lt (.var u) P.tLen) ?_ fun hLtUT => ?_
  · exact v0AlphaCut2 hLtUB (gSubsetSeq (fun _ h => memTail9 h) (fun _ h => h) hBLt)
      (v0AlphaArith2 (.lt (.var u) b) (.lt b P.tLen) (.lt (.var u) P.tLen) rfl rfl rfl
        List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u1 u2 => by
          have h1 := of_decide_eq_true u1; have h2 := of_decide_eq_true u2
          dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢; exact decide_eq_true (by omega))
  refine v0AlphaLet (.le a (.var u)) ?_ fun hLeAU => ?_
  · exact v0AlphaCut2 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
      (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
      (v0AlphaArith2 (.eq (.add .one (.var u)) (.var u')) (.le (.add a .one) (.var u')) (.le a (.var u))
        rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u1 u2 => by
          have h1 := of_decide_eq_true u1; have h2 := of_decide_eq_true u2
          dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢; exact decide_eq_true (by omega))
  refine pathElimPtAbove P (fun γ h => memTail9 h) u (.var u)
    (bindsLt_var_avoids P.bindsLt (by omega)) hLtUT fun xu yu hxu hyu => ?_
  have hyu'_u : yu' < u := Nat.lt_of_le_of_lt ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)) _hu
  have hzu : zCheck + 2 < u := hyu'.symm ▸ hyu'_u
  have hvy_u : vy < u := by omega
  have hvx_u : vx < u := Nat.lt_trans hvx_vy hvy_u
  have hvy_xu : vy < xu := by
    have h1 : vy < u := hvy_u
    have h2 : u < xu := Nat.lt_of_le_of_lt (by simp [NumTerm.maxVar]) hxu
    exact Nat.lt_trans h1 h2
  have hvx_xu : vx < xu := Nat.lt_trans hvx_vy hvy_xu
  have hx0_u : x₀ < u := Nat.lt_trans hx0_u' (by omega)
  have hx0_xu : x₀ < xu := Nat.lt_trans hx0_u (Nat.lt_of_le_of_lt (by simp [NumTerm.maxVar]) hxu)
  have hx0_yu : x₀ < yu := Nat.lt_trans hx0_xu hyu
  refine v0AlphaLet (.neg (mkP (.var u))) ?_ fun hNegMk => ?_
  · exact seqCoordIvtNegMk P isY a m x₀ vx vy u' zCheck u hvx hvy hx0u huz hzu
      hpn_x0 ha_x0 hm_x0 hbhi_x0 (V0AlphaProof.weakL _ hLtUU')
      (gAxIn (.bAll zCheck (.var u') (.neg (mkP (.var zCheck)))) (memTail9 List.mem_cons_self) List.mem_cons_self)
  refine v0AlphaLet (.le (c (.var xu) (.var yu)) m) ?_ fun hCuLeM => ?_
  · exact seqCoordIvtCuLeM P isY a m vx vy u xu yu hPb_vx hPb_vy hvx_vy
      (Nat.lt_of_lt_of_le P.hn hPb_vx) hm_vx hm_vy hvx_u hvx_xu hvy_xu hyu hvy_u
      List.mem_cons_self (V0AlphaProof.weakL _ hLeAU) hNegMk
  exact seqCoordIvtStepFin P isY a b m vx vy u' zCheck xu' yu' u xu yu rfl
    (hbase_le_x0 u hx0_u) (hbase_le_x0 u' hx0_u') (hbase_le_x0 xu hx0_xu)
    (hbase_le_x0 yu hx0_yu) (hbase_le_x0 xu' hx0_xu') (hbase_le_x0 yu' hx0_yu')
    (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_u)) (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_u'))
    (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_xu)) (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_yu))
    (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_xu')) (Nat.le_of_lt (Nat.lt_trans hbhi_x0 hx0_yu'))
    (V0AlphaProof.weakL _ hLtUT) (V0AlphaProof.weakL _ hLtUB) (V0AlphaProof.weakL _ hLeAU)
    (w4 hLtU') hCuLeM hGoal

/-- Discrete upward intermediate value theorem on `PathSpec Γ`: given `a ≤ b < P.tLen` with
coordinate `isY` (`x` or `y`) satisfying `c(a) ≤ m < c(b)`, finds an adjacent crossing
`a ≤ u < b`, `u + 1 = u'` where `c(u) = m` and `c(u') = m + 1`. -/
def seq_coord_ivt {Γ Δ : List SigmaB0Form} (P : PathSpec Γ) (isY : Bool) (a b m xa ya xb yb : NumTerm)
    (haA : termAvoids P.bindsVar a = true) (hbA : termAvoids P.bindsVar b = true)
    (_hmA : termAvoids P.bindsVar m = true) (hxaA : termAvoids P.bindsVar xa = true)
    (hyaA : termAvoids P.bindsVar ya = true) (hxbA : termAvoids P.bindsVar xb = true)
    (hybA : termAvoids P.bindsVar yb = true) (hLe : V0AlphaProof Γ [.le a b])
    (hBLt : V0AlphaProof Γ [.lt b P.tLen]) (hPa : V0AlphaProof Γ [P.ptAt a xa ya])
    (hPb : V0AlphaProof Γ [P.ptAt b xb yb]) (hCa : V0AlphaProof Γ [.le (if isY then ya else xa) m])
    (hCb : V0AlphaProof Γ [.lt m (if isY then yb else xb)])
    (hGoal : ∀ (u u' xu yu xu' yu' : Nat),
      let base := max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar) m.maxVar))
      base < u → base < u' → base < xu → base < yu → base < xu' → base < yu' →
      V0AlphaProof (.lt (.var u) b :: .le a (.var u) :: .eq (.add (.var u) .one) (.var u') ::
        P.ptAt (.var u) (.var xu) (.var yu) :: P.ptAt (.var u') (.var xu') (.var yu') ::
        .eq (if isY then .var yu else .var xu) m ::
        .eq (if isY then .var yu' else .var xu') (.add m .one) :: Γ) Δ) :
    V0AlphaProof Γ Δ := by
  let c (x y : NumTerm) : NumTerm := if isY then y else x
  let tBound := max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi
    (max (max a.maxVar b.maxVar) (max m.maxVar (max (max xa.maxVar ya.maxVar) (max xb.maxVar yb.maxVar))))) + 1
  rcases (⟨tBound, rfl⟩ : Σ' x₀ : Nat, x₀ = tBound) with ⟨x₀, hx₀eq⟩
  have hx₀ : max (max (listMaxVar Γ) (listMaxVar Δ)) (max P.bHi (max (max a.maxVar b.maxVar)
      (max m.maxVar (max (max xa.maxVar ya.maxVar) (max xb.maxVar yb.maxVar))))) < x₀ := by
    rw [hx₀eq]; dsimp only [tBound]; omega
  have hΓ_x0 : listMaxVar Γ < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_left (listMaxVar Γ) (listMaxVar Δ)).trans (Nat.le_max_left _ _)) hx₀
  have hΔ_x0 : listMaxVar Δ < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_right (listMaxVar Γ) (listMaxVar Δ)).trans (Nat.le_max_left _ _)) hx₀
  have hbhi_x0 : P.bHi < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_left P.bHi _).trans (Nat.le_max_right _ _)) hx₀
  have ha_x0 : a.maxVar < x₀ :=
    Nat.lt_of_le_of_lt (((Nat.le_max_left a.maxVar b.maxVar).trans (Nat.le_max_left _ _)).trans
      ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _))) hx₀
  have hb_x0 : b.maxVar < x₀ :=
    Nat.lt_of_le_of_lt (((Nat.le_max_right a.maxVar b.maxVar).trans (Nat.le_max_left _ _)).trans
      ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _))) hx₀
  have hm_x0 : m.maxVar < x₀ :=
    Nat.lt_of_le_of_lt (((Nat.le_max_left m.maxVar _).trans (Nat.le_max_right (max a.maxVar b.maxVar) _)).trans
      ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _))) hx₀
  have hpn_x0 : P.n.maxVar < x₀ := Nat.lt_of_lt_of_le P.hn (Nat.le_of_lt hbhi_x0)
  have hXY_x0 : max (max xa.maxVar ya.maxVar) (max xb.maxVar yb.maxVar) < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_right m.maxVar _).trans
      ((Nat.le_max_right (max a.maxVar b.maxVar) _).trans
        ((Nat.le_max_right P.bHi _).trans (Nat.le_max_right _ _)))) hx₀
  have hxa_x0 : xa.maxVar < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_left xa.maxVar ya.maxVar).trans (Nat.le_max_left _ _)) hXY_x0
  have hya_x0 : ya.maxVar < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_right xa.maxVar ya.maxVar).trans (Nat.le_max_left _ _)) hXY_x0
  have hxb_x0 : xb.maxVar < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_left xb.maxVar yb.maxVar).trans (Nat.le_max_right _ _)) hXY_x0
  have hyb_x0 : yb.maxVar < x₀ :=
    Nat.lt_of_le_of_lt ((Nat.le_max_right xb.maxVar yb.maxVar).trans (Nat.le_max_right _ _)) hXY_x0
  let vx := x₀ + 1; let vy := x₀ + 2
  let mkP (k : NumTerm) : SigmaB0Form :=
    .and (.le a k) (.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt k (.var vx) (.var vy)) (.lt m (c (.var vx) (.var vy))))))
  have hNbX : notBoundModP x₀ (toModP 2 (mkP (.var x₀))) = true := by
    have hP := P.ptNotBound x₀ (.var x₀) (.var vx) (.var vy) (by omega)
    cases isY <;> simpa [mkP, c, toModP, notBoundModP, decide_eq_true (by omega : vx ≠ x₀),
      decide_eq_true (by omega : vy ≠ x₀)] using hP
  have hNbWit : modPNoBind x₀ b (toModP 2 (mkP (.var x₀))) = true := by
    have hP := P.ptNoBind x₀ b (.var x₀) (.var vx) (.var vy) (by omega) hbA
    have hnx := numTermHasVar_false_of_maxVar_lt b (by omega : b.maxVar < vx)
    have hny := numTermHasVar_false_of_maxVar_lt b (by omega : b.maxVar < vy)
    cases isY <;> simpa [mkP, c, toModP, modPNoBind, decide_eq_true (by omega : vx ≠ x₀),
      decide_eq_true (by omega : vy ≠ x₀), hnx, hny] using hP
  have hEqSub : ∀ (s : NumTerm), (mkP (.var x₀)).substNumRaw x₀ s = mkP s := fun s => by
    simp only [mkP, c, and_substNumRaw, le_substNumRaw, lt_substNumRaw, ite_substNum,
      bEx_substNumRaw_ne (by omega : vx ≠ x₀), bEx_substNumRaw_ne (by omega : vy ≠ x₀), add_substNum,
      one_substNum, subst_var_lt ha_x0, subst_var_lt hpn_x0, substNum_var_same,
      P.ptSubstRaw x₀ s (.var x₀) (.var vx) (.var vy) (by omega), substNum_var_ne (by omega : vx ≠ x₀),
      substNum_var_ne (by omega : vy ≠ x₀), subst_var_lt hm_x0]
  have hBLt' : V0AlphaProof Γ [.lt b (.add b .one)] :=
    gSubsetSeq (fun _ h => by cases h) (fun _ h => h) (v0AlphaArith0 (.lt b (.add b .one)) rfl
      fun ρ L => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
  have hPb_vx : P.bHi ≤ vx := Nat.le_of_lt (Nat.lt_trans hbhi_x0 (Nat.lt_succ_self x₀))
  have hPb_vy : P.bHi ≤ vy := Nat.le_trans hPb_vx (Nat.le_succ vx)
  have hb_vx : b.maxVar < vx := Nat.lt_trans hb_x0 (Nat.lt_succ_self x₀)
  have hb_vy : b.maxVar < vy := Nat.lt_trans hb_vx (Nat.lt_succ_self vx)
  have hm_vx : m.maxVar < vx := Nat.lt_trans hm_x0 (Nat.lt_succ_self x₀)
  have hm_vy : m.maxVar < vy := Nat.lt_trans hm_vx (Nat.lt_succ_self vx)
  have hxb_vy : xb.maxVar < vy := Nat.lt_trans (Nat.lt_trans hxb_x0 (Nat.lt_succ_self x₀)) (Nat.lt_succ_self vx)
  have hWit : V0AlphaProof Γ [mkP b] := seqCoordIvtWit P isY a b m xb yb hbA hxbA hybA vx vy (by omega)
    hPb_vx hPb_vy (Nat.lt_trans hpn_x0 (by omega)) hb_vx hb_vy hm_vx hm_vy hxb_vy hLe hPb hCb
  refine v0AlphaMinWitFun x₀ (.add b .one) b mkP hNbX hNbWit (hEqSub b)
    (fun v _ => hEqSub (.var v)) hBLt' hWit fun u' zCheck hu' hz => ?_
  refine gCutSelf _ (v0AlphaAndE₂ (gAxIn (mkP (.var u')) (.tail _ List.mem_cons_self) List.mem_cons_self)) ?_
  let xu' := zCheck + 1; let yu' := zCheck + 2
  have hX0u : x₀ + 2 < u' := by
    have hMkLe : x₀ + 2 ≤ (mkP (.var x₀)).maxVar := by
      dsimp only [mkP, c, vy, vx, SigmaB0Form.maxVar, NumTerm.maxVar]; cases isY <;> omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans hMkLe (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hu'
  have hm_xu' : m.maxVar < xu' := Nat.lt_trans hm_x0 (by omega : x₀ < xu')
  have hm_yu' : m.maxVar < yu' := Nat.lt_trans hm_x0 (by omega : x₀ < yu')
  have hEx1MV : (SigmaB0Form.bEx vx (.add P.n .one) (.bEx vy (.add P.n .one)
      (.and (P.ptAt (.var u') (.var vx) (.var vy)) (.lt m (c (.var vx) (.var vy)))))).maxVar ≤ u' := by
    have hP1 := P.ptMaxVar (N := u' + 1) (k := .var u') (x := .var vx) (y := .var vy)
      (by omega : P.bHi ≤ u' + 1) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
    have hnu : P.n.maxVar ≤ u' := Nat.le_of_lt (Nat.lt_trans hpn_x0 (by omega))
    have hmu : m.maxVar ≤ u' := Nat.le_of_lt (Nat.lt_trans hm_x0 (by omega))
    have hcU : (c (.var vx) (.var vy)).maxVar ≤ u' :=
      coordTerm_maxVar_le isY (by dsimp [NumTerm.maxVar, vx]; omega) (by dsimp [NumTerm.maxVar, vy]; omega)
    exact bEx_maxVar_le (N := u') (by omega) (add_one_maxVar_le hnu)
      (bEx_maxVar_le (N := u') (by omega) (add_one_maxVar_le hnu)
        (and_maxVar_le (Nat.le_of_lt_succ hP1) (lt_maxVar_le hmu hcU)))
  have hmkU : (mkP (.var u')).maxVar ≤ u' :=
    and_maxVar_le (Nat.max_le.mpr ⟨Nat.le_of_lt (Nat.lt_trans ha_x0 (by omega)),
      by dsimp [NumTerm.maxVar]; exact Nat.le_refl u'⟩) hEx1MV
  have hmkZ : (mkP (.var zCheck)).maxVar ≤ zCheck := by
    have hP1 := P.ptMaxVar (N := zCheck + 1) (k := .var zCheck) (x := .var vx) (y := .var vy)
      (by omega : P.bHi ≤ zCheck + 1) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
    have hnz : P.n.maxVar ≤ zCheck := Nat.le_of_lt (Nat.lt_trans hpn_x0 (by omega))
    have hmz : m.maxVar ≤ zCheck := Nat.le_of_lt (Nat.lt_trans hm_x0 (by omega))
    have haz : a.maxVar ≤ zCheck := Nat.le_of_lt (Nat.lt_trans ha_x0 (by omega))
    have hcZ : (c (.var vx) (.var vy)).maxVar ≤ zCheck :=
      coordTerm_maxVar_le isY (by dsimp [NumTerm.maxVar, vx]; omega) (by dsimp [NumTerm.maxVar, vy]; omega)
    exact and_maxVar_le (Nat.max_le.mpr ⟨haz, by dsimp [NumTerm.maxVar]; omega⟩)
      (bEx_maxVar_le (N := zCheck) (by omega) (add_one_maxVar_le hnz)
        (bEx_maxVar_le (N := zCheck) (by omega) (add_one_maxVar_le hnz)
          (and_maxVar_le (Nat.le_of_lt_succ hP1) (lt_maxVar_le hmz hcZ))))
  have hLtUB1MV : (SigmaB0Form.lt (.var u') (.add b .one)).maxVar ≤ u' :=
    lt_maxVar_le (by dsimp [NumTerm.maxVar]; omega)
      (add_one_maxVar_le (Nat.le_of_lt (Nat.lt_trans hb_x0 (by omega))))
  have hBAllMV : (SigmaB0Form.bAll zCheck (.var u') (.neg (mkP (.var zCheck)))).maxVar ≤ max u' zCheck :=
    bAll_maxVar_le (N := max u' zCheck) (Nat.le_max_right _ _) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp only [SigmaB0Form.maxVar]; exact Nat.le_trans hmkZ (Nat.le_max_right u' zCheck))
  refine bExL' xu' (by
    iterate 3 rw [listMaxVar_cons]
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hEx1MV (by omega),
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hLtUB1MV (by omega),
        Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hmkU (by omega),
          Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hBAllMV (by omega), Nat.lt_trans hΓ_x0 (by omega)⟩⟩⟩⟩,
      Nat.lt_trans hΔ_x0 (by omega)⟩) ?_
  have hnltX : P.n.maxVar < vx := Nat.lt_trans hpn_x0 (by omega)
  simp only [bEx_substNumRaw_ne (by omega : vy ≠ vx), add_substNum, one_substNum, subst_var_lt hnltX,
    and_substNumRaw, lt_substNumRaw, c, ite_substNum,
    P.ptSubstRaw vx (.var xu') (.var u') (.var vx) (.var vy) hPb_vx,
    substNum_var_ne (by omega : u' ≠ vx), substNum_var_same, substNum_var_ne (by omega : vy ≠ vx),
    subst_var_lt hm_vx]
  refine gSwap01 ?_
  refine bExL' yu' (by
    have hP1 := P.ptMaxVar (N := xu' + 1) (k := .var u') (x := .var xu') (y := .var vy)
      (by omega : P.bHi ≤ xu' + 1) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
    have hnx' : P.n.maxVar < xu' + 1 := Nat.lt_trans hpn_x0 (by omega)
    have hcMV : (c (.var xu') (.var vy)).maxVar ≤ xu' :=
      coordTerm_maxVar_le isY (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar, vy]; omega)
    have hmBody : (SigmaB0Form.bEx vy (.add P.n .one) (.and (P.ptAt (.var u') (.var xu') (.var vy))
        (.lt m (c (.var xu') (.var vy))))).maxVar < yu' := Nat.lt_succ_of_le
      (bEx_maxVar_le (N := xu') (by omega) (add_one_maxVar_le (Nat.le_of_lt_succ hnx'))
        (and_maxVar_le (N := xu') (Nat.le_of_lt_succ hP1)
          (lt_maxVar_le (N := xu') (Nat.le_of_lt hm_xu') hcMV)))
    have hlt1 : (SigmaB0Form.lt (.var xu') (.add P.n .one)).maxVar < yu' :=
      Nat.lt_succ_of_le (lt_maxVar_le (N := xu') (by dsimp [NumTerm.maxVar]; omega)
        (add_one_maxVar_le (Nat.le_of_lt_succ hnx')))
    iterate 3 rw [listMaxVar_cons]
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hmBody, Nat.max_lt.mpr ⟨hlt1,
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hLtUB1MV (by omega),
        Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hmkU (by omega),
          Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hBAllMV (by omega), Nat.lt_trans hΓ_x0 (by omega)⟩⟩⟩⟩⟩,
      Nat.lt_trans hΔ_x0 (by omega)⟩) ?_
  simp only [and_substNumRaw, lt_substNumRaw, ite_substNum,
    P.ptSubstRaw vy (.var yu') (.var u') (.var xu') (.var vy) hPb_vy,
    substNum_var_ne (by omega : u' ≠ vy), substNum_var_ne (by omega : xu' ≠ vy), substNum_var_same,
    subst_var_lt hm_vy]
  refine v0AlphaLet (.lt (.var u') P.tLen) ?_ fun hLtU' => ?_
  · exact v0AlphaCut2 (gAxIn _ (memTail3 List.mem_cons_self) List.mem_cons_self)
      (gSubsetSeq (fun _ h => memTail6 h) (fun _ h => h) hBLt)
      (v0AlphaArith2 (.lt (.var u') (.add b .one)) (.lt b P.tLen) (.lt (.var u') P.tLen) rfl rfl rfl
        List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u1 u2 => by
          have a := of_decide_eq_true u1; have b' := of_decide_eq_true u2
          dsimp only [satArithAtom, NumTerm.evalLen] at a b' ⊢; exact decide_eq_true (by omega))
  refine @v0AlphaCases _ _ (.eq a (.var u')) (.le (.add a .one) (.var u')) ?_ ?_ ?_
  · refine v0AlphaOrOfList2 (gCutSelf (.le a (.var u'))
      (v0AlphaAndE₁ (gAxIn (mkP (.var u')) (memTail4 List.mem_cons_self) List.mem_cons_self))
      (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => h)
        (v0AlphaArith [.le a (.var u')] [.eq a (.var u'), .le (.add a .one) (.var u')]
          (fun _ h => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                         rcases h with rfl | rfl | rfl <;> rfl)
          fun ρ L hΓ => by
            have ha := of_decide_eq_true (hΓ _ List.mem_cons_self)
            dsimp only [satArithAtom, NumTerm.evalLen] at ha
            by_cases he : NumTerm.evalLen ρ L a = ρ u'
            · exact ⟨_, List.mem_cons_self, by dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true he⟩
            · exact ⟨_, .tail _ List.mem_cons_self, by
                dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))
  · refine v0AlphaLet (P.ptAt (.var u') (.var xu') (.var yu'))
      (V0AlphaProof.weakL _ (v0AlphaAndE₁ (gAxIn ((P.ptAt (.var u') (.var xu') (.var yu')).and
        (.lt m (c (.var xu') (.var yu')))) (.tail _ List.mem_cons_self) List.mem_cons_self))) fun hPtU'_orig => ?_
    have uniq := P.uniqPt (Γ' := .eq a (.var u') :: .lt (.var yu') (.add P.n .one) ::
        (.and (P.ptAt (.var u') (.var xu') (.var yu')) (.lt m (c (.var xu') (.var yu')))) ::
        .lt (.var xu') (.add P.n .one) :: .lt (.var u') (.add b .one) :: mkP (.var u') ::
        .bAll zCheck (.var u') (.neg (mkP (.var zCheck))) :: Γ) (fun γ h => memTail7 h)
      a (.var xu') (.var yu') xa ya haA (bindsLt_var_avoids P.bindsLt (by omega))
      (bindsLt_var_avoids P.bindsLt (by omega)) hxaA hyaA
      (v0AlphaCut2 (gAxIn _ List.mem_cons_self List.mem_cons_self) (V0AlphaProof.weakL _ hLtU')
        (v0AlphaArith2 (.eq a (.var u')) (.lt (.var u') P.tLen) (.lt a P.tLen) rfl rfl rfl
          List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L u1 u2 => by
            have h1 := of_decide_eq_true u1; have h2 := of_decide_eq_true u2
            dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢; exact decide_eq_true (by omega)))
      (P.ptCong (.var u') (.var xu') (.var yu') a (.var xu') (.var yu')
        (bindsLt_var_avoids P.bindsLt (by omega)) (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega)) haA (bindsLt_var_avoids P.bindsLt (by omega))
        (bindsLt_var_avoids P.bindsLt (by omega)) (seqEqSym _ _ (gAxIn _ List.mem_cons_self List.mem_cons_self))
        (v0AlphaEqRefl _) (v0AlphaEqRefl _) hPtU'_orig)
      (gSubsetSeq (fun _ h => memTail7 h) (fun _ h => h) hPa)
    refine v0AlphaLet (.eq (c (.var xu') (.var yu')) (c xa ya)) ?_ fun hEqC => ?_
    · cases isY
      · exact uniq.1
      · exact uniq.2
    refine v0AlphaLet (.lt m (c (.var xu') (.var yu')))
      (V0AlphaProof.weakL _ (v0AlphaAndE₂ (gAxIn ((P.ptAt (.var u') (.var xu') (.var yu')).and
        (.lt m (c (.var xu') (.var yu')))) (.tail _ List.mem_cons_self) List.mem_cons_self))) fun hLtMC => ?_
    exact v0AlphaZeroLtBot (v0AlphaCut3 hEqC hLtMC (gSubsetSeq (fun _ h => memTail7 h) (fun _ h => h) hCa)
      (v0AlphaArith3 (.eq (c (.var xu') (.var yu')) (c xa ya))
        (.lt m (c (.var xu') (.var yu'))) (.le (c xa ya) m) (.lt .zero .zero)
        (by cases isY <;> rfl) (by cases isY <;> rfl) (by cases isY <;> rfl) rfl
        List.mem_cons_self (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
        fun ρ L a1 a2 a3 => by
          cases isY <;> (
            have h1 := of_decide_eq_true a1; have h2 := of_decide_eq_true a2; have h3 := of_decide_eq_true a3
            simp only [c, Bool.false_eq_true, ↓reduceIte, NumTerm.evalLen] at h1 h2 h3; omega)))
  · exact seqCoordIvtStep P isY a b m x₀ vx vy u' zCheck xu' yu'
      (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hΓ_x0, hΔ_x0⟩,
        Nat.max_lt.mpr ⟨hbhi_x0, Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨ha_x0, hb_x0⟩, hm_x0⟩⟩⟩)
      rfl rfl hX0u hz rfl rfl hBLt hLtU' hGoal

/-! ## Section 5: `STCONN`/`STSEQ` Formulations and `[NC10-E3]`/`[NC10-E4]` Errata Witnesses -/

/-- Set-of-edges connectivity predicate of color `c` (`0 = B`, `1 = R`) between `(x₁, y₁)` and
`(x₂, y₂)` on `[0..n]²`. -/
def connectsSetColorForm (c : Nat) (n x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .and (.neg (.and (.eq x₁ x₂) (.eq y₁ y₂)))
    (.and (degOneAtWith 8 c n x₁ y₁)
      (.and (degOneAtWith 8 c n x₂ y₂)
        (.bAll 6 (.add n .one) (.bAll 7 (.add n .one)
          (.or (.or (.and (.eq (.var 6) x₁) (.eq (.var 7) y₁))
              (.and (.eq (.var 6) x₂) (.eq (.var 7) y₂)))
            (.or (degZeroAtWith 8 c n (.var 6) (.var 7))
              (degTwoAtWith 8 c n (.var 6) (.var 7))))))))

/-- Core implication of `STCONN(n)`: blue edges connect `(0, n)` to `(n, 0)` and red edges
connect `(0, 0)` to `(n, n)`, implying `B` and `R` intersect on `[0..n]²`. -/
def stconnSetCoreBody (n : NumTerm) : SigmaB0Form :=
  SigmaB0Form.imp
    (.and (.le (edgeSetLenTerm n) (.len 0))
      (.and (connectsSetColorForm 0 n .zero n n .zero)
        (connectsRForm n .zero .zero n n)))
    (intersectsBRForm n)

/-- Full closed `Σ^B_0` sentence `STCONN` (`stconnSetForm`) over `X₀` (`0`) guarded by `1 ≤ n < |X₀|`,
matching Theorem 5.1(b) without the degenerate `n = 0` corner collapse (`[NC10-E3]`). -/
def stconnSetForm : SigmaB0Form :=
  let n := NumTerm.var 1
  .bAll 1 (.len 0) (SigmaB0Form.imp (.le .one n) (stconnSetCoreBody n))

/-- Sequence connectivity predicate of color `c` (`0 = B`, `1 = R`) of length `2 ≤ t ≤ (n + 1)²`
from `(x₁, y₁)` to `(x₂, y₂)` on `[0..n]²`. -/
def connectsSeqColorForm (c : Nat) (n t x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .and (.neg (.and (.eq x₁ x₂) (.eq y₁ y₂)))
    (.and (.le (numConst 2) t)
      (.and (.le t (gridStrideTerm n))
        (.and (.bAll 8 t (seqHasPtWith 9 10 c n (.var 8)))
          (.and (.bAll 8 t (seqUniqueAtWith 9 10 11 12 c n (.var 8)))
            (.and (seqDistinctWith 8 9 10 11 c n t)
              (.and (.bAll 8 t (.imp (.lt (.add (.var 8) .one) t)
                  (seqStepEdgeWith 9 10 11 12 c n (.var 8) (.add (.var 8) .one))))
                (.and (seqPtAt c n .zero x₁ y₁)
                  (.bAll 8 t (.imp (.eq (.add (.var 8) .one) t)
                    (seqPtAt c n (.var 8) x₂ y₂))))))))))

/-- Core implication of `STSEQ(n)`: blue sequence of length `tB` connects `(0, n)` to `(n, 0)` and
red sequence of length `tR` connects `(0, 0)` to `(n, n)`, implying `B` and `R` intersect. -/
def stseqCoreBody (n tB tR : NumTerm) : SigmaB0Form :=
  SigmaB0Form.imp
    (.and (.le (seqSetLenTerm n) (.len 0))
      (.and (connectsSeqColorForm 0 n tB .zero n n .zero)
        (connectsSeqColorForm 1 n tR .zero .zero n n)))
    (intersectsBRSeqForm n tB tR)

/-- Full closed `Σ^B_0` sentence `STSEQ` (`stseqForm`) over `X₀` (`0`) guarded by `1 ≤ n < |X₀|`,
matching Theorem 5.2(b). -/
def stseqForm : SigmaB0Form :=
  let n := NumTerm.var 1
  let tBnd := NumTerm.add (gridStrideTerm n) .one
  .bAll 1 (.len 0) (.bAll 2 tBnd (.bAll 3 tBnd
    (SigmaB0Form.imp (.le .one n) (stseqCoreBody n (.var 2) (.var 3)))))

/-- Shifted Figure-14 boundary gadget (`y' = y + 1` mapping `[0..n+2] × [-1..n+1]` onto
`[0..n+2]²`) adding the outer blue curve closure `B'` around `(0, n)`–`(n, 0)` and outer red
segments `R'` around `(0, 0)`–`(n, n)` to `p₁ = (n + 1, 0)` and `p₂ = (n + 1, 2)`. -/
def fig14ExtGrid (n : Nat) : GridEdgeSet where
  n := n + 2
  hasBHoriz x y := (y == n + 2 && x ≤ n + 1) || (y == 1 && (x == n || x == n + 1))
  hasBVert x y := (x == 0 && y == n + 1) || (x == n + 2 && 1 ≤ y && y ≤ n + 1)
  hasRHoriz x y := (y == 0 && x ≤ n) || (x == n && y == n + 1)
  hasRVert x y := (x == 0 && y == 0) || (x == n + 1 && 2 ≤ y && y ≤ n)

/-- **`[NC10-E3]` Figure-14 `n = 0` Collision Witness:**
When `n = 0`, all four corners `(0, n), (n, 0), (0, 0), (n, n)` collapse to `(0, 0)` (shifted to
`(0, 1)`), and the Figure-14 reduction adds the identical horizontal edge `(0, 1)—(1, 1)` to both
`B'` and `R'`, causing `B'` and `R'` to intersect at `(0, 1)` and `(1, 1)` while leaving
`p₂ = (1, 2)` isolated from `R'` and lying on `B'`. -/
theorem nc10_e3_fig14_n0_collision :
    ((0, 0) : Nat × Nat) = (0, 0) ∧
    (fig14ExtGrid 0).hasBHoriz 0 1 = true ∧
    (fig14ExtGrid 0).hasRHoriz 0 1 = true ∧
    (fig14ExtGrid 0).intersectsBR = true ∧
    (fig14ExtGrid 0).degR 1 2 = 0 ∧
    (fig14ExtGrid 0).degB 1 2 = 2 := by
  decide

/-- For every `n ≥ 1`, the Figure-14 extension edges in `fig14ExtGrid n` are edge-disjoint and
vertex-disjoint (`intersectsBR = false`), and leave every interior edge of `[0..n] × [1..n+1]`
untouched. -/
theorem nc10_fig14_disjoint_of_ge_one {n : Nat} (hn : 1 ≤ n) :
    (∀ x y, ¬((fig14ExtGrid n).hasBHoriz x y = true ∧ (fig14ExtGrid n).hasRHoriz x y = true)) ∧
    (∀ x y, ¬((fig14ExtGrid n).hasBVert x y = true ∧ (fig14ExtGrid n).hasRVert x y = true)) ∧
    (∀ x y, ¬(1 ≤ (fig14ExtGrid n).degB x y ∧ 1 ≤ (fig14ExtGrid n).degR x y)) := by
  refine ⟨fun x y ⟨hb, hr⟩ => ?_, fun x y ⟨hb, hr⟩ => ?_, fun x y ⟨hb, hr⟩ => ?_⟩
  · dsimp only [fig14ExtGrid] at hb hr; simp at hb hr; omega
  · dsimp only [fig14ExtGrid] at hb hr; simp at hb hr; omega
  · have hNZ : ∀ {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d],
        1 ≤ (if a then 1 else 0) + (if b then 1 else 0) +
          (if c then 1 else 0) + (if d then 1 else 0) → a ∨ b ∨ c ∨ d := by
      intro a b c d _ _ _ _ h
      by_cases ha : a <;> by_cases hb' : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all
    dsimp only [GridEdgeSet.degB, GridEdgeSet.degR, fig14ExtGrid] at hb hr
    rcases hNZ hb with h | h | h | h <;> rcases hNZ hr with k | k | k | k <;> simp at h k <;> omega

/-- Length of each `2n`-fold north–south detour segment added to pad an outward edge plus its
`2ℓ`-edge dashed continuation from `(2ℓ + 1) * 8n` to `16n²` (`NC10` Theorem 5.2). -/
def nc10OutwardDetourLen (n ℓ : Nat) : Nat :=
  4 * n - 4 * ℓ - 2

/-- Total length of the `8n`-refined outward segment `(v', r')` with its `4n`-fold detour plus
the `8n`-refined `2ℓ`-edge dashed continuation `(r', r'')`. -/
def nc10OutwardPaddedLen (n ℓ : Nat) : Nat :=
  (2 * ℓ + 1) * (8 * n) + 4 * n * nc10OutwardDetourLen n ℓ

/-- **`[NC10-E4]` `16n²` Padding Identity under `1 ≤ ℓ < n`:**
For every `n` and `ℓ` satisfying `1 ≤ ℓ < n`, the detour length `4n - 4ℓ - 2` satisfies
`2 ≤ 4n - 4ℓ - 2 < 4n` (no `ℕ`-subtraction underflow, fitting inside the `4n × 4n` subsquare)
and pads the refined outward+dashed segment to exactly `16n²`. -/
theorem nc10_e4_padding_identity {n ℓ : Nat} (h1 : 1 ≤ ℓ) (h2 : ℓ < n) :
    2 ≤ nc10OutwardDetourLen n ℓ ∧ nc10OutwardDetourLen n ℓ < 4 * n ∧
    nc10OutwardPaddedLen n ℓ = 16 * n * n := by
  dsimp only [nc10OutwardDetourLen, nc10OutwardPaddedLen]
  have hd : 4 * n - 4 * ℓ - 2 + 4 * ℓ + 2 = 4 * n := by omega
  refine ⟨by omega, by omega, ?_⟩
  nlinarith

/-- Inward-edge companion (`16n²` padding for `ℓ = 0`, requiring `n ≥ 1` so `4n - 2 ≥ 2`). -/
theorem nc10_e4_inward_padding_identity {n : Nat} (hn : 1 ≤ n) :
    2 ≤ 4 * n - 2 ∧ 8 * n + 4 * n * (4 * n - 2) = 16 * n * n := by
  have hd : (4 * n - 2) + 2 = 4 * n := by omega
  exact ⟨by omega, by nlinarith⟩

/-- **`[NC10-E4]` Necessity of `ℓ < n`:**
When `ℓ ≥ n ≥ 1`, truncating `ℕ`-subtraction collapses `nc10OutwardDetourLen n ℓ` to `0` while
`(2ℓ + 1) * (8n)` already strictly exceeds `16n²`, falsifying the `16n²` padding identity. -/
theorem nc10_e4_padding_fails_ge_n {n ℓ : Nat} (hn : 1 ≤ n) (hle : n ≤ ℓ) :
    nc10OutwardDetourLen n ℓ = 0 ∧ 16 * n * n < (2 * ℓ + 1) * (8 * n) ∧
    nc10OutwardPaddedLen n ℓ ≠ 16 * n * n := by
  dsimp only [nc10OutwardDetourLen, nc10OutwardPaddedLen]
  have hd : 4 * n - 4 * ℓ - 2 = 0 := by omega
  have hgt : 16 * n * n < (2 * ℓ + 1) * (8 * n) := by nlinarith
  exact ⟨hd, hgt, by rw [hd]; omega⟩

/-- Formal `V0Proof.basicArith` verification of the `16n²` padding identity under `1 ≤ ℓ < n`
(`var 1 = n`, `var 2 = ℓ`, `var 3 = detour`). -/
def v0_nc10_e4_padding_identity :
    V0Proof [.le .one (.var 2), .lt (.var 2) (.var 1),
      .eq (.add (.add (.var 3) (.mul (numConst 4) (.var 2))) (numConst 2)) (.mul (numConst 4) (.var 1))]
      [.and (.le (numConst 2) (.var 3))
        (.eq (.add (.mul (.add (.mul (numConst 2) (.var 2)) .one) (.mul (numConst 8) (.var 1)))
            (.mul (.mul (numConst 4) (.var 1)) (.var 3)))
          (.mul (.mul (numConst 16) (.var 1)) (.var 1)))] :=
  let n := NumTerm.var 1; let ℓ := NumTerm.var 2; let d := NumTerm.var 3
  let h1 : SigmaB0Form := .le .one ℓ
  let h2 : SigmaB0Form := .lt ℓ n
  let h3 : SigmaB0Form := .eq (.add (.add d (.mul (numConst 4) ℓ)) (numConst 2)) (.mul (numConst 4) n)
  let g1 : SigmaB0Form := .le (numConst 2) d
  let g2 : SigmaB0Form := .eq (.add (.mul (.add (.mul (numConst 2) ℓ) .one) (.mul (numConst 8) n))
    (.mul (.mul (numConst 4) n) d)) (.mul (.mul (numConst 16) n) n)
  let mk (g : SigmaB0Form) (hg : g.isArithAtom = true)
      (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L h1 = true → satArithAtom ρ L h2 = true →
        satArithAtom ρ L h3 = true → satArithAtom ρ L g = true) :
      V0Proof [h1, h2, h3] [g] :=
    V0Proof.basicArith
      (fun _ hφ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (rfl | rfl | rfl) | rfl <;> first | exact hg | rfl)
      fun ρ L hΓ => ⟨g, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self)) (hΓ _ (.tail _ (.tail _ List.mem_cons_self)))⟩
  V0Proof.andR g1 g2
    (mk g1 rfl fun ρ L a1 a2 a3 => by
      dsimp only [g1, h1, h2, h3, satArithAtom, NumTerm.evalLen, numConst] at a1 a2 a3 ⊢
      have ha1 := of_decide_eq_true a1; have ha2 := of_decide_eq_true a2; have ha3 := of_decide_eq_true a3
      exact decide_eq_true (by omega))
    (mk g2 rfl fun ρ L _ _ a3 => by
      dsimp only [g2, h3, satArithAtom, NumTerm.evalLen, numConst] at a3 ⊢
      have ha3 := of_decide_eq_true a3; exact decide_eq_true (by nlinarith))

end PNP.NC10STConnAndAC0Mod2FregeTheorem
