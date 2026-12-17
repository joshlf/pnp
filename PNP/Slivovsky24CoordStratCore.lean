/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Slivovsky24QBFExpModelCore
import PNP.Slivovsky24SymInterpCore

/-!
# Slivovsky (SAT 2024): Coordinated Interpolation Core, Theorem 10, and Proposition 12

This module formalizes Section 4.2 (`Definition 7`, `Definition 8`, `Proposition 9`, `Theorem 10`)
and Section 4.3 (`Lemma 11`, `Proposition 12`, `Proposition 13`) of Friedrich Slivovsky,
"Strategy Extraction by Interpolation", *SAT 2024*, LIPIcs Vol. 305, Article 28, pp. 28:1-28:20
(`doi:10.4230/LIPIcs.SAT.2024.28`).

Specifically:
1. **QBF Strategies & `ExpResTree` Linearization (Section 1):** Prefix dependency equivalence
   (`e in D(u_i) <-> univBeforeCount e <= i`), universal strategy overlay semantics,
   `WinningStrategy`, and linear `O(t.size)` translation `ExpResTree.toProof` into `ExpResProof`.
2. **Coordinated `n`-Interpolants (Section 2):** `Definition 7` (`sigma, tau`-interpolants),
   `Definition 8` (`n`-interpolants), `Proposition 9`, and `Theorem 10` (`WinningStrategy <->
   IsNInterpolant`).
3. **Linear-Size Coordinated Construction (Section 3):** Shared-DAG builder `coordInterp` with
   `0`-based universal indexing (`H_mu^0 = top`, explicit parenthesization of `G`), explicit
   `12 * m * n` gate bound (`Proposition 12`, yielding `0` gates at `n = 0`), and `Lemma 11`.
4. **Coordinate-State Invariant Core:** Well-formedness, variable scoping (`existBefore`),
   `annMatchPrefix`, `CoordInv`, and single-level output scoping (`coordLevelOutputs_wf_scope`).
   Full `Proposition 13` induction lives in `PNP.Slivovsky24CoordStratTheorem`.

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

namespace PNP.Slivovsky24

open PNP.BussK14 (ite_true_of ite_false_of nat_strong_ind Clause Lit)

/-! ## Section 1: QBF Prefix Dependencies, Winning Strategies, and `Exp+Res` Linearization -/

private theorem takeWhile_qdecl_cons_pos (u : Nat) (x : QDecl) (xs : List QDecl)
    (h : (x.var != u) = true) :
    (x :: xs).takeWhile (fun d => d.var != u) = x :: xs.takeWhile (fun d => d.var != u) := by
  rw [List.takeWhile_cons]; exact ite_true_of h

private theorem takeWhile_qdecl_cons_neg (u : Nat) (x : QDecl) (xs : List QDecl)
    (h : (x.var != u) = false) :
    (x :: xs).takeWhile (fun d => d.var != u) = [] := by
  rw [List.takeWhile_cons]; simp [h]

private theorem getD_filter_mem_var (xs : List QDecl) (q : Quant) (i : Nat)
    (hi : i < (xs.filter (fun d => decide (d.q = q))).length) :
    Membership.mem (xs.map QDecl.var)
      (((xs.filter (fun d => decide (d.q = q))).map QDecl.var).getD i 0) := by
  have hl : i < ((xs.filter (fun d => decide (d.q = q))).map QDecl.var).length := by
    simpa [List.length_map] using hi
  have hg : ((xs.filter (fun d => decide (d.q = q))).map QDecl.var).getD i 0 =
      ((xs.filter (fun d => decide (d.q = q))).map QDecl.var)[i] := by
    dsimp only [List.getD]; rw [List.getElem?_eq_getElem hl]; rfl
  rw [hg]
  have hm := List.getElem_mem hl
  rw [List.mem_map] at hm
  rw [List.mem_map]
  match hm with
  | Exists.intro d (And.intro hd hdv) =>
    exact Exists.intro d (And.intro (List.mem_filter.mp hd).1 hdv)

private theorem prefBefore_univ_count_eq (xs : List QDecl) (hnd : (xs.map QDecl.var).Nodup) :
    forall i : Nat, i < (xs.filter (fun d => decide (d.q = .univ))).length ->
      ((xs.takeWhile (fun d => d.var !=
        ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i 0)).filter
        (fun d => decide (d.q = .univ))).length = i := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    rw [List.map_cons, List.nodup_cons] at hnd
    cases hq : x.q
    . have hfx : (x :: xs).filter (fun d => decide (d.q = .univ)) =
          x :: xs.filter (fun d => decide (d.q = .univ)) := by simp [hq]
      rw [hfx] at hi
      rw [hfx]
      cases i with
      | zero =>
        simp [List.getD]
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        have hmem_xs := getD_filter_mem_var xs .univ i' hi
        have hne : (x.var !=
            ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i' 0) = true := by
          rw [bne_iff_ne]; intro heq; apply hnd.1; rw [heq]; exact hmem_xs
        have hget : (((x :: xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD (i' + 1) 0) =
            ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i' 0 := by
          simp [List.getD, List.map_cons]
        have hqt : decide (x.q = .univ) = true := by simp [hq]
        rw [hget, takeWhile_qdecl_cons_pos _ _ _ hne, List.filter_cons, ite_true_of hqt, List.length_cons]
        exact congrArg Nat.succ (ih hnd.2 i' hi)
    . have hfx : (x :: xs).filter (fun d => decide (d.q = .univ)) =
          xs.filter (fun d => decide (d.q = .univ)) := by simp [hq]
      rw [hfx] at hi
      rw [hfx]
      have hmem_xs := getD_filter_mem_var xs .univ i hi
      have hne : (x.var !=
          ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i 0) = true := by
        rw [bne_iff_ne]; intro heq; apply hnd.1; rw [heq]; exact hmem_xs
      have hqf : decide (x.q = .univ) = false := by simp [hq]
      rw [takeWhile_qdecl_cons_pos _ _ _ hne, List.filter_cons]
      simp only [hqf, Bool.false_eq_true, ite_false]
      exact ih hnd.2 i hi

/-- For a valid prefix (`Nodup`), the `i`-th universal variable has exactly `i` preceding
universal declarations (`Phi.univBeforeCount u_i = i`). -/
theorem univBeforeCount_univ_getD {Phi : QBF} (hnd : Phi.prefVars.Nodup) {i : Nat}
    (hi : i < Phi.univCount) : Phi.univBeforeCount (Phi.univVars.getD i 0) = i := by
  dsimp only [QBF.univBeforeCount, QBF.depUnivVars, QBF.prefBefore, QBF.univVars,
    QBF.univCount] at hi
  dsimp only [QBF.univBeforeCount, QBF.depUnivVars,
    QBF.prefBefore, QBF.univVars, QBF.univCount]
  rw [List.length_map] at hi
  rw [List.length_map]
  exact prefBefore_univ_count_eq Phi.pref hnd i hi

private theorem mem_depVars_exist_aux (xs : List QDecl) (hnd : (xs.map QDecl.var).Nodup) :
    forall (e i : Nat),
      Membership.mem ((xs.filter (fun d => decide (d.q = .exist))).map QDecl.var) e ->
      i < (xs.filter (fun d => decide (d.q = .univ))).length ->
      (Membership.mem ((xs.takeWhile (fun d =>
          d.var != ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i 0)).map
          QDecl.var) e <->
        ((xs.takeWhile (fun d => d.var != e)).filter
          (fun d => decide (d.q = .univ))).length <= i) := by
  induction xs with
  | nil => intro _ i _ hi; simp at hi
  | cons x xs ih =>
    intro e i he hi
    rw [List.map_cons, List.nodup_cons] at hnd
    cases hq : x.q
    . have hfx : (x :: xs).filter (fun d => decide (d.q = .univ)) =
          x :: xs.filter (fun d => decide (d.q = .univ)) := by simp [hq]
      have hfe : (x :: xs).filter (fun d => decide (d.q = .exist)) =
          xs.filter (fun d => decide (d.q = .exist)) := by simp [hq]
      rw [hfe] at he
      have hme_xs : Membership.mem (xs.map QDecl.var) e := by
        rw [List.mem_map] at he
        rw [List.mem_map]
        match he with
        | Exists.intro d (And.intro hd hdv) =>
          exact Exists.intro d (And.intro (List.mem_filter.mp hd).1 hdv)
      have hne_xe : (x.var != e) = true := by
        rw [bne_iff_ne]; intro heq; apply hnd.1; rw [heq]; exact hme_xs
      rw [hfx] at hi
      rw [hfx]
      cases i with
      | zero =>
        have hget0 : (((x :: xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD 0 0) = x.var := rfl
        rw [hget0, takeWhile_qdecl_cons_neg _ _ _ (bne_self_eq_false _)]
        rw [takeWhile_qdecl_cons_pos _ _ _ hne_xe, List.filter_cons]
        simp [hq]
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        have hmu_xs := getD_filter_mem_var xs .univ i' hi
        have hne_xu : (x.var !=
            ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i' 0) = true := by
          rw [bne_iff_ne]; intro heq; apply hnd.1; rw [heq]; exact hmu_xs
        have hget : (((x :: xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD (i' + 1) 0) =
            ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i' 0 := by
          simp [List.getD, List.map_cons]
        rw [hget, takeWhile_qdecl_cons_pos _ _ _ hne_xu]
        rw [takeWhile_qdecl_cons_pos _ _ _ hne_xe, List.filter_cons, List.map_cons]
        simp only [hq, decide_true, ite_true, List.length_cons, Nat.succ_le_succ_iff, List.mem_cons]
        constructor
        . intro hmem
          cases hmem with
          | inl hx => exfalso; apply hnd.1; rw [<- hx]; exact hme_xs
          | inr hr => exact (ih hnd.2 e i' he hi).mp hr
        . intro hle
          exact Or.inr ((ih hnd.2 e i' he hi).mpr hle)
    . have hfx : (x :: xs).filter (fun d => decide (d.q = .univ)) =
          xs.filter (fun d => decide (d.q = .univ)) := by simp [hq]
      have hfe : (x :: xs).filter (fun d => decide (d.q = .exist)) =
          x :: xs.filter (fun d => decide (d.q = .exist)) := by simp [hq]
      rw [hfx] at hi
      rw [hfx]
      have hmu_xs := getD_filter_mem_var xs .univ i hi
      have hne_xu : (x.var !=
          ((xs.filter (fun d => decide (d.q = .univ))).map QDecl.var).getD i 0) = true := by
        rw [bne_iff_ne]; intro heq; apply hnd.1; rw [heq]; exact hmu_xs
      rw [takeWhile_qdecl_cons_pos _ _ _ hne_xu, List.map_cons, List.mem_cons]
      by_cases hxe : x.var = e
      . have hcond : (x.var != e) = false := by simp [hxe]
        rw [takeWhile_qdecl_cons_neg _ _ _ hcond]
        simp [hxe.symm]
      . have hcond : (x.var != e) = true := by simp [hxe]
        have hqf : decide (x.q = .univ) = false := by simp [hq]
        rw [takeWhile_qdecl_cons_pos _ _ _ hcond, List.filter_cons]
        simp only [hqf, Bool.false_eq_true, ite_false]
        rw [hfe, List.map_cons, List.mem_cons] at he
        have he_xs : Membership.mem ((xs.filter (fun d => decide (d.q = .exist))).map QDecl.var) e := by
          cases he with
          | inl hx => exfalso; exact hxe hx.symm
          | inr hr => exact hr
        constructor
        . intro hm
          cases hm with
          | inl hx => exfalso; exact hxe hx.symm
          | inr hr => exact (ih hnd.2 e i he_xs hi).mp hr
        . intro hle
          exact Or.inr ((ih hnd.2 e i he_xs hi).mpr hle)

/-- Prefix characterization: an existential variable `e` belongs to `Phi.depVars u_i` iff
`Phi.univBeforeCount e <= i`. -/
theorem mem_depVars_exist_iff_univBeforeCount_le {Phi : QBF} (hnd : Phi.prefVars.Nodup)
    {e : Nat} (he : Phi.isExist e = true) {i : Nat} (hi : i < Phi.univCount) :
    Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) e <-> Phi.univBeforeCount e <= i := by
  dsimp only [QBF.isExist] at he
  rw [List.contains_eq_mem, decide_eq_true_eq] at he
  dsimp only [QBF.depVars, QBF.prefBefore, QBF.univVars, QBF.univBeforeCount,
    QBF.depUnivVars, QBF.univCount] at hi
  dsimp only [QBF.depVars, QBF.prefBefore, QBF.univVars,
    QBF.univBeforeCount, QBF.depUnivVars, QBF.univCount]
  rw [List.length_map] at hi
  rw [List.length_map]
  exact mem_depVars_exist_aux Phi.pref hnd e i he hi

/-- Prefix monotonicity: `D_j cap E \subseteq D_i cap E` whenever `j <= i < Phi.univCount`. -/
theorem depVars_mono_of_le {Phi : QBF} (hnd : Phi.prefVars.Nodup) {j i : Nat}
    (hji : j <= i) (hi : i < Phi.univCount) {e : Nat} (he : Phi.isExist e = true)
    (hm : Membership.mem (Phi.depVars (Phi.univVars.getD j 0)) e) :
    Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) e := by
  rw [mem_depVars_exist_iff_univBeforeCount_le hnd he hi]
  rw [mem_depVars_exist_iff_univBeforeCount_le hnd he (Nat.lt_of_le_of_lt hji hi)] at hm
  exact Nat.le_trans hm hji

/-- Universal Winning Strategy for a QBF `Phi` represented as a multi-output `CircDAG`:
output `i` depends only on existential variables `D(u_i) cap E` and any assignment
consistent with all `S_i` falsifies `Phi.matrix`. -/
def WinningStrategy (Phi : QBF) (S : CircDAG) : Prop :=
  S.wf /\
    S.outputs.length = Phi.univCount /\
    (forall i : Nat, i < Phi.univCount ->
      GateVarsIn S.nodes
        (fun v => Phi.isExist v = true /\ Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) v)
        (S.outputs.getD i 0)) /\
    (forall rho : Nat -> Bool,
      (forall i : Nat, i < Phi.univCount ->
        rho (Phi.univVars.getD i 0) = evalNode S.nodes rho (S.outputs.getD i 0)) ->
      CNF.eval rho Phi.matrix = false)

/-- Overlay a list of universal truth values `vals` onto base assignment `tau` at `uVars`. -/
def overlayUniv : List Nat -> List Bool -> (Nat -> Bool) -> Nat -> Bool
  | [], _, tau => tau
  | u :: us, b :: bs, tau => fun v => if v = u then b else overlayUniv us bs tau v
  | _ :: _, [], tau => tau

/-- Evaluating `overlayUniv` at `uVars.getD i 0` yields `vals.getD i false` when `uVars.Nodup`. -/
theorem overlayUniv_getD {uVars : List Nat} (hnd : uVars.Nodup) {vals : List Bool}
    (hlen : vals.length = uVars.length) (tau : Nat -> Bool) {i : Nat} (hi : i < uVars.length) :
    overlayUniv uVars vals tau (uVars.getD i 0) = vals.getD i false := by
  induction uVars generalizing vals i with
  | nil => simp at hi
  | cons u us ih =>
    cases vals with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ_inj] at hlen
      cases i with
      | zero => simp [overlayUniv, List.getD]
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        dsimp only [overlayUniv]
        have hg0 : us.getD i' 0 = us[i'] := by
          dsimp only [List.getD]; rw [List.getElem?_eq_getElem hi]; rfl
        have hget_mem : Membership.mem us (us.getD i' 0) := by
          rw [hg0]; exact List.getElem_mem hi
        have hne : (us.getD i' 0 = u) -> False := by
          intro heq; apply hnd.1; rw [<- heq]; exact hget_mem
        have hl : (if (u :: us).getD (i' + 1) 0 = u then b
            else overlayUniv us bs tau ((u :: us).getD (i' + 1) 0)) =
            overlayUniv us bs tau (us.getD i' 0) := by
          have hg : (u :: us).getD (i' + 1) 0 = us.getD i' 0 := by simp [List.getD]
          rw [hg]
          split
          . contradiction
          . rfl
        rw [hl, ih hnd.2 hlen hi]
        rfl

/-- Evaluating `overlayUniv` on any variable absent from `uVars` falls back to `tau`. -/
theorem overlayUniv_of_not_mem (uVars : List Nat) (vals : List Bool) (tau : Nat -> Bool)
    {v : Nat} (hnm : Not (Membership.mem uVars v)) :
    overlayUniv uVars vals tau v = tau v := by
  induction uVars generalizing vals with
  | nil => rfl
  | cons u us ih =>
    cases vals with
    | nil => rfl
    | cons b bs =>
      dsimp only [overlayUniv]
      have hne : v != u := by
        rw [bne_iff_ne]; intro heq; apply hnm; rw [heq]; exact List.mem_cons_self
      have hne_prop : Not (v = u) := bne_iff_ne.mp hne
      have hnm_us : Not (Membership.mem us v) := fun hm => hnm (List.mem_cons_of_mem u hm)
      simp [hne_prop, ih bs hnm_us]

/-- Linear-size translation of an `ExpResTree` into a sequential `ExpResProof` DAG. -/
def ExpResTree.toProofAcc (t : ExpResTree) (off : Nat) : Prod ExpResProof Nat :=
  match t with
  | .axiomLeaf base sigma c => ([.ax base sigma c], off)
  | .resNode piv c l r =>
    let resL := l.toProofAcc off
    let resR := r.toProofAcc (off + resL.1.length)
    (resL.1 ++ resR.1 ++ [.res piv c resL.2 resR.2], off + resL.1.length + resR.1.length)

/-- Linearize an `ExpResTree` to a flat `ExpResProof` of length `t.size`. -/
def ExpResTree.toProof (t : ExpResTree) : ExpResProof :=
  (t.toProofAcc 0).1

/-- `ExpResTree.toProofAcc` always emits `t.size` proof lines. -/
theorem ExpResTree.toProofAcc_length (t : ExpResTree) (off : Nat) :
    (t.toProofAcc off).1.length = t.size := by
  induction t generalizing off with
  | axiomLeaf _ _ _ => rfl
  | resNode piv c l r ihl ihr =>
    dsimp only [ExpResTree.toProofAcc, ExpResTree.size]
    rw [List.length_append, List.length_append, ihr _, ihl off]
    simp only [List.length_cons, List.length_nil]
    omega

/-- `ExpResTree.toProof` has length equal to `t.size`. -/
theorem ExpResTree.toProof_length (t : ExpResTree) : t.toProof.length = t.size :=
  t.toProofAcc_length 0

private theorem expResProof_validAt_append_right {Phi : QBF} {pi ext : ExpResProof}
    {idx : Nat} {line : ExpResLine} (hlt : idx < pi.length) (hv : pi.ValidAt Phi idx line) :
    (pi ++ ext).ValidAt Phi idx line := by
  cases line with
  | ax _ _ _ => exact hv
  | res piv c li ri =>
    match hv with
    | And.intro hli (And.intro hri (And.intro he (And.intro hann (Exists.intro l1 (Exists.intro l2
        (And.intro hl1 (And.intro hl2 hstep))))))) =>
      refine And.intro hli (And.intro hri (And.intro he (And.intro hann
        (Exists.intro l1 (Exists.intro l2 (And.intro ?_ (And.intro ?_ hstep)))))))
      . rw [List.getElem?_append_left (Nat.lt_trans hli hlt), hl1]
      . rw [List.getElem?_append_left (Nat.lt_trans hri hlt), hl2]

private theorem expResTree_size_pos (t : ExpResTree) : 0 < t.size := by
  cases t <;> simp [ExpResTree.size] <;> omega

private theorem expResTree_toProofAcc_spec {Phi : QBF} (t : ExpResTree) (hv : t.Valid Phi) :
    forall (off : Nat) (pref : ExpResProof),
      pref.length = off ->
      (forall i : Nat, i < off -> forall l : ExpResLine, pref[i]? = some l ->
        pref.ValidAt Phi i l) ->
      (t.toProofAcc off).2 = off + t.size - 1 /\
      (Exists fun last : ExpResLine =>
        (pref ++ (t.toProofAcc off).1)[(t.toProofAcc off).2]? = some last /\
        last.clause = t.root /\
        (t.toProofAcc off).1.getLast? = some last) /\
      (forall i : Nat, i < off + t.size -> forall l : ExpResLine,
        (pref ++ (t.toProofAcc off).1)[i]? = some l ->
        (pref ++ (t.toProofAcc off).1).ValidAt Phi i l) := by
  induction t with
  | axiomLeaf base sigma c =>
    intro off pref hlen hpref
    refine And.intro rfl (And.intro (Exists.intro (.ax base sigma c) (And.intro ?_ (And.intro rfl rfl))) ?_)
    . rw [ExpResTree.toProofAcc, <- hlen]; simp
    . intro i hi l hget
      dsimp only [ExpResTree.toProofAcc, ExpResTree.size] at hi hget
      dsimp only [ExpResTree.toProofAcc,
        ExpResTree.size]
      by_cases hlt : i < off
      . rw [List.getElem?_append_left (by omega)] at hget
        exact expResProof_validAt_append_right (by omega) (hpref i hlt l hget)
      . have heq : i = off := by omega
        subst heq
        rw [List.getElem?_append_right (by omega), hlen] at hget
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact hv
  | resNode piv c l r ihl ihr =>
    intro off pref hlen hpref
    match hv with
    | And.intro hvl (And.intro hvr (And.intro hm1 (And.intro hm2 heqv))) =>
      have hl_spec := ihl hvl off pref hlen hpref
      let pl := (l.toProofAcc off).1
      let il := (l.toProofAcc off).2
      have hpl_len : pl.length = l.size := l.toProofAcc_length off
      have hpre_l : (pref ++ pl).length = off + pl.length := by rw [List.length_append, hlen]
      have hr_spec := ihr hvr (off + pl.length) (pref ++ pl) hpre_l (fun i hi line hg => by
        rw [hpl_len] at hi
        exact hl_spec.2.2 i hi line hg)
      let pr := (r.toProofAcc (off + pl.length)).1
      let ir := (r.toProofAcc (off + pl.length)).2
      have hpr_len : pr.length = r.size := r.toProofAcc_length (off + pl.length)
      let rootLine : ExpResLine := .res piv c il ir
      have hroot_idx : (ExpResTree.resNode piv c l r).toProofAcc off =
          (pl ++ pr ++ [rootLine], off + pl.length + pr.length) := rfl
      have hr_idx : ((ExpResTree.resNode piv c l r).toProofAcc off).2 =
          off + (ExpResTree.resNode piv c l r).size - 1 := by
        dsimp only [ExpResTree.toProofAcc, ExpResTree.size]; rw [hpr_len, hpl_len]; omega
      refine And.intro hr_idx (And.intro (Exists.intro rootLine (And.intro ?_ (And.intro rfl ?_))) ?_)
      . rw [hroot_idx, List.append_assoc]
        have hlen_all : (pref ++ (pl ++ pr)).length = off + pl.length + pr.length := by
          rw [List.length_append, List.length_append, hlen, Nat.add_assoc]
        rw [<- List.append_assoc, <- hlen_all]
        simp
      . rw [hroot_idx]; simp
      . intro i hi line hget
        rw [hroot_idx] at hget
        rw [hroot_idx]
        have hsz : (ExpResTree.resNode piv c l r).size = 1 + l.size + r.size := rfl
        rw [hsz] at hi
        have hil_lt : il < off + pl.length := by
          have := hl_spec.1; have hp := expResTree_size_pos l
          dsimp only [il]; rw [this, hpl_len]; omega
        have hir_lt : ir < off + pl.length + pr.length := by
          have := hr_spec.1; have hp := expResTree_size_pos r
          dsimp only [ir]; rw [this, hpr_len]; omega
        by_cases hlt : i < off + pl.length + pr.length
        . have hget' : ((pref ++ pl) ++ pr)[i]? = some line := by
            rw [<- List.append_assoc, List.getElem?_append_left] at hget
            . simpa [List.append_assoc] using hget
            . rw [List.length_append, List.length_append, hlen]; omega
          have hpre_v := hr_spec.2.2 i (by omega) line hget'
          have hassoc : pref ++ (pl ++ pr ++ [rootLine]) = ((pref ++ pl) ++ pr) ++ [rootLine] := by
            simp [List.append_assoc]
          rw [hassoc]
          exact expResProof_validAt_append_right (by rw [List.length_append, hpre_l]; omega) hpre_v
        . have heq : i = off + pl.length + pr.length := by omega
          subst heq
          have hlen_all : (pref ++ (pl ++ pr)).length = off + pl.length + pr.length := by
            rw [List.length_append, List.length_append, hlen, Nat.add_assoc]
          have hget' : ((pref ++ (pl ++ pr)) ++ [rootLine])[off + pl.length + pr.length]? = some line := by
            simpa [List.append_assoc] using hget
          rw [List.getElem?_append_right (by omega), hlen_all, Nat.sub_self] at hget'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
          subst hget'
          match hl_spec.2.1, hr_spec.2.1 with
          | Exists.intro ll (And.intro hll (And.intro hllc _)),
            Exists.intro lr (And.intro hlr (And.intro hlrc _)) =>
            have hwt := ExpResTree.Valid.root_wellTyped hvl { av := piv, pos := true } hm1
            have hll' : (pref ++ (pl ++ pr ++ [rootLine]))[il]? = some ll := by
              have h1 : (pref ++ pl ++ pr ++ [rootLine])[il]? = (pref ++ pl)[il]? := by
                rw [List.getElem?_append_left (by rw [List.length_append, List.length_append, hlen]; omega)]
                rw [List.getElem?_append_left (by rw [List.length_append, hlen]; exact hil_lt)]
              simpa [List.append_assoc] using h1.trans hll
            have hlr' : (pref ++ (pl ++ pr ++ [rootLine]))[ir]? = some lr := by
              have h1 : ((pref ++ pl) ++ pr ++ [rootLine])[ir]? = ((pref ++ pl) ++ pr)[ir]? :=
                List.getElem?_append_left (by rw [List.length_append, hpre_l]; exact hir_lt)
              simpa [List.append_assoc] using h1.trans hlr
            refine And.intro (Nat.lt_of_lt_of_le hil_lt (Nat.le_add_right _ _))
              (And.intro hir_lt (And.intro hwt.1 (And.intro hwt.2
                (Exists.intro ll (Exists.intro lr (And.intro hll' (And.intro hlr' ?_)))))))
            rw [hllc, hlrc]
            exact And.intro hm1 (And.intro hm2 heqv)

/-- Linearizing a valid `ExpResTree` yields a valid `ExpResProof`. -/
theorem ExpResTree.Valid.toProof {Phi : QBF} {t : ExpResTree} (hv : t.Valid Phi) :
    t.toProof.Valid Phi := by
  have hspec := expResTree_toProofAcc_spec t hv 0 [] rfl (fun _ hi => by cases hi)
  refine And.intro ?_ ?_
  . have hl := t.toProof_length
    cases h : t.toProof with
    | nil =>
      rw [h] at hl
      have hpos := expResTree_size_pos t
      simp at hl; omega
    | cons _ _ => rfl
  . intro i hi l hget
    rw [ExpResTree.toProof_length] at hi
    simpa [ExpResTree.toProof] using
      hspec.2.2 i (by omega) l (by simpa [ExpResTree.toProof] using hget)

/-- Linearizing an `ExpResTree` refutation yields an `ExpResProof` refutation of size `t.size`. -/
theorem ExpResTree.Refutes.toProof {Phi : QBF} {t : ExpResTree} (href : t.Refutes Phi) :
    t.toProof.Refutes Phi /\ t.toProof.length = t.size := by
  have hspec := expResTree_toProofAcc_spec t href.1 0 [] rfl (fun _ hi => by cases hi)
  refine And.intro (And.intro href.1.toProof ?_) t.toProof_length
  match hspec.2.1 with
  | Exists.intro last (And.intro _ (And.intro hcl hgl)) =>
    exact Exists.intro last (And.intro hgl (by rw [hcl, href.2]))

/-! ## Section 2: Coordinated `n`-Interpolants (`Definition 7`, `Definition 8`, `Proposition 9`, `Theorem 10`) -/

private def mapGate (f : Nat -> Nat) : Gate -> Gate
  | .var v => .var (f v)
  | g => g

/-- Map variable identifiers inside every `.var` gate of a `CircDAG` via `f : Nat -> Nat`. -/
def mapGateVars (f : Nat -> Nat) (nodes : List Gate) : List Gate :=
  nodes.map (mapGate f)

/-- `mapGateVars` preserves node list length. -/
@[simp] theorem mapGateVars_length (f : Nat -> Nat) (nodes : List Gate) :
    (mapGateVars f nodes).length = nodes.length := by
  dsimp only [mapGateVars]; rw [List.length_map]

/-- `mapGateVars` preserves topological well-formedness `wfNodes`. -/
theorem wfNodes_mapGateVars (f : Nat -> Nat) {nodes : List Gate} (hwf : wfNodes nodes) :
    wfNodes (mapGateVars f nodes) := by
  intro i hi g hg
  rw [mapGateVars_length] at hi
  dsimp only [mapGateVars] at hg
  rw [List.getElem?_map] at hg
  cases hg0 : nodes[i]? with
  | none => rw [hg0] at hg; cases hg
  | some g0 =>
    rw [hg0] at hg; injection hg with heq; subst heq
    have hwf0 := hwf i hi g0 hg0
    cases g0 <;> exact hwf0

/-- `mapGateVars` lifts variable-scope `GateVarsIn` along `f`. -/
theorem gateVarsIn_mapGateVars (f : Nat -> Nat) {nodes : List Gate} {P : Nat -> Prop} {idx : Nat}
    (h : GateVarsIn nodes P idx) :
    GateVarsIn (mapGateVars f nodes) (fun w => Exists fun v : Nat => P v /\ f v = w) idx := by
  refine nat_strong_ind
    (P := fun k => GateVarsIn nodes P k ->
      GateVarsIn (mapGateVars f nodes) (fun w => Exists fun v : Nat => P v /\ f v = w) k)
    (fun k ih hk => ?_) idx h
  have hlt := hk.lt
  cases hg0 : nodes[k]? with
  | none =>
    have hs : (nodes[k]?).isSome := by simp [hlt]
    rw [hg0] at hs; cases hs
  | some g0 =>
    have hmap : (mapGateVars f nodes)[k]? = some (mapGate f g0) := by
      dsimp only [mapGateVars]; rw [List.getElem?_map, hg0]; rfl
    cases g0 with
    | const b => exact (gateVarsIn_const_iff hmap).mpr trivial
    | var v =>
      exact (gateVarsIn_var_iff hmap).mpr (Exists.intro v (And.intro ((gateVarsIn_var_iff hg0).mp hk) rfl))
    | neg a =>
      have ha := (gateVarsIn_neg_iff hg0).mp hk
      exact (gateVarsIn_neg_iff hmap).mpr (And.intro ha.1 (ih a ha.1 ha.2))
    | and a b =>
      have hab := (gateVarsIn_and_iff hg0).mp hk
      exact (gateVarsIn_and_iff hmap).mpr (And.intro hab.1 (And.intro (ih a hab.1 hab.2.1)
        (And.intro hab.2.2.1 (ih b hab.2.2.1 hab.2.2.2))))
    | or a b =>
      have hab := (gateVarsIn_or_iff hg0).mp hk
      exact (gateVarsIn_or_iff hmap).mpr (And.intro hab.1 (And.intro (ih a hab.1 hab.2.1)
        (And.intro hab.2.2.1 (ih b hab.2.2.1 hab.2.2.2))))
    | ite c a b =>
      have hcab := (gateVarsIn_ite_iff hg0).mp hk
      exact (gateVarsIn_ite_iff hmap).mpr (And.intro hcab.1 (And.intro (ih c hcab.1 hcab.2.1)
        (And.intro hcab.2.2.1 (And.intro (ih a hcab.2.2.1 hcab.2.2.2.1)
          (And.intro hcab.2.2.2.2.1 (ih b hcab.2.2.2.2.1 hcab.2.2.2.2.2))))))

/-- Evaluating `mapGateVars f nodes` under `rho` equals evaluating `nodes` under `rho o f`. -/
theorem evalNode_mapGateVars (f : Nat -> Nat) {nodes : List Gate} (hwf : wfNodes nodes)
    (rho : Nat -> Bool) {idx : Nat} (hlt : idx < nodes.length) :
    evalNode (mapGateVars f nodes) rho idx = evalNode nodes (fun v => rho (f v)) idx := by
  refine nat_strong_ind
    (P := fun k => k < nodes.length ->
      evalNode (mapGateVars f nodes) rho k = evalNode nodes (fun v => rho (f v)) k)
    (fun k ih hk => ?_) idx hlt
  cases hg0 : nodes[k]? with
  | none =>
    have hs : (nodes[k]?).isSome := by simp [hk]
    rw [hg0] at hs; cases hs
  | some g0 =>
    have hwf0 := hwf k hk g0 hg0
    have hmap : (mapGateVars f nodes)[k]? = some (mapGate f g0) := by
      dsimp only [mapGateVars]; rw [List.getElem?_map, hg0]; rfl
    cases g0 with
    | const b => rw [evalNode_const hmap, evalNode_const hg0]
    | var v => rw [evalNode_var hmap, evalNode_var hg0]
    | neg a =>
      dsimp only [Gate.refsBelow] at hwf0
      rw [evalNode_neg hmap hwf0, evalNode_neg hg0 hwf0, ih a hwf0 (Nat.lt_trans hwf0 hk)]
    | and a b =>
      dsimp only [Gate.refsBelow] at hwf0
      rw [evalNode_and hmap hwf0.1 hwf0.2, evalNode_and hg0 hwf0.1 hwf0.2,
        ih a hwf0.1 (Nat.lt_trans hwf0.1 hk), ih b hwf0.2 (Nat.lt_trans hwf0.2 hk)]
    | or a b =>
      dsimp only [Gate.refsBelow] at hwf0
      rw [evalNode_or hmap hwf0.1 hwf0.2, evalNode_or hg0 hwf0.1 hwf0.2,
        ih a hwf0.1 (Nat.lt_trans hwf0.1 hk), ih b hwf0.2 (Nat.lt_trans hwf0.2 hk)]
    | ite c a b =>
      dsimp only [Gate.refsBelow] at hwf0
      rw [evalNode_ite hmap hwf0.1 hwf0.2.1 hwf0.2.2,
        evalNode_ite hg0 hwf0.1 hwf0.2.1 hwf0.2.2,
        ih c hwf0.1 (Nat.lt_trans hwf0.1 hk),
        ih a hwf0.2.1 (Nat.lt_trans hwf0.2.1 hk),
        ih b hwf0.2.2 (Nat.lt_trans hwf0.2.2 hk)]

/-- Existential variables strictly left of `u_{i-1}` (`D_{i-1} cap E`), empty when `i = 0`. -/
def tauDomain (Phi : QBF) : Nat -> List Nat
  | 0 => []
  | m + 1 => (Phi.depVars (Phi.univVars.getD m 0)).filter Phi.isExist

/-- Unit clauses `tau_{i-1}^{[sigma]}` encoding existential values `tau` over `tauDomain Phi i`. -/
def tauUnitClauses (Phi : QBF) (i : Nat) (sigma : List Bool) (tau : Nat -> Bool) : AnnCNF :=
  (tauDomain Phi i).map (fun e =>
    [{ av := { var := e, ann := sigma.take (Phi.univBeforeCount e) }, pos := tau e }])

/-- Side formula `phi_{sigma, u_i = p} /\ tau_{i-1}^{[sigma]}` of Definition 7. -/
def sigmaTauCNF (Phi : QBF) (i : Nat) (sigma : List Bool) (tau : Nat -> Bool) (p : Bool) : QCNF :=
  (expSlice Phi (sigma ++ [p]) ++ tauUnitClauses Phi i sigma tau).toBussCNF

/-- Annotated variable scope `{ e^{[sigma]} | e in D_i cap E }` allowed for a `sigma, tau`-interpolant. -/
def scopeAnnVars (Phi : QBF) (i : Nat) (sigma : List Bool) (v : Nat) : Prop :=
  Exists fun e : Nat =>
    Phi.isExist e = true /\
      Phi.univBeforeCount e <= i /\
      v = ({ var := e, ann := sigma.take (Phi.univBeforeCount e) } : AnnVar).toNat

/-- **Definition 7 (`sigma, tau`-Interpolant):** A circuit `(nodes, out)` over `scopeAnnVars Phi i sigma`
that evaluates to `true` on every model of `sigmaTauCNF Phi i sigma tau false` and to `false` on every
model of `sigmaTauCNF Phi i sigma tau true`. -/
def IsSigmaTauInterpolant (Phi : QBF) (i : Nat) (sigma : List Bool) (tau : Nat -> Bool)
    (nodes : List Gate) (out : Nat) : Prop :=
  GateVarsIn nodes (scopeAnnVars Phi i sigma) out /\
    (forall rho : Nat -> Bool, CNF.eval rho (sigmaTauCNF Phi i sigma tau false) = true ->
      evalNode nodes rho out = true) /\
    (forall rho : Nat -> Bool, CNF.eval rho (sigmaTauCNF Phi i sigma tau true) = true ->
      evalNode nodes rho out = false)

/-- Prefix of universal strategy responses `[S_0(tau), ..., S_{k-1}(tau)]` under assignment `tau`. -/
def evalStratPrefix (S : CircDAG) (tau : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | k + 1 => evalStratPrefix S tau k ++ [evalNode S.nodes tau (S.outputs.getD k 0)]

/-- Length of `evalStratPrefix S tau k` is always `k`. -/
@[simp] theorem evalStratPrefix_length (S : CircDAG) (tau : Nat -> Bool) (k : Nat) :
    (evalStratPrefix S tau k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [evalStratPrefix]; rw [List.length_append, ih]; rfl

/-- Indexing element `j < k` of `evalStratPrefix S tau k` yields `evalNode S.nodes tau (S.outputs.getD j 0)`. -/
theorem evalStratPrefix_getD (S : CircDAG) (tau : Nat -> Bool) :
    forall k j : Nat, j < k ->
      (evalStratPrefix S tau k).getD j false = evalNode S.nodes tau (S.outputs.getD j 0) := by
  intro k
  induction k with
  | zero => intro j hj; cases hj
  | succ k ih =>
    intro j hj
    dsimp only [evalStratPrefix]
    by_cases hlt : j < k
    . have h1 : (evalStratPrefix S tau k ++ [evalNode S.nodes tau (S.outputs.getD k 0)])[j]? =
          (evalStratPrefix S tau k)[j]? :=
        List.getElem?_append_left (by rw [evalStratPrefix_length]; exact hlt)
      rw [List.getD, h1]
      exact ih j hlt
    . have heq : j = k := by omega
      subst heq
      dsimp only [List.getD]
      rw [List.getElem?_append_right (by rw [evalStratPrefix_length]; exact Nat.le_refl _)]
      simp

/-- Annotate original existential variables `e` using universal prefix `sigma`. -/
def annVarMap (Phi : QBF) (sigma : List Bool) (v : Nat) : Nat :=
  ({ var := v, ann := sigma.take (Phi.univBeforeCount v) } : AnnVar).toNat

/-- **Definition 8 (`n`-Interpolant):** A `CircDAG` `S` with `n = Phi.univCount` outputs scoped to
`D_i cap E` such that for every `tau` and `i < n`, lifting `S_i` along `sigma = evalStratPrefix S tau i`
gives a `(sigma, tau)`-interpolant at coordinate `i`. -/
def IsNInterpolant (Phi : QBF) (S : CircDAG) : Prop :=
  S.wf /\
    S.outputs.length = Phi.univCount /\
    (forall i : Nat, i < Phi.univCount ->
      GateVarsIn S.nodes
        (fun v => Phi.isExist v = true /\ Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) v)
        (S.outputs.getD i 0)) /\
    (forall (tau : Nat -> Bool) (i : Nat), i < Phi.univCount ->
      let sigma := evalStratPrefix S tau i
      IsSigmaTauInterpolant Phi i sigma tau (mapGateVars (annVarMap Phi sigma) S.nodes)
        (S.outputs.getD i 0))

private theorem lookupVarList_getD {vs : List Nat} (hnd : vs.Nodup) {sigma : List Bool}
    (hlen : sigma.length = vs.length) {j : Nat} (hj : j < vs.length) :
    lookupVarList vs sigma (vs.getD j 0) = some (sigma.getD j false) := by
  induction vs generalizing sigma j with
  | nil => cases hj
  | cons u us ih =>
    cases sigma with
    | nil => cases hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ_inj] at hlen
      cases j with
      | zero => simp [lookupVarList, List.getD]
      | succ j' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        dsimp only [lookupVarList, List.getD]
        have hg0 : us.getD j' 0 = us[j'] := by
          dsimp only [List.getD]; rw [List.getElem?_eq_getElem hj]; rfl
        have hne : u = (u :: us)[j' + 1]?.getD 0 -> False := by
          intro heq; apply hnd.1
          have heq2 : u = us.getD j' 0 := heq
          rw [heq2, hg0]; exact List.getElem_mem hj
        split
        . contradiction
        . exact ih hnd.2 hlen hj

private theorem eval_expSlice_of_matrix_eval {Phi : QBF} (hvalid : IsValidQBF Phi)
    {rho : Nat -> Bool} (hmat : CNF.eval rho Phi.matrix = true)
    {sigma : List Bool} (hsig : sigma.length = Phi.univCount)
    (hagree : forall j : Nat, j < Phi.univCount ->
      rho (Phi.univVars.getD j 0) = sigma.getD j false) :
    (expSlice Phi sigma).eval (fun av => rho av.var) = true := by
  rw [eval_expSlice_eq_true_iff]
  intro sig' hsig' hcompat C hC hunsat
  have heq_sig : sig' = sigma := by
    apply List.ext_getElem
    . rw [hsig', hsig]
    . intro idx h1 h2
      dsimp only [compatPrefix] at hcompat
      rw [beq_iff_eq] at hcompat
      have htk := congrArg (fun xs : List Bool => xs[idx]?) hcompat
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2] at htk
      injection htk
  rw [heq_sig] at hunsat
  rw [heq_sig]
  dsimp only [CNF.eval] at hmat
  have hCeval := (List.all_eq_true.mp hmat) C hC
  rw [Clause.eval_eq_true_iff] at hCeval
  match hCeval with
  | Exists.intro l (And.intro hl hlt) =>
    by_cases hex : Phi.isExist l.var = true
    . dsimp only [AnnClause.eval]
      rw [List.any_eq_true]
      refine Exists.intro
        { av := { var := l.var, ann := sigma.take (Phi.univBeforeCount l.var) }, pos := l.pos }
        (And.intro ?_ ?_)
      . dsimp only [instClause]
        rw [List.mem_map]
        exact Exists.intro l (And.intro (List.mem_filter.mpr (And.intro hl hex)) rfl)
      . exact hlt
    . exfalso
      have hpref := hvalid.2 C hC l hl
      have hor := mem_univ_or_exist_of_mem_pref hpref
      have hu : Membership.mem Phi.univVars l.var := by
        cases hor with
        | inl h => exact h
        | inr h =>
          exfalso; apply hex
          dsimp only [QBF.isExist]; rw [List.contains_eq_mem, decide_eq_true_eq]; exact h
      have hid := List.mem_iff_getElem.mp hu
      match hid with
      | Exists.intro j (Exists.intro hj hju) =>
        have hj_lt : j < Phi.univCount := hj
        have hget_u : Phi.univVars.getD j 0 = l.var := by
          dsimp only [List.getD]; rw [List.getElem?_eq_getElem hj_lt]; exact hju
        have hsat_u : clauseSatByUniv Phi sigma C = true := by
          dsimp only [clauseSatByUniv]
          rw [List.any_eq_true]
          refine Exists.intro l (And.intro hl ?_)
          have hlk : univValue Phi sigma l.var = some (sigma.getD j false) := by
            dsimp only [univValue]
            rw [<- hget_u]
            exact lookupVarList_getD (nodup_univVars hvalid.1) hsig hj_lt
          rw [hlk]
          dsimp only [Lit.eval] at hlt
          rw [<- hget_u, hagree j hj_lt] at hlt
          revert hlt
          cases l.pos <;> cases sigma.getD j false <;> intro hlt
          . rfl
          . cases hlt
          . cases hlt
          . rfl
        rw [hsat_u] at hunsat
        cases hunsat

private theorem lookupVarList_some_iff {vs : List Nat} {sigma : List Bool} {v : Nat} {b : Bool} :
    lookupVarList vs sigma v = some b ->
      Exists fun j : Nat => j < vs.length /\ j < sigma.length /\
        vs.getD j 0 = v /\ sigma.getD j false = b := by
  induction vs generalizing sigma with
  | nil => intro h; cases sigma <;> simp [lookupVarList] at h
  | cons u us ih =>
    cases sigma with
    | nil => intro h; simp [lookupVarList] at h
    | cons s ss =>
      intro h
      dsimp only [lookupVarList] at h
      split at h
      . injection h with hs
        exact Exists.intro 0 (And.intro (by simp) (And.intro (by simp) (And.intro (by assumption) hs)))
      . match ih h with
        | Exists.intro j (And.intro hj1 (And.intro hj2 (And.intro hgv hgs))) =>
          exact Exists.intro (j + 1) (And.intro (by simp; omega) (And.intro (by simp; omega)
            (And.intro hgv hgs)))

private theorem expSlice_nil_subset_expPhi (Phi : QBF) (eta : AnnVar -> Bool)
    (h : (expPhi Phi).eval eta = true) : (expSlice Phi []).eval eta = true := by
  rw [eval_expSlice_eq_true_iff]
  rw [eval_expPhi_eq_true_iff] at h
  intro sig hlen _ C hC hunsat
  exact h sig hlen C hC hunsat

/-- Every unit clause in `tauUnitClauses` evaluates to true when `rho` matches `tau` on `tauDomain`. -/
theorem tauUnitClauses_eval_true (Phi : QBF) (i : Nat) (sigma : List Bool)
    (tau : Nat -> Bool) (rho : Nat -> Bool)
    (hagree : forall e : Nat, Membership.mem (tauDomain Phi i) e ->
      rho (annVarMap Phi sigma e) = tau e) :
    CNF.eval rho (tauUnitClauses Phi i sigma tau).toBussCNF = true := by
  dsimp only [CNF.eval, AnnCNF.toBussCNF, tauUnitClauses]
  rw [List.all_eq_true]
  intro c hc
  rw [List.mem_map] at hc
  match hc with
  | Exists.intro c0 (And.intro hc0 heq) =>
    subst heq
    rw [List.mem_map] at hc0
    match hc0 with
    | Exists.intro e (And.intro he heqc0) =>
      subst heqc0
      dsimp only [AnnClause.toBussClause, Clause.eval]
      rw [List.map_singleton]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      dsimp only [Lit.eval, AnnLit.toBussLit]
      have hrv := hagree e he
      dsimp only [annVarMap] at hrv
      rw [hrv]
      cases tau e <;> rfl

/-- **Proposition 9:** Every `n`-interpolant `S` for a valid false QBF `Phi` is a `WinningStrategy`. -/
theorem prop9_nInterpolant_is_winningStrategy {Phi : QBF} (hvalid : IsValidQBF Phi)
    (hunsat : (expPhi Phi).Unsat) {S : CircDAG} (hn : IsNInterpolant Phi S) :
    WinningStrategy Phi S := by
  refine And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 ?_))
  intro rho hcons
  cases hmat : CNF.eval rho Phi.matrix
  . rfl
  . exfalso
    cases hu : Phi.univCount with
    | zero =>
      have hexp : (expPhi Phi).eval (fun av => rho av.var) = true := by
        rw [eval_expPhi_eq_true_iff]
        intro sig hsig C hC hnsat
        have hsig_nil : sig = [] := List.eq_nil_of_length_eq_zero (by rw [hsig, hu])
        subst hsig_nil
        have hslice := eval_expSlice_of_matrix_eval hvalid hmat hsig (fun j hj => by rw [hu] at hj; cases hj)
        rw [eval_expSlice_eq_true_iff] at hslice
        exact hslice [] hsig rfl C hC hnsat
      have hf := hunsat (fun av => rho av.var)
      rw [hexp] at hf; cases hf
    | succ m =>
      let sigma_m := evalStratPrefix S rho m
      let p := evalNode S.nodes rho (S.outputs.getD m 0)
      let sigma := sigma_m ++ [p]
      have hsig_len : sigma.length = Phi.univCount := by
        dsimp only [sigma, sigma_m]; rw [List.length_append, evalStratPrefix_length, hu]; rfl
      have hagree : forall j : Nat, j < Phi.univCount ->
          rho (Phi.univVars.getD j 0) = sigma.getD j false := by
        intro j hj
        rw [hcons j hj]
        rw [hu] at hj
        by_cases hjm : j < m
        . dsimp only [sigma, sigma_m]
          have h1 : (evalStratPrefix S rho m ++ [p]).getD j false =
              (evalStratPrefix S rho m).getD j false := by
            dsimp only [List.getD]
            rw [List.getElem?_append_left (by rw [evalStratPrefix_length]; exact hjm)]
          rw [h1, evalStratPrefix_getD S rho m j hjm]
        . have hjeq : j = m := by omega
          subst hjeq
          dsimp only [sigma, sigma_m, List.getD]
          rw [List.getElem?_append_right (by rw [evalStratPrefix_length]; exact Nat.le_refl _),
            evalStratPrefix_length, Nat.sub_self]
          rfl
      let rho_ann : Nat -> Bool := fun v => rho (decodeAnnVar v).var
      have hphi_slice : CNF.eval rho_ann (expSlice Phi sigma).toBussCNF = true := by
        rw [annCNF_eval_toBussCNF_eq]
        have hfun : (fun av : AnnVar => rho_ann av.toNat) = (fun av : AnnVar => rho av.var) := by
          funext av; dsimp only [rho_ann]; rw [decodeAnnVar_toNat]
        rw [hfun]
        exact eval_expSlice_of_matrix_eval hvalid hmat hsig_len hagree
      have htau_unit : CNF.eval rho_ann (tauUnitClauses Phi m sigma_m rho).toBussCNF = true :=
        tauUnitClauses_eval_true Phi m sigma_m rho rho_ann (fun e _ => by
          dsimp only [rho_ann, annVarMap]; rw [decodeAnnVar_toNat])
      have hfull : CNF.eval rho_ann (sigmaTauCNF Phi m sigma_m rho p) = true := by
        dsimp only [sigmaTauCNF, CNF.eval, AnnCNF.toBussCNF]
        rw [List.map_append, List.all_append, Bool.and_eq_true]
        exact And.intro hphi_slice htau_unit
      have hsig_interp := hn.2.2.2 rho m (by rw [hu]; exact Nat.lt_succ_self m)
      have heval_eq : evalNode (mapGateVars (annVarMap Phi sigma_m) S.nodes) rho_ann
          (S.outputs.getD m 0) = p := by
        have hlt : S.outputs.getD m 0 < S.nodes.length :=
          (hn.2.2.1 m (by rw [hu]; exact Nat.lt_succ_self m)).lt
        rw [evalNode_mapGateVars (annVarMap Phi sigma_m) hn.1.1 rho_ann hlt]
        have hfn : (fun v => rho_ann (annVarMap Phi sigma_m v)) = rho := by
          funext v; dsimp only [rho_ann, annVarMap]; rw [decodeAnnVar_toNat]
        rw [hfn]
      cases hp : p
      . rw [hp] at hfull
        have ht := hsig_interp.2.1 rho_ann hfull
        rw [heval_eq, hp] at ht; cases ht
      . rw [hp] at hfull
        have hf := hsig_interp.2.2 rho_ann hfull
        rw [heval_eq, hp] at hf; cases hf

private def extendSigma (S : CircDAG) (Phi : QBF) (rho : Nat -> Bool)
    (sigmaP : List Bool) : Nat -> List Bool
  | 0 => sigmaP
  | k + 1 =>
    let sk := extendSigma S Phi rho sigmaP k
    sk ++ [evalNode S.nodes (fun v => rho (annVarMap Phi sk v)) (S.outputs.getD (sigmaP.length + k) 0)]

private theorem extendSigma_length (S : CircDAG) (Phi : QBF) (rho : Nat -> Bool)
    (sigmaP : List Bool) (d : Nat) :
    (extendSigma S Phi rho sigmaP d).length = sigmaP.length + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [extendSigma]; rw [List.length_append, ih]; simp; omega

private theorem extendSigma_take (S : CircDAG) (Phi : QBF) (rho : Nat -> Bool)
    (sigmaP : List Bool) (d : Nat) :
    (extendSigma S Phi rho sigmaP d).take sigmaP.length = sigmaP := by
  induction d with
  | zero => simp [extendSigma]
  | succ d ih =>
    dsimp only [extendSigma]
    rw [List.take_append_of_le_length (by rw [extendSigma_length]; omega)]
    exact ih

private theorem extendSigma_take_le (S : CircDAG) (Phi : QBF) (rho : Nat -> Bool)
    (sigmaP : List Bool) {k d : Nat} (hkd : k <= d) :
    (extendSigma S Phi rho sigmaP d).take (sigmaP.length + k) =
      extendSigma S Phi rho sigmaP k := by
  induction d with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact extendSigma_take S Phi rho sigmaP 0
  | succ d ih =>
    by_cases hle : k <= d
    . dsimp only [extendSigma]
      rw [List.take_append_of_le_length (by rw [extendSigma_length]; omega)]
      exact ih hle
    . have heq : k = d + 1 := by omega
      subst heq
      rw [<- extendSigma_length S Phi rho sigmaP (d + 1), List.take_length]

private theorem extendSigma_getD_ge (S : CircDAG) (Phi : QBF) (rho : Nat -> Bool)
    (sigmaP : List Bool) {k d : Nat} (hk : k < d) :
    (extendSigma S Phi rho sigmaP d).getD (sigmaP.length + k) false =
      evalNode S.nodes (fun v => rho (annVarMap Phi (extendSigma S Phi rho sigmaP k) v))
        (S.outputs.getD (sigmaP.length + k) 0) := by
  induction d with
  | zero => cases hk
  | succ d ih =>
    dsimp only [extendSigma]
    by_cases hlt : k < d
    . dsimp only [List.getD]
      rw [List.getElem?_append_left (by rw [extendSigma_length]; omega)]
      exact ih hlt
    . have heq : k = d := by omega
      subst heq
      dsimp only [List.getD]
      rw [List.getElem?_append_right (by rw [extendSigma_length]; exact Nat.le_refl _),
        extendSigma_length, Nat.sub_self]
      rfl

private theorem thm10_backward_side {Phi : QBF} (hvalid : IsValidQBF Phi) {S : CircDAG}
    (hws : WinningStrategy Phi S) (tau : Nat -> Bool) {i : Nat} (hi : i < Phi.univCount)
    (p : Bool) (rho : Nat -> Bool)
    (hphi : CNF.eval rho (sigmaTauCNF Phi i (evalStratPrefix S tau i) tau p) = true) :
    evalNode (mapGateVars (annVarMap Phi (evalStratPrefix S tau i)) S.nodes) rho
      (S.outputs.getD i 0) = !p := by
  let sigma := evalStratPrefix S tau i
  have hsig_len : sigma.length = i := evalStratPrefix_length S tau i
  have hi_lt : S.outputs.getD i 0 < S.nodes.length := (hws.2.2.1 i hi).lt
  cases hval : evalNode (mapGateVars (annVarMap Phi sigma) S.nodes) rho (S.outputs.getD i 0) == !p
  . exfalso
    have hev : evalNode (mapGateVars (annVarMap Phi sigma) S.nodes) rho (S.outputs.getD i 0) = p := by
      cases h1 : evalNode (mapGateVars (annVarMap Phi sigma) S.nodes) rho (S.outputs.getD i 0) <;>
        cases h2 : p <;> simp_all
    let sigmaP := sigma ++ [p]
    have hsp_len : sigmaP.length = i + 1 := by dsimp only [sigmaP]; rw [List.length_append, hsig_len]; rfl
    let rem := Phi.univCount - (i + 1)
    let sigmaFull := extendSigma S Phi rho sigmaP rem
    have hsf_len : sigmaFull.length = Phi.univCount := by
      dsimp only [sigmaFull]; rw [extendSigma_length, hsp_len]; omega
    let tauFull : Nat -> Bool := fun v => rho (annVarMap Phi sigmaFull v)
    let rho' := overlayUniv Phi.univVars sigmaFull tauFull
    have hrho'_mat : CNF.eval rho' Phi.matrix = false := by
      apply hws.2.2.2 rho'
      intro j hj
      dsimp only [rho']
      rw [overlayUniv_getD (nodup_univVars hvalid.1) hsf_len tauFull hj]
      have hvars_j := hws.2.2.1 j hj
      have hcongr_ex : evalNode S.nodes rho' (S.outputs.getD j 0) =
          evalNode S.nodes tauFull (S.outputs.getD j 0) := by
        apply evalNode_congr hvars_j
        intro v hv
        dsimp only [rho']
        exact overlayUniv_of_not_mem Phi.univVars sigmaFull tauFull (fun hu =>
          univ_exist_disjoint hvalid.1 hu (by
            have hvex := hv.1
            dsimp only [QBF.isExist] at hvex; rw [List.contains_eq_mem, decide_eq_true_eq] at hvex
            exact hvex))
      rw [hcongr_ex]
      by_cases hji : j < i
      . have hsf_eq : sigmaFull.getD j false = sigma.getD j false := by
          have htk := congrArg (fun xs : List Bool => xs[j]?)
            (extendSigma_take S Phi rho sigmaP rem)
          dsimp only [List.getD]
          rw [List.getElem?_take_of_lt (by rw [hsp_len]; omega)] at htk
          rw [htk]
          dsimp only [sigmaP]
          rw [List.getElem?_append_left (by rw [hsig_len]; exact hji)]
        rw [hsf_eq, evalStratPrefix_getD S tau i j hji]
        symm
        apply evalNode_congr hvars_j
        intro v hv
        have hbc : Phi.univBeforeCount v <= j :=
          (mem_depVars_exist_iff_univBeforeCount_le hvalid.1 hv.1 hj).mp hv.2
        have htau_eq : tauFull v = rho (annVarMap Phi sigma v) := by
          dsimp only [tauFull, annVarMap]
          have htk1 : sigmaFull.take (Phi.univBeforeCount v) = sigma.take (Phi.univBeforeCount v) := by
            have h1 := extendSigma_take S Phi rho sigmaP rem
            have h2 := congrArg (fun xs : List Bool => xs.take (Phi.univBeforeCount v)) h1
            rw [List.take_take, Nat.min_eq_left (by rw [hsp_len]; omega)] at h2
            rw [h2]
            dsimp only [sigmaP]
            rw [List.take_append_of_le_length (by rw [hsig_len]; omega)]
          rw [htk1]
        rw [htau_eq]
        cases i with
        | zero => cases hji
        | succ m =>
          have hdom : Membership.mem (tauDomain Phi (m + 1)) v := by
            dsimp only [tauDomain]
            rw [List.mem_filter]
            exact And.intro (depVars_mono_of_le hvalid.1 (by omega) (by omega) hv.1 hv.2) hv.1
          have hunit : CNF.eval rho (tauUnitClauses Phi (m + 1) sigma tau).toBussCNF = true := by
            dsimp only [sigmaTauCNF, CNF.eval, AnnCNF.toBussCNF] at hphi
            rw [List.map_append, List.all_append, Bool.and_eq_true] at hphi
            exact hphi.2
          dsimp only [CNF.eval, AnnCNF.toBussCNF, tauUnitClauses] at hunit
          rw [List.all_eq_true] at hunit
          have hc := hunit [{ var := (annVarMap Phi sigma v), pos := tau v }] (by
            rw [List.mem_map]
            refine Exists.intro
              [{ av := { var := v, ann := sigma.take (Phi.univBeforeCount v) }, pos := tau v }]
              (And.intro ?_ rfl)
            rw [List.mem_map]; exact Exists.intro v (And.intro hdom rfl))
          dsimp only [Clause.eval] at hc
          rw [List.any_cons, List.any_nil, Bool.or_false] at hc
          dsimp only [Lit.eval, annVarMap] at hc
          dsimp only [Lit.eval, annVarMap]
          cases htv : tau v <;> rw [htv] at hc <;>
            cases hrv : rho ({ var := v, ann := List.take (Phi.univBeforeCount v) sigma } : AnnVar).toNat <;>
            simp_all
      . by_cases hjeq : j = i
        . have hsf_eq : sigmaFull.getD j false = p := by
            rw [hjeq]
            have htk := congrArg (fun xs : List Bool => xs[i]?)
              (extendSigma_take S Phi rho sigmaP rem)
            dsimp only [List.getD]
            rw [List.getElem?_take_of_lt (by rw [hsp_len]; omega)] at htk
            rw [htk]
            dsimp only [sigmaP]
            rw [List.getElem?_append_right (by rw [hsig_len]; exact Nat.le_refl _),
              hsig_len, Nat.sub_self]
            rfl
          rw [hsf_eq, hjeq]
          rw [<- hev, evalNode_mapGateVars (annVarMap Phi sigma) hws.1.1 rho hi_lt]
          symm
          apply evalNode_congr (hws.2.2.1 i hi)
          intro v hv
          have hbc : Phi.univBeforeCount v <= i :=
            (mem_depVars_exist_iff_univBeforeCount_le hvalid.1 hv.1 hi).mp hv.2
          dsimp only [tauFull, annVarMap]
          have h1 := extendSigma_take S Phi rho sigmaP rem
          have h2 := congrArg (fun xs : List Bool => xs.take (Phi.univBeforeCount v)) h1
          rw [List.take_take, Nat.min_eq_left (by rw [hsp_len]; omega)] at h2
          rw [h2]
          dsimp only [sigmaP]
          rw [List.take_append_of_le_length (by rw [hsig_len]; omega)]
        . have hij : i + 1 <= j := by omega
          let d := j - (i + 1)
          have hd_rem : d < rem := by omega
          have hjeq' : j = sigmaP.length + d := by rw [hsp_len]; omega
          rw [hjeq']
          dsimp only [sigmaFull]
          rw [extendSigma_getD_ge S Phi rho sigmaP hd_rem]
          rw [<- hjeq']
          symm
          apply evalNode_congr hvars_j
          intro v hv
          have hbc : Phi.univBeforeCount v <= j :=
            (mem_depVars_exist_iff_univBeforeCount_le hvalid.1 hv.1 hj).mp hv.2
          dsimp only [tauFull, annVarMap]
          have h1 := extendSigma_take_le S Phi rho sigmaP (Nat.le_of_lt hd_rem)
          have h2 := congrArg (fun xs : List Bool => xs.take (Phi.univBeforeCount v)) h1
          rw [List.take_take, Nat.min_eq_left (by rw [hsp_len]; omega)] at h2
          rw [h2]
    dsimp only [CNF.eval] at hrho'_mat
    cases hfa : List.find? (fun C => !(C.eval rho')) Phi.matrix with
    | none =>
      have hall : Phi.matrix.all (fun C => C.eval rho') = true := by
        rw [List.all_eq_true]
        intro C hC
        cases hce : C.eval rho'
        . exfalso
          have hne := List.find?_eq_none.mp hfa C hC
          simp [hce] at hne
        . rfl
      rw [hall] at hrho'_mat; cases hrho'_mat
    | some C =>
      have hfind := List.find?_some hfa
      have hCm := List.mem_of_find?_eq_some hfa
      simp only [Bool.not_eq_true'] at hfind
      have hunsat_u : clauseSatByUniv Phi sigmaFull C = false := by
        cases hcu : clauseSatByUniv Phi sigmaFull C
        . rfl
        . exfalso
          dsimp only [clauseSatByUniv] at hcu
          rw [List.any_eq_true] at hcu
          match hcu with
          | Exists.intro l (And.intro hl hsat) =>
            cases huv : univValue Phi sigmaFull l.var with
            | none => rw [huv] at hsat; cases hsat
            | some b =>
              rw [huv] at hsat
              dsimp only [univValue] at huv
              match lookupVarList_some_iff huv with
              | Exists.intro j (And.intro hj1 (And.intro _ (And.intro hgu hgs))) =>
                have hrv : rho' l.var = b := by
                  dsimp only [rho']; rw [<- hgu, overlayUniv_getD (nodup_univVars hvalid.1) hsf_len tauFull hj1, hgs]
                have hl_true : l.eval rho' = true := by
                  dsimp only [Lit.eval]; rw [hrv]
                  cases hlp : l.pos <;> cases b
                  . rfl
                  . simp [hlp] at hsat
                  . simp [hlp] at hsat
                  . rfl
                exact absurd (Exists.intro l (And.intro hl hl_true)) (by
                  intro hbad; rw [<- Clause.eval_eq_true_iff] at hbad; rw [hbad] at hfind; cases hfind)
      have hslice_eval : (expSlice Phi sigmaP).eval (fun av => rho av.toNat) = true := by
        rw [<- annCNF_eval_toBussCNF_eq]
        dsimp only [sigmaTauCNF, CNF.eval, AnnCNF.toBussCNF] at hphi
        rw [List.map_append, List.all_append, Bool.and_eq_true] at hphi
        exact hphi.1
      rw [eval_expSlice_eq_true_iff] at hslice_eval
      have hcompat : compatPrefix sigmaFull sigmaP = true := by
        dsimp only [compatPrefix]
        rw [beq_iff_eq]
        exact extendSigma_take S Phi rho sigmaP rem
      have hinst_true := hslice_eval sigmaFull hsf_len hcompat C hCm hunsat_u
      dsimp only [AnnClause.eval] at hinst_true
      rw [List.any_eq_true] at hinst_true
      match hinst_true with
      | Exists.intro al (And.intro hal halt) =>
        dsimp only [instClause] at hal
        rw [List.mem_map] at hal
        match hal with
        | Exists.intro l (And.intro hl heq_al) =>
          rw [List.mem_filter] at hl
          have hle_false : l.eval rho' = false := by
            cases hle : l.eval rho'
            . rfl
            . exfalso
              have hc : C.eval rho' = true :=
                Clause.eval_eq_true_iff.mpr (Exists.intro l (And.intro hl.1 hle))
              rw [hc] at hfind; cases hfind
          have hr_ex : rho' l.var = tauFull l.var := by
            dsimp only [rho']
            exact overlayUniv_of_not_mem Phi.univVars sigmaFull tauFull (fun hu =>
              univ_exist_disjoint hvalid.1 hu (by
                have hx := hl.2
                dsimp only [QBF.isExist] at hx; rw [List.contains_eq_mem, decide_eq_true_eq] at hx
                exact hx))
          subst heq_al
          dsimp only [AnnLit.eval, tauFull, annVarMap] at halt hr_ex
          dsimp only [Lit.eval] at hle_false
          rw [hr_ex] at hle_false
          rw [hle_false] at halt; cases halt
  . exact beq_iff_eq.mp hval

/-- **Theorem 10:** Under `IsValidQBF Phi` and false QBF `(expPhi Phi).Unsat`, a `CircDAG`
is a `WinningStrategy` iff it is an `n`-interpolant (`IsNInterpolant`). -/
theorem thm10_winningStrategy_iff_nInterpolant {Phi : QBF} (hvalid : IsValidQBF Phi)
    (hunsat : (expPhi Phi).Unsat) (S : CircDAG) :
    WinningStrategy Phi S <-> IsNInterpolant Phi S := by
  constructor
  . intro hws
    refine And.intro hws.1 (And.intro hws.2.1 (And.intro hws.2.2.1 ?_))
    intro tau i hi
    refine And.intro ?_ (And.intro ?_ ?_)
    . have hg := gateVarsIn_mapGateVars (annVarMap Phi (evalStratPrefix S tau i)) (hws.2.2.1 i hi)
      refine GateVarsIn.mono (fun w hw => ?_) hg
      match hw with
      | Exists.intro v (And.intro hv heqw) =>
        exact Exists.intro v (And.intro hv.1 (And.intro
          ((mem_depVars_exist_iff_univBeforeCount_le hvalid.1 hv.1 hi).mp hv.2) heqw.symm))
    . intro rho hphi
      exact thm10_backward_side hvalid hws tau hi false rho hphi
    . intro rho hphi
      exact thm10_backward_side hvalid hws tau hi true rho hphi
  . intro hn
    exact prop9_nInterpolant_is_winningStrategy hvalid hunsat hn

/-! ## Section 3: Linear-Size Coordinated Construction (`Proposition 12`, `Lemma 11`) -/

/-- Universal annotation associated with an `ExpResLine` (`sigma` for axioms, `piv.ann` for resolutions). -/
def lineAnn : ExpResLine -> List Bool
  | .ax _ sigma _ => sigma
  | .res piv _ _ _ => piv.ann

/-- Shared DAG construction state across universal levels `i = 0 .. n - 1`. -/
structure CoordState where
  -- Accumulated DAG gates (`0` = `.const true`, `1` = `.const false`).
  nodes : List Gate
  -- Per-line list of `H_{mu_r}^k` gate indices for `k = 0 .. i`.
  hTable : List (List Nat)
  -- Strategy output gate indices `[out_0, ..., out_{i-1}]`.
  prevOuts : List Nat
  deriving DecidableEq, Repr

/-- Single-line step emitting `(I_i^r, J_i^r)` gates (`<= 8` gates) at universal level `i`. -/
def coordLineStep (Phi : QBF) (i : Nat) (hRow : List Nat)
    (acc : Prod (List Gate) (Prod (List Nat) (List Nat))) (line : ExpResLine) :
    Prod (List Gate) (Prod (List Nat) (List Nat)) :=
  let nodes := acc.1
  let iOuts := acc.2.1
  let jOuts := acc.2.2
  match line with
  | .ax _ mu _ =>
    let hi := hRow.getD i 0
    let negH := nodes.length
    if !(mu.getD i false) then
      (nodes ++ [.neg hi], iOuts ++ [negH], jOuts ++ [0])
    else
      (nodes ++ [.neg hi], iOuts ++ [0], jOuts ++ [negH])
  | .res piv _ li ri =>
    let i1 := iOuts.getD li 0
    let i2 := iOuts.getD ri 0
    let j1 := jOuts.getD li 0
    let j2 := jOuts.getD ri 0
    let k := Phi.univBeforeCount piv.var
    if k <= i then
      let hk := hRow.getD k 0
      let b := nodes.length
      let newGates : List Gate :=
        [ .var piv.var, .neg b
        , .ite (b + 1) i1 i2, .and i1 i2, .ite hk (b + 2) (b + 3)
        , .ite (b + 1) j1 j2, .and j1 j2, .ite hk (b + 5) (b + 6) ]
      (nodes ++ newGates, iOuts ++ [b + 4], jOuts ++ [b + 7])
    else
      let hi := hRow.getD i 0
      let b := nodes.length
      if !(piv.ann.getD i false) then
        let newGates : List Gate :=
          [ .or i1 i2, .and i1 i2, .ite hi b (b + 1), .and j1 j2 ]
        (nodes ++ newGates, iOuts ++ [b + 2], jOuts ++ [b + 3])
      else
        let newGates : List Gate :=
          [ .and i1 i2, .or j1 j2, .and j1 j2, .ite hi (b + 1) (b + 2) ]
        (nodes ++ newGates, iOuts ++ [b], jOuts ++ [b + 3])

/-- Line-level output state (`nodes`, `iOuts`, `jOuts`) built for level `i`. -/
def coordLevelOutputs (Phi : QBF) (pi : ExpResProof) (i : Nat) (st : CoordState) :
    Prod (List Gate) (Prod (List Nat) (List Nat)) :=
  (pi.zip st.hTable).foldl (fun acc p => coordLineStep Phi i p.2 acc p.1) (st.nodes, [], [])

/-- Single-line `H`-table update pushing `H_{\mu_r}^{i+1} = H_{\mu_r}^i && (mu_r[i] <-> out_i)`. -/
def coordHStep (i outI negOut : Nat) (acc : Prod (List Gate) (List (List Nat)))
    (p : Prod ExpResLine (List Nat)) : Prod (List Gate) (List (List Nat)) :=
  let nodes := acc.1
  let cond := if (lineAnn p.1).getD i false then outI else negOut
  let hrNext := nodes.length
  (nodes ++ [.and (p.2.getD i 0) cond], acc.2 ++ [p.2 ++ [hrNext]])

/-- Advance `CoordState` across universal level `i`, recording `out_i` and updating `hTable`. -/
def coordLevelStep (Phi : QBF) (pi : ExpResProof) (st : CoordState) (i : Nat) : CoordState :=
  let res1 := coordLevelOutputs Phi pi i st
  let outI := res1.2.1.getLastD 0
  let negOut := res1.1.length
  let nodesNeg := res1.1 ++ [.neg outI]
  let resH := (pi.zip st.hTable).foldl (coordHStep i outI negOut) (nodesNeg, [])
  { nodes := resH.1, hTable := resH.2, prevOuts := st.prevOuts ++ [outI] }

/-- Run `coordLevelStep` across all `i = 0 .. Phi.univCount - 1`. -/
def coordInterpState (Phi : QBF) (pi : ExpResProof) : CoordState :=
  let st0 : CoordState :=
    { nodes := [.const true, .const false], hTable := List.replicate pi.length [0], prevOuts := [] }
  (List.range Phi.univCount).foldl (coordLevelStep Phi pi) st0

/-- Coordinated shared-DAG strategy extractor (`Section 4.3`): returns the empty `0`-gate DAG
when `pi = []` or `Phi.univCount = 0`, otherwise shares `H_\mu^k` gates across all `n` levels. -/
def coordInterp (Phi : QBF) (pi : ExpResProof) : CircDAG :=
  if pi.isEmpty || Phi.univCount == 0 then
    { nodes := [], outputs := [] }
  else
    let st := coordInterpState Phi pi
    { nodes := st.nodes, outputs := st.prevOuts }

private theorem coordLineStep_len_le (Phi : QBF) (i : Nat) (hRow : List Nat)
    (acc : Prod (List Gate) (Prod (List Nat) (List Nat))) (line : ExpResLine) :
    (coordLineStep Phi i hRow acc line).1.length <= acc.1.length + 8 /\
      (coordLineStep Phi i hRow acc line).2.1.length = acc.2.1.length + 1 /\
      (coordLineStep Phi i hRow acc line).2.2.length = acc.2.2.length + 1 := by
  cases line with
  | ax _ mu _ =>
    dsimp only [coordLineStep]
    cases !(mu.getD i false) <;> simp <;> omega
  | res piv _ _ _ =>
    dsimp only [coordLineStep]
    split
    . exact And.intro (by simp) (And.intro (by simp) (by simp))
    . cases !(piv.ann.getD i false) <;>
        exact And.intro (by simp) (And.intro (by simp) (by simp))

private theorem coordLevelOutputs_len (Phi : QBF) (pi : ExpResProof) (i : Nat) (st : CoordState)
    (hle : st.hTable.length = pi.length) :
    (coordLevelOutputs Phi pi i st).1.length <= st.nodes.length + 8 * pi.length /\
      (coordLevelOutputs Phi pi i st).2.1.length = pi.length /\
      (coordLevelOutputs Phi pi i st).2.2.length = pi.length := by
  dsimp only [coordLevelOutputs]
  have hgen : forall (pairs : List (Prod ExpResLine (List Nat)))
      (init : Prod (List Gate) (Prod (List Nat) (List Nat))),
      let r := pairs.foldl (fun acc p => coordLineStep Phi i p.2 acc p.1) init
      r.1.length <= init.1.length + 8 * pairs.length /\
        r.2.1.length = init.2.1.length + pairs.length /\
        r.2.2.length = init.2.2.length + pairs.length := by
    intro pairs
    induction pairs with
    | nil => intro init; simp
    | cons p ps ih =>
      intro init
      dsimp only [List.foldl_cons]
      have h1 := coordLineStep_len_le Phi i p.2 init p.1
      have h2 := ih (coordLineStep Phi i p.2 init p.1)
      simp only [List.length_cons]
      omega
  have hg := hgen (pi.zip st.hTable) (st.nodes, [], [])
  have hzip : (pi.zip st.hTable).length = pi.length := by
    rw [List.length_zip, hle, Nat.min_self]
  rw [hzip] at hg
  simpa using hg

private theorem coordHStep_fold_len (i outI negOut : Nat)
    (pairs : List (Prod ExpResLine (List Nat)))
    (init : Prod (List Gate) (List (List Nat))) :
    let r := pairs.foldl (coordHStep i outI negOut) init
    r.1.length = init.1.length + pairs.length /\
      r.2.length = init.2.length + pairs.length := by
  induction pairs generalizing init with
  | nil => simp
  | cons p ps ih =>
    dsimp only [List.foldl_cons]
    have h1 : (coordHStep i outI negOut init p).1.length = init.1.length + 1 := by
      dsimp only [coordHStep]; rw [List.length_append]; rfl
    have h2 : (coordHStep i outI negOut init p).2.length = init.2.length + 1 := by
      dsimp only [coordHStep]; rw [List.length_append]; rfl
    have hih := ih (coordHStep i outI negOut init p)
    rw [h1, h2] at hih
    simp only [List.length_cons]
    omega

private theorem coordLevelStep_len (Phi : QBF) (pi : ExpResProof) (st : CoordState) (i : Nat)
    (hle : st.hTable.length = pi.length) (hne : 1 <= pi.length) :
    (coordLevelStep Phi pi st i).nodes.length <= st.nodes.length + 10 * pi.length /\
      (coordLevelStep Phi pi st i).hTable.length = pi.length /\
      (coordLevelStep Phi pi st i).prevOuts.length = st.prevOuts.length + 1 := by
  dsimp only [coordLevelStep]
  have ho := coordLevelOutputs_len Phi pi i st hle
  have hhs := coordHStep_fold_len i ((coordLevelOutputs Phi pi i st).2.1.getLastD 0)
    (coordLevelOutputs Phi pi i st).1.length (pi.zip st.hTable)
    ((coordLevelOutputs Phi pi i st).1 ++ [.neg ((coordLevelOutputs Phi pi i st).2.1.getLastD 0)], [])
  have hzip : (pi.zip st.hTable).length = pi.length := by
    rw [List.length_zip, hle, Nat.min_self]
  rw [hzip] at hhs
  simp only [List.length_append, List.length_cons, List.length_nil] at hhs
  refine And.intro ?_ (And.intro ?_ ?_)
  . omega
  . rw [hhs.2]; simp
  . rw [List.length_append]; rfl

/-- **Proposition 12 (`[Slivovsky24-P2-5]`):** For every `Phi` and `pi`, `coordInterp Phi pi` emits
at most `12 * pi.length * Phi.univCount` gates (in particular, `0` gates whenever `pi = []` or
`Phi.univCount = 0`). -/
theorem prop12_coordInterp_gateSize_le (Phi : QBF) (pi : ExpResProof) :
    (coordInterp Phi pi).gateSize <= 12 * pi.length * Phi.univCount := by
  dsimp only [coordInterp, CircDAG.gateSize]
  by_cases hemp : (pi.isEmpty || Phi.univCount == 0) = true
  . rw [ite_true_of hemp]; simp
  . rw [ite_false_of hemp]
    have hm : 1 <= pi.length := by
      cases pi with
      | nil => exfalso; apply hemp; simp
      | cons _ _ => simp
    have hn : 1 <= Phi.univCount := by
      cases hu : Phi.univCount with
      | zero => exfalso; apply hemp; simp [hu]
      | succ _ => simp
    dsimp only [coordInterpState]
    have hfold : forall k : Nat,
        let r := (List.range k).foldl (coordLevelStep Phi pi)
          { nodes := [.const true, .const false], hTable := List.replicate pi.length [0], prevOuts := [] }
        r.nodes.length <= 2 + 10 * pi.length * k /\
          r.hTable.length = pi.length /\ r.prevOuts.length = k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hs := coordLevelStep_len Phi pi _ k ih.2.1 hm
        refine And.intro ?_ (And.intro hs.2.1 ?_)
        . have hmul : 10 * pi.length * (k + 1) = 10 * pi.length * k + 10 * pi.length := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        . rw [hs.2.2, ih.2.2]
    have hf := hfold Phi.univCount
    have hle12 : 2 + 10 * pi.length * Phi.univCount <= 12 * pi.length * Phi.univCount := by
      have hmn : 1 <= pi.length * Phi.univCount := Nat.mul_pos hm hn
      have h12 : 12 * (pi.length * Phi.univCount) =
          10 * (pi.length * Phi.univCount) + 2 * (pi.length * Phi.univCount) := by
        omega
      rw [Nat.mul_assoc, Nat.mul_assoc, h12]
      omega
    exact Nat.le_trans hf.1 hle12

/-- Outputs count of `coordInterp Phi pi` matches `Phi.univCount` whenever `pi != []`. -/
theorem coordInterp_outputs_length (Phi : QBF) {pi : ExpResProof} (hne : pi != []) :
    (coordInterp Phi pi).outputs.length = Phi.univCount := by
  dsimp only [coordInterp]
  cases hu : Phi.univCount with
  | zero =>
    have hc : (pi.isEmpty || (0 == 0)) = true := by simp
    rw [ite_true_of hc]; rfl
  | succ k =>
    have hemp : pi.isEmpty = false := by cases pi with | nil => cases hne | cons _ _ => rfl
    have hc : (pi.isEmpty || (k + 1 == 0)) = false := by simp [hemp]
    simp only [hc, Bool.false_eq_true, ite_false]
    dsimp only [coordInterpState]
    have hm : 1 <= pi.length := by cases pi with | nil => cases hne | cons _ _ => simp
    have hfold : forall n : Nat,
        let r := (List.range n).foldl (coordLevelStep Phi pi)
          { nodes := [.const true, .const false], hTable := List.replicate pi.length [0], prevOuts := [] }
        r.hTable.length = pi.length /\ r.prevOuts.length = n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hs := coordLevelStep_len Phi pi _ n ih.1 hm
        exact And.intro hs.2.1 (by rw [hs.2.2, ih.2])
    simpa [hu] using (hfold (k + 1)).2

/-- **Lemma 11:** For any `Exp+Res` refutation `pi` of `Phi`, partial universal prefix `sigma`, and
Boolean `p`, the symmetric interpolant `symInterpDAG` on the `(expSlice Phi (sigma ++ [p]),
expDiff Phi (sigma ++ [p]))` bipartition yields a valid `CircDAG` computing an exact `Def 2`
interpolant between `phi_{sigma, u_i = p}` and `exp(Phi) \ phi_{sigma, u_i = p}`. -/
theorem lem11_fixed_coord_interpolant (Phi : QBF) (pi : ExpResProof) (href : pi.Refutes Phi)
    (sigma : List Bool) (p : Bool) :
    let pred : List Bool -> Bool := fun mu => compatPrefix mu (sigma ++ [p])
    let dag := symInterpDAG (expSlice Phi (sigma ++ [p])).toBussCNF
      (expDiff Phi (sigma ++ [p])).toBussCNF (pi.toResRefProofBy pred)
    dag.wf /\
      IsInterpolant (expSlice Phi (sigma ++ [p])).toBussCNF
        (expDiff Phi (sigma ++ [p])).toBussCNF dag.nodes (dag.outputs.getD 0 0) := by
  have hex : expFilter Phi (fun mu => !(compatPrefix mu (sigma ++ [p]))) = expDiff Phi (sigma ++ [p]) := rfl
  have hinc : expFilter Phi (fun mu => compatPrefix mu (sigma ++ [p])) = expSlice Phi (sigma ++ [p]) := rfl
  have href' := href.toResRefProofBy (fun mu => compatPrefix mu (sigma ++ [p]))
  rw [hinc, hex] at href'
  exact thm4_symInterp_interpolant _ _ _ href'

/-! ## Section 4: `n`-Interpolant Soundness (`Proposition 13`) -/

/-- Existential variable predicate asserting `v` is existential with fewer than `k` preceding universals. -/
def existBefore (Phi : QBF) (k v : Nat) : Prop :=
  Phi.isExist v = true /\ Phi.univBeforeCount v < k

/-- Monotonicity of `existBefore` with respect to the universal-prefix bound `k`. -/
theorem existBefore_mono {Phi : QBF} {k1 k2 : Nat} (hle : k1 <= k2) {v : Nat}
    (hv : existBefore Phi k1 v) : existBefore Phi k2 v :=
  And.intro hv.1 (Nat.lt_of_lt_of_le hv.2 hle)

/-- Characterization of `existBefore (i + 1) v` via dependency on the `i`-th universal variable. -/
theorem existBefore_succ_iff {Phi : QBF} (hnd : Phi.prefVars.Nodup)
    {i v : Nat} (hi : i < Phi.univCount) :
    existBefore Phi (i + 1) v <->
      (Phi.isExist v = true /\ Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) v) := by
  constructor
  . intro h
    exact And.intro h.1 ((mem_depVars_exist_iff_univBeforeCount_le hnd h.1 hi).mpr (by have := h.2; omega))
  . intro h
    exact And.intro h.1 (Nat.lt_succ_of_le ((mem_depVars_exist_iff_univBeforeCount_le hnd h.1 hi).mp h.2))

/-- Membership in `tauDomain Phi (i + 1)` coincides with `existBefore Phi (i + 1)`. -/
theorem mem_tauDomain_succ_iff {Phi : QBF} (hnd : Phi.prefVars.Nodup)
    {i v : Nat} (hi : i < Phi.univCount) :
    Membership.mem (tauDomain Phi (i + 1)) v <-> existBefore Phi (i + 1) v := by
  dsimp only [tauDomain]
  rw [List.mem_filter, and_comm, existBefore_succ_iff hnd hi]

private def RefOk (nodes : List Gate) (P : Nat -> Prop) (bound ref : Nat) : Prop :=
  (ref < nodes.length /\ GateVarsIn nodes P ref) \/ (nodes.length <= ref /\ ref < bound)

private theorem RefOk.lt {nodes : List Gate} {P : Nat -> Prop} {bound ref : Nat}
    (h : RefOk nodes P bound ref) : ref < bound \/ ref < nodes.length := by
  cases h with | inl h1 => exact Or.inr h1.1 | inr h2 => exact Or.inl h2.2

private def Gate.okAt (nodes : List Gate) (P : Nat -> Prop) (bound : Nat) : Gate -> Prop
  | .const _ => True
  | .var v => P v
  | .neg a => RefOk nodes P bound a
  | .and a b => RefOk nodes P bound a /\ RefOk nodes P bound b
  | .or a b => RefOk nodes P bound a /\ RefOk nodes P bound b
  | .ite c a b => RefOk nodes P bound c /\ RefOk nodes P bound a /\ RefOk nodes P bound b

private theorem Gate.okAt_refsBelow {nodes : List Gate} {P : Nat -> Prop} {bound : Nat} {g : Gate}
    (hle : nodes.length <= bound) (h : g.okAt nodes P bound) : g.refsBelow bound := by
  have hr : forall r, RefOk nodes P bound r -> r < bound := fun r hx =>
    match hx with | Or.inl h1 => Nat.lt_of_lt_of_le h1.1 hle | Or.inr h2 => h2.2
  cases g with
  | const _ => trivial
  | var _ => trivial
  | neg a => exact hr a h
  | and a b => exact And.intro (hr a h.1) (hr b h.2)
  | or a b => exact And.intro (hr a h.1) (hr b h.2)
  | ite c a b => exact And.intro (hr c h.1) (And.intro (hr a h.2.1) (hr b h.2.2))

/-- Appending a well-scoped gate batch preserves `wfNodes` and gives `GateVarsIn` for each appended gate. -/
theorem wfNodes_gateVarsIn_append_list {nodes gs : List Gate} {P : Nat -> Prop}
    (hwf : wfNodes nodes)
    (hgs : forall j : Nat, (hj : j < gs.length) -> gs[j].okAt nodes P (nodes.length + j)) :
    wfNodes (nodes ++ gs) /\
      forall j : Nat, j < gs.length -> GateVarsIn (nodes ++ gs) P (nodes.length + j) := by
  have hwf' : wfNodes (nodes ++ gs) := by
    intro idx hlt g hget
    rw [List.length_append] at hlt
    by_cases h0 : idx < nodes.length
    . rw [List.getElem?_append_left h0] at hget; exact hwf idx h0 g hget
    . have hsub : idx - nodes.length < gs.length := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hsub] at hget
      injection hget with hg; subst hg
      have heq : nodes.length + (idx - nodes.length) = idx := by omega
      simpa [heq] using Gate.okAt_refsBelow (Nat.le_add_right _ _) (hgs (idx - nodes.length) hsub)
  refine And.intro hwf' ?_
  intro j hj
  refine nat_strong_ind
    (P := fun k => k < gs.length -> GateVarsIn (nodes ++ gs) P (nodes.length + k))
    (fun k ih hk => ?_) j hj
  have hget : (nodes ++ gs)[nodes.length + k]? = some gs[k] := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hk
  have hr : forall r, RefOk nodes P (nodes.length + k) r ->
      r < nodes.length + k /\ GateVarsIn (nodes ++ gs) P r := by
    intro r hx
    cases hx with
    | inl h1 => exact And.intro (Nat.lt_of_lt_of_le h1.1 (Nat.le_add_right _ _)) h1.2.append
    | inr h2 =>
      refine And.intro h2.2 ?_
      have hsub : r - nodes.length < k := by omega
      have hrec := ih (r - nodes.length) hsub (Nat.lt_trans hsub hk)
      have heq : nodes.length + (r - nodes.length) = r := by omega
      rwa [heq] at hrec
  have hok := hgs k hk
  cases hg : gs[k] with
  | const _ => rw [hg] at hget; exact (gateVarsIn_const_iff hget).mpr trivial
  | var v => rw [hg] at hget hok; exact (gateVarsIn_var_iff hget).mpr hok
  | neg a =>
    rw [hg] at hget hok; have ha := hr a hok
    exact (gateVarsIn_neg_iff hget).mpr (And.intro ha.1 ha.2)
  | and a b =>
    rw [hg] at hget hok; have ha := hr a hok.1; have hb := hr b hok.2
    exact (gateVarsIn_and_iff hget).mpr (And.intro ha.1 (And.intro ha.2 (And.intro hb.1 hb.2)))
  | or a b =>
    rw [hg] at hget hok; have ha := hr a hok.1; have hb := hr b hok.2
    exact (gateVarsIn_or_iff hget).mpr (And.intro ha.1 (And.intro ha.2 (And.intro hb.1 hb.2)))
  | ite c a b =>
    rw [hg] at hget hok; have hc := hr c hok.1; have ha := hr a hok.2.1; have hb := hr b hok.2.2
    exact (gateVarsIn_ite_iff hget).mpr
      (And.intro hc.1 (And.intro hc.2 (And.intro ha.1 (And.intro ha.2 (And.intro hb.1 hb.2)))))

/-- Gate index `0` has trivial variable scope whenever `nodes` starts with `[.const true, .const false]`. -/
theorem gateVarsIn_const_true_zero {nodes ext : List Gate} {P : Nat -> Prop}
    (heq : nodes = [.const true, .const false] ++ ext) : GateVarsIn nodes P 0 := by
  subst heq; exact (gateVarsIn_const_iff (by rfl)).mpr trivial

/-- Relating `getLastD 0` and `getD (length - 1) 0` on non-empty index lists. -/
theorem getLastD_eq_getD (xs : List Nat) (hne : 0 < xs.length) :
    xs.getLastD 0 = xs.getD (xs.length - 1) 0 := by
  cases xs with
  | nil => simp at hne
  | cons a as => simp [List.getLastD, List.getD, List.getLast_eq_getElem]

/-- Prefix-extension invariance along `List.foldl` when every step only appends gates to `state.1`. -/
theorem foldl_nodes_append {A B : Type}
    (f : Prod (List Gate) B -> A -> Prod (List Gate) B)
    (hf : forall s a, Exists fun ext : List Gate => (f s a).1 = s.1 ++ ext) :
    forall (xs : List A) (s : Prod (List Gate) B),
      Exists fun ext : List Gate => (xs.foldl f s).1 = s.1 ++ ext := by
  intro xs
  induction xs with
  | nil => intro s; exact Exists.intro [] (by simp)
  | cons x xs ih =>
    intro s; dsimp only [List.foldl]
    match hf s x with
    | Exists.intro e1 he1 =>
      match ih (f s x) with
      | Exists.intro e2 he2 => exact Exists.intro (e1 ++ e2) (by rw [he2, he1, List.append_assoc])

/-- A single `coordLineStep` only appends gates to the shared circuit DAG node list. -/
theorem coordLineStep_nodes_ext (Phi : QBF) (i : Nat) (hRow : List Nat)
    (acc : Prod (List Gate) (Prod (List Nat) (List Nat))) (line : ExpResLine) :
    Exists fun ext : List Gate => (coordLineStep Phi i hRow acc line).1 = acc.1 ++ ext := by
  cases line with
  | ax _ mu _ => dsimp only [coordLineStep]; cases !(mu.getD i false) <;> exact Exists.intro _ rfl
  | res piv _ _ _ =>
    dsimp only [coordLineStep]
    split
    . exact Exists.intro _ rfl
    . cases !(piv.ann.getD i false) <;> exact Exists.intro _ rfl

private theorem coordLevelOutputs_nodes_ext (Phi : QBF) (pi : ExpResProof) (i : Nat) (st : CoordState) :
    Exists fun ext : List Gate => (coordLevelOutputs Phi pi i st).1 = st.nodes ++ ext := by
  dsimp only [coordLevelOutputs]
  exact foldl_nodes_append (B := Prod (List Nat) (List Nat))
    (fun acc p => coordLineStep Phi i p.2 acc p.1)
    (fun acc p => coordLineStep_nodes_ext Phi i p.2 acc p.1) (pi.zip st.hTable) (st.nodes, [], [])

/-- A full `coordLevelStep` only appends gates to the coordinate state node list. -/
theorem coordLevelStep_nodes_ext (Phi : QBF) (pi : ExpResProof) (st : CoordState) (i : Nat) :
    Exists fun ext : List Gate => (coordLevelStep Phi pi st i).nodes = st.nodes ++ ext := by
  dsimp only [coordLevelStep]
  match coordLevelOutputs_nodes_ext Phi pi i st with
  | Exists.intro e1 he1 =>
    match foldl_nodes_append (B := List (List Nat))
        (coordHStep i ((coordLevelOutputs Phi pi i st).2.1.getLastD 0)
          (coordLevelOutputs Phi pi i st).1.length)
        (fun _ _ => Exists.intro _ rfl) (pi.zip st.hTable)
        ((coordLevelOutputs Phi pi i st).1 ++
          [.neg ((coordLevelOutputs Phi pi i st).2.1.getLastD 0)], []) with
    | Exists.intro e2 he2 =>
      exact Exists.intro
        (e1 ++ [.neg ((coordLevelOutputs Phi pi i st).2.1.getLastD 0)] ++ e2)
        (by rw [he2, he1]; simp [List.append_assoc])

/-- Prefix-agreement test comparing annotation bits against shared-DAG strategy outputs below level `t`. -/
def annMatchPrefix (ann : List Bool) (nodes : List Gate) (outs : List Nat)
    (tau : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | t + 1 => annMatchPrefix ann nodes outs tau t &&
      (ann.getD t false == evalNode nodes tau (outs.getD t 0))

/-- Equivalence between `annMatchPrefix = true` and pointwise agreement on all levels `< t`. -/
theorem annMatchPrefix_eq_true_iff (ann : List Bool) (nodes : List Gate) (outs : List Nat)
    (tau : Nat -> Bool) (t : Nat) :
    annMatchPrefix ann nodes outs tau t = true <->
      forall s : Nat, s < t -> ann.getD s false = evalNode nodes tau (outs.getD s 0) := by
  induction t with
  | zero =>
    constructor <;> intro _
    . intro _ hs; cases hs
    . rfl
  | succ t ih =>
    dsimp only [annMatchPrefix]
    rw [Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    . intro h s hs; have h1 := h.1; have h2 := h.2
      by_cases hst : s < t
      . exact h1 s hst
      . have heq : s = t := by omega
        subst heq; exact h2
    . intro h
      exact And.intro (fun s hs => h s (Nat.lt_succ_of_lt hs)) (h t (Nat.lt_succ_self t))

/-- Congruence of `annMatchPrefix` under node/output lists with equal gate evaluations below level `t`. -/
theorem annMatchPrefix_congr (ann : List Bool) {n1 n2 : List Gate} {o1 o2 : List Nat}
    (tau : Nat -> Bool) (t : Nat)
    (h : forall s : Nat, s < t -> evalNode n1 tau (o1.getD s 0) = evalNode n2 tau (o2.getD s 0)) :
    annMatchPrefix ann n1 o1 tau t = annMatchPrefix ann n2 o2 tau t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [annMatchPrefix]
    rw [ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

/-- Level-`k` coordinate invariant tracking well-formedness, list lengths, scopes, and H-table semantics. -/
def CoordInv (Phi : QBF) (pi : ExpResProof) (k : Nat) (st : CoordState) : Prop :=
  (Exists fun ext : List Gate => st.nodes = [.const true, .const false] ++ ext) /\
    wfNodes st.nodes /\
    st.hTable.length = pi.length /\
    st.prevOuts.length = k /\
    (forall j : Nat, j < k ->
      GateVarsIn st.nodes (existBefore Phi (j + 1)) (st.prevOuts.getD j 0)) /\
    (forall r : Nat, r < pi.length ->
      Exists fun row : List Nat => st.hTable[r]? = some row /\
        row.length = k + 1 /\
        forall t : Nat, t <= k ->
          GateVarsIn st.nodes (existBefore Phi t) (row.getD t 0) /\
          forall (tau : Nat -> Bool) (line : ExpResLine), pi[r]? = some line ->
            evalNode st.nodes tau (row.getD t 0) =
              annMatchPrefix (lineAnn line) st.nodes st.prevOuts tau t)

/-- Single-line step preservation of well-formedness and `existBefore (i + 1)` variable scoping. -/
theorem coordLineStep_wf_step {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i m : Nat} {acc : Prod (List Gate) (Prod (List Nat) (List Nat))} {line : ExpResLine}
    {row : List Nat}
    (hm : m < pi.length) (hpi : pi[m]? = some line)
    (hext0 : Exists fun ext : List Gate => acc.1 = [.const true, .const false] ++ ext)
    (hwf : wfNodes acc.1) (hl1 : acc.2.1.length = m) (hl2 : acc.2.2.length = m)
    (hhi : GateVarsIn acc.1 (existBefore Phi (i + 1)) (row.getD i 0))
    (hhk_fn : forall piv c li ri, line = .res piv c li ri -> Phi.univBeforeCount piv.var <= i ->
      GateVarsIn acc.1 (existBefore Phi (i + 1)) (row.getD (Phi.univBeforeCount piv.var) 0))
    (hprev : forall r : Nat, r < m ->
      GateVarsIn acc.1 (existBefore Phi (i + 1)) (acc.2.1.getD r 0) /\
      GateVarsIn acc.1 (existBefore Phi (i + 1)) (acc.2.2.getD r 0)) :
    let res := coordLineStep Phi i row acc line
    (Exists fun ext : List Gate => res.1 = [.const true, .const false] ++ ext) /\
      wfNodes res.1 /\ res.2.1.length = m + 1 /\ res.2.2.length = m + 1 /\
      (Exists fun ext : List Gate => res.1 = acc.1 ++ ext) /\
      forall r : Nat, r < m + 1 ->
        GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.1.getD r 0) /\
        GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.2.getD r 0) := by
  let P := existBefore Phi (i + 1)
  let mkO : forall {b g : Nat}, GateVarsIn acc.1 P g -> RefOk acc.1 P b g :=
    fun hg => Or.inl (And.intro hg.lt hg)
  have hwrap : forall (gs : List Gate) (gi gj : Nat), wfNodes (acc.1 ++ gs) ->
      GateVarsIn (acc.1 ++ gs) P gi -> GateVarsIn (acc.1 ++ gs) P gj ->
      (Exists fun ext : List Gate => acc.1 ++ gs = [.const true, .const false] ++ ext) /\
        wfNodes (acc.1 ++ gs) /\ (acc.2.1 ++ [gi]).length = m + 1 /\
        (acc.2.2 ++ [gj]).length = m + 1 /\ (Exists fun ext : List Gate => acc.1 ++ gs = acc.1 ++ ext) /\
        forall r : Nat, r < m + 1 ->
          GateVarsIn (acc.1 ++ gs) P ((acc.2.1 ++ [gi]).getD r 0) /\
          GateVarsIn (acc.1 ++ gs) P ((acc.2.2 ++ [gj]).getD r 0) := by
    intro gs gi gj hwf' hgi hgj
    match hext0 with
    | Exists.intro e0 he0 =>
      refine And.intro (Exists.intro (e0 ++ gs) (by rw [he0, List.append_assoc]))
        (And.intro hwf' (And.intro (by rw [List.length_append, hl1]; rfl)
          (And.intro (by rw [List.length_append, hl2]; rfl) (And.intro (Exists.intro gs rfl) ?_))))
      intro r hr
      by_cases hrm : r < m
      . have h1 : (acc.2.1 ++ [gi]).getD r 0 = acc.2.1.getD r 0 := by
          dsimp only [List.getD]; rw [List.getElem?_append_left (by omega)]
        have h2 : (acc.2.2 ++ [gj]).getD r 0 = acc.2.2.getD r 0 := by
          dsimp only [List.getD]; rw [List.getElem?_append_left (by omega)]
        rw [h1, h2]; exact And.intro (hprev r hrm).1.append (hprev r hrm).2.append
      . have hreq : r = m := by omega
        subst hreq
        have h1 : (acc.2.1 ++ [gi]).getD r 0 = gi := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
        have h2 : (acc.2.2 ++ [gj]).getD r 0 = gj := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
        rw [h1, h2]; exact And.intro hgi hgj
  have hvm := hv.2 m hm line hpi
  cases line with
  | ax _ mu _ =>
    dsimp only [coordLineStep]
    let gs : List Gate := [.neg (row.getD i 0)]
    have hg := wfNodes_gateVarsIn_append_list (gs := gs) (P := P) hwf (fun j hj => by
      have hj0 : j = 0 := by simp [gs] at hj; exact hj
      subst hj0
      exact mkO hhi)
    have h0 : GateVarsIn (acc.1 ++ gs) P 0 := by
      match hext0 with | Exists.intro e0 he0 => exact gateVarsIn_const_true_zero (by rw [he0, List.append_assoc])
    split
    . exact hwrap gs acc.1.length 0 hg.1 (by simpa using hg.2 0 (by simp [gs])) h0
    . exact hwrap gs 0 acc.1.length hg.1 h0 (by simpa using hg.2 0 (by simp [gs]))
  | res piv c li ri =>
    match hvm with
    | And.intro hli (And.intro hri (And.intro hex _)) =>
      have hi1 := (hprev li hli).1; have hi2 := (hprev ri hri).1
      have hj1 := (hprev li hli).2; have hj2 := (hprev ri hri).2
      dsimp only [coordLineStep]
      split
      . rename_i hk_le
        have hhk := hhk_fn piv c li ri rfl hk_le
        let b := acc.1.length; let hk := row.getD (Phi.univBeforeCount piv.var) 0
        let i1 := acc.2.1.getD li 0; let i2 := acc.2.1.getD ri 0
        let j1 := acc.2.2.getD li 0; let j2 := acc.2.2.getD ri 0
        let gs : List Gate :=
          [ .var piv.var, .neg b, .ite (b + 1) i1 i2, .and i1 i2, .ite hk (b + 2) (b + 3)
          , .ite (b + 1) j1 j2, .and j1 j2, .ite hk (b + 5) (b + 6) ]
        have hg := wfNodes_gateVarsIn_append_list (gs := gs) (P := P) hwf (fun j hj => by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
          . exact And.intro hex (Nat.lt_succ_of_le hk_le)
          . exact Or.inr (And.intro (by omega) (by omega))
          . exact And.intro (Or.inr (And.intro (by omega) (by omega))) (And.intro (mkO hi1) (mkO hi2))
          . exact And.intro (mkO hi1) (mkO hi2)
          . exact And.intro (mkO hhk) (And.intro (Or.inr (And.intro (by omega) (by omega)))
              (Or.inr (And.intro (by omega) (by omega))))
          . exact And.intro (Or.inr (And.intro (by omega) (by omega))) (And.intro (mkO hj1) (mkO hj2))
          . exact And.intro (mkO hj1) (mkO hj2)
          . exact And.intro (mkO hhk) (And.intro (Or.inr (And.intro (by omega) (by omega)))
              (Or.inr (And.intro (by omega) (by omega))))
          . simp [gs] at hj; omega)
        exact hwrap gs (b + 4) (b + 7) hg.1 (hg.2 4 (by simp [gs])) (hg.2 7 (by simp [gs]))
      . let b := acc.1.length; let hi := row.getD i 0
        let i1 := acc.2.1.getD li 0; let i2 := acc.2.1.getD ri 0
        let j1 := acc.2.2.getD li 0; let j2 := acc.2.2.getD ri 0
        split
        . let gs : List Gate := [.or i1 i2, .and i1 i2, .ite hi b (b + 1), .and j1 j2]
          have hg := wfNodes_gateVarsIn_append_list (gs := gs) (P := P) hwf (fun j hj => by
            rcases j with _ | _ | _ | _ | j
            . exact And.intro (mkO hi1) (mkO hi2)
            . exact And.intro (mkO hi1) (mkO hi2)
            . exact And.intro (mkO hhi) (And.intro (Or.inr (And.intro (by omega) (by omega)))
                (Or.inr (And.intro (by omega) (by omega))))
            . exact And.intro (mkO hj1) (mkO hj2)
            . simp [gs] at hj; omega)
          exact hwrap gs (b + 2) (b + 3) hg.1 (hg.2 2 (by simp [gs])) (hg.2 3 (by simp [gs]))
        . let gs : List Gate := [.and i1 i2, .or j1 j2, .and j1 j2, .ite hi (b + 1) (b + 2)]
          have hg := wfNodes_gateVarsIn_append_list (gs := gs) (P := P) hwf (fun j hj => by
            rcases j with _ | _ | _ | _ | j
            . exact And.intro (mkO hi1) (mkO hi2)
            . exact And.intro (mkO hj1) (mkO hj2)
            . exact And.intro (mkO hj1) (mkO hj2)
            . exact And.intro (mkO hhi) (And.intro (Or.inr (And.intro (by omega) (by omega)))
                (Or.inr (And.intro (by omega) (by omega))))
            . simp [gs] at hj; omega)
          exact hwrap gs b (b + 3) hg.1 (by simpa using hg.2 0 (by simp [gs])) (hg.2 3 (by simp [gs]))

/-- Well-formedness and `existBefore (i + 1)` output scoping across all proof lines at level `i`. -/
theorem coordLevelOutputs_wf_scope {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} {st : CoordState} (hinv : CoordInv Phi pi i st) :
    let res := coordLevelOutputs Phi pi i st
    (Exists fun ext : List Gate => res.1 = [.const true, .const false] ++ ext) /\
      wfNodes res.1 /\ res.2.1.length = pi.length /\ res.2.2.length = pi.length /\
      (Exists fun ext : List Gate => res.1 = st.nodes ++ ext) /\
      forall r : Nat, r < pi.length ->
        GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.1.getD r 0) /\
        GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.2.getD r 0) := by
  have hfold : forall m : Nat, m <= pi.length ->
      let res := ((pi.zip st.hTable).take m).foldl
        (fun acc p => coordLineStep Phi i p.2 acc p.1) (st.nodes, [], [])
      (Exists fun ext : List Gate => res.1 = [.const true, .const false] ++ ext) /\
        wfNodes res.1 /\ res.2.1.length = m /\ res.2.2.length = m /\
        (Exists fun ext : List Gate => res.1 = st.nodes ++ ext) /\
        forall r : Nat, r < m ->
          GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.1.getD r 0) /\
          GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.2.getD r 0) := by
    intro m
    induction m with
    | zero =>
      intro _; exact And.intro hinv.1 (And.intro hinv.2.1 (And.intro rfl (And.intro rfl
        (And.intro (Exists.intro [] (by simp)) (fun _ hr => by cases hr)))))
    | succ m ih =>
      intro hm
      have hm' : m < pi.length := by omega
      match ih (Nat.le_of_lt hm') with
      | And.intro hext0 (And.intro hwf (And.intro hl1 (And.intro hl2 (And.intro hext_st hprev)))) =>
        cases hpi : pi[m]? with
        | none =>
          have hs : (pi[m]?).isSome := by simp [hm']
          rw [hpi] at hs; cases hs
        | some line =>
          match hinv.2.2.2.2.2 m hm' with
          | Exists.intro row (And.intro hrow (And.intro _ hrow_spec)) =>
            have hzip_len : (pi.zip st.hTable).length = pi.length := by
              rw [List.length_zip, hinv.2.2.1, Nat.min_self]
            have htake : (pi.zip st.hTable).take (m + 1) =
                (pi.zip st.hTable).take m ++ [(line, row)] := by
              have h1 := List.take_succ_eq_append_getElem (by rw [hzip_len]; exact hm')
              rw [List.getElem?_eq_some_iff] at hpi hrow
              cases hpi with | intro _ h1p =>
              cases hrow with | intro _ h2r =>
              rw [List.getElem_zip, h1p, h2r] at h1; exact h1
            have hlift_row : forall t, t <= i -> GateVarsIn
                (((pi.zip st.hTable).take m).foldl (fun a p => coordLineStep Phi i p.2 a p.1)
                  (st.nodes, [], [])).1 (existBefore Phi (i + 1)) (row.getD t 0) := by
              intro t htle
              match hext_st with
              | Exists.intro ext hext =>
                rw [hext]; exact GateVarsIn.mono (fun _ => existBefore_mono (by omega))
                  (hrow_spec t htle).1.append
            have hstep := coordLineStep_wf_step hv hm' hpi hext0 hwf hl1 hl2
              (hlift_row i (Nat.le_refl i)) (fun piv _ _ _ _ hk => hlift_row _ hk) hprev
            rw [htake, List.foldl_append]; dsimp only [List.foldl]
            match hext_st, hstep.2.2.2.2.1 with
            | Exists.intro e1 he1, Exists.intro e2 he2 =>
              exact And.intro hstep.1 (And.intro hstep.2.1 (And.intro hstep.2.2.1 (And.intro hstep.2.2.2.1
                (And.intro (Exists.intro (e1 ++ e2) (by rw [he2, he1, List.append_assoc])) hstep.2.2.2.2.2))))
  have hpi := hfold pi.length (Nat.le_refl _)
  have hzip_len : (pi.zip st.hTable).length = pi.length := by
    rw [List.length_zip, hinv.2.2.1, Nat.min_self]
  have htk : (pi.zip st.hTable).take pi.length = pi.zip st.hTable :=
    List.take_of_length_le (by rw [hzip_len]; exact Nat.le_refl _)
  dsimp only [coordLevelOutputs]; rw [htk] at hpi; exact hpi

end PNP.Slivovsky24
