/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize

/-!
# Beame–Pitassi (`FOCS 1996`) Constructive Quasi-Polynomial `TreeRes` Automator

This module formalizes the Beame–Pitassi (*FOCS 1996*, pp. 274–282) quasi-polynomial
`n ^ {O(log S)}` Tree-Resolution automatability algorithm cleanly within `[propext, Quot.sound]`
(`100%` `Classical.choice`-free):

1. **Section 1 (Tree Restriction, Lifting, Variable Normalization, & Root Combination):**
   - Proves constructive validity, root-clause, and leaf/size invariants for `restrictTree`,
     `liftTree`, variable elimination (`restrictedCNF_eq_self_of_not_mem`), and root resolution
     `combineLiftedTrees` on `TreeResTree n`.
2. **Section 2 (`beamePitassiSearch` — Choice-Free Soundness & Completeness):**
   - Implements `beamePitassiSearch (F : CNF n) (b : Nat) : Option (TreeResProof F)` using
     bounded-log-size heavy-subtree branching: if `[] ∈ F`, return a single leaf; otherwise try
     each unassigned variable `w` and polarity `val`, searching `F|_{w=val}` with budget `b - 1`
     (the small subtree with `≤ 2^(b-1)` leaves) and, upon success, searching `F|_{w=!val}`
     with budget `b` across strictly fewer remaining variables.
   - Also provides `unitContraSearch (F : CNF n)` for 1-step unit contradictions (`x` and `¬x`).
   - Proves `beamePitassiSearch_sound` (any returned tree certifies `F.Unsatisfiable` and
     `unSatWord`) and `beamePitassiSearch_complete_of_treeRes`: if `F` admits any `TreeResProof`
     with `t.tree.leaves ≤ 2 ^ b` (in particular whenever `t.tree.size ≤ 2 ^ b`), then
     `beamePitassiSearch F b = some π` with `π.tree.size ≤ (2 * n + 2) ^ b`.
3. **Section 3 (Explicit Step Bound & Quasi-Polynomial `TreeRes` Automation):**
   - Formalizes exact computable search work `beamePitassiSteps F b`, proves the unconditional
     bound `beamePitassiSearch_steps_quasipoly` (`≤ (2 * n + 2) ^ (2 * b + 1) * (F.length + 1)`),
     and packages iterative-budget `beamePitassiAutomate` in `beamePitassi_quasipoly_automates_treeRes`,
     establishing quasi-polynomial `(n · |F|) ^ {O(log S)}` automatability of `TreeRes`.

## Prior Art & Attribution

- Paul Beame and Toniann Pitassi (1996), *Simplified and improved resolution lower bounds*,
  *FOCS 1996*, pp. 274–282.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  *J. ACM* 48(2):149–169.
- Constructively extends `PNP.DAGResolutionWidthSize` (`restrictTree`, `liftTree`) and complements
  `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SizeWidth.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeResBeamePitassiAutomator

open PNP.FiniteSearch (Assignment)
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Tree Restriction, Lifting, Variable Normalization, & Root Combination -/

/-- `liftTree cnf l t` preserves exact `TreeResTree.size`. -/
@[simp] theorem liftTree_size {n : Nat} (cnf : CNF n) (l : Lit n) (t : TreeResTree n) :
    (liftTree cnf l t).size = t.size := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l' r' ihL ihR =>
      simp only [liftTree, TreeResTree.size, ihL, ihR]

/-- `liftTree cnf l t` preserves exact `TreeResTree.leaves`. -/
@[simp] theorem liftTree_leaves {n : Nat} (cnf : CNF n) (l : Lit n) (t : TreeResTree n) :
    (liftTree cnf l t).leaves = t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l' r' ihL ihR =>
      simp only [liftTree, TreeResTree.leaves, ihL, ihR]

/-- Restricting a `CNF n` under literal `l` never increases clause-list length. -/
theorem restrictedCNF_length_le {n : Nat} (cnf : CNF n) (l : Lit n) :
    (restrictedCNF cnf l).length ≤ cnf.length := by
  dsimp only [restrictedCNF]
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- Restricting a `CNF n` along a variable `l.var` outside `S` when `CNFVarsIn S cnf` holds
leaves `cnf` completely unchanged. -/
theorem restrictedCNF_eq_self_of_not_mem {n : Nat} {S : List (Fin n)} {cnf : CNF n} (l : Lit n)
    (hS : CNFVarsIn S cnf) (hnin : l.var ∉ S) :
    restrictedCNF cnf l = cnf := by
  dsimp only [restrictedCNF]
  have hfilt1 : cnf.filter (fun c => decide (l ∉ c)) = cnf := by
    refine List.filter_eq_self.mpr fun c hc => decide_eq_true fun hl => ?_
    exact hnin (hS c hc l hl)
  have hmap : ∀ ds : CNF n, CNFVarsIn S ds →
      ds.map (fun c => c.filter (fun x => decide (x ≠ negLit l))) = ds := by
    intro ds hds
    induction ds with
    | nil => rfl
    | cons d ds ihd =>
        have hd : VarsIn S d := hds d List.mem_cons_self
        have hds' : CNFVarsIn S ds := fun c' hc' => hds c' (List.mem_cons_of_mem d hc')
        have hd_filt : d.filter (fun x => decide (x ≠ negLit l)) = d := by
          refine List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => ?_
          have hxS : x.var ∈ S := hd x hx
          rw [heq, negLit_var] at hxS
          exact hnin hxS
        rw [List.map_cons, hd_filt, ihd hds']
  rw [hfilt1, hmap cnf hS]

/-- Restricting a valid `TreeResTree n` under `l` (when `l ∉ t.rootClause`) preserves validity
over `restrictedCNF cnf l`, filters `negLit l` out of `rootClause`, and does not increase
`.leaves` or `.size`. -/
theorem restrictTree_props {n : Nat} {cnf : CNF n} (l : Lit n) (t : TreeResTree n)
    (ht : t.isValid cnf = true) (hnl : l ∉ t.rootClause) :
    (restrictTree l t).isValid (restrictedCNF cnf l) = true ∧
    (∀ x ∈ (restrictTree l t).rootClause, x ∈ t.rootClause.filter (fun y => decide (y ≠ negLit l))) ∧
    (restrictTree l t).leaves ≤ t.leaves ∧
    (restrictTree l t).size ≤ t.size := by
  induction t with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true ht
      refine ⟨decide_eq_true (mem_restrictedCNF_iff.mpr ⟨c, hc, hnl, rfl⟩),
        fun _ hx => hx, Nat.le_refl 1, Nat.le_refl 1⟩
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := ht
      dsimp only [TreeResTree.rootClause] at hnl
      dsimp only [restrictTree, TreeResTree.leaves, TreeResTree.size]
      by_cases hL : l ∈ tL.rootClause
      · simp only [hL, ↓reduceIte]
        have hlT : l = ⟨v, true⟩ := (hsubL l hL).elim id (fun hc => False.elim (hnl hc))
        have hnR : l ∉ tR.rootClause := fun hR => by
          rcases hsubR l hR with heq | hc
          · rw [hlT] at heq; cases heq
          · exact hnl hc
        obtain ⟨hvr, hsubr, hle, hsz⟩ := ihR hvR hnR
        refine ⟨hvr, fun x hx => ?_, Nat.le_trans hle (Nat.le_add_left _ _),
          Nat.le_trans hsz (by omega)⟩
        obtain ⟨hxR, hne⟩ := List.mem_filter.mp (hsubr x hx)
        rcases hsubR x hxR with rfl | hc
        · exact False.elim ((of_decide_eq_true hne) (by rw [hlT]; rfl))
        · exact List.mem_filter.mpr ⟨hc, hne⟩
      · simp only [hL, ↓reduceIte]
        by_cases hR : l ∈ tR.rootClause
        · simp only [hR, ↓reduceIte]
          have hlF : l = ⟨v, false⟩ := (hsubR l hR).elim id (fun hc => False.elim (hnl hc))
          obtain ⟨hvl, hsubl, hle, hsz⟩ := ihL hvL hL
          refine ⟨hvl, fun x hx => ?_, Nat.le_trans hle (Nat.le_add_right _ _),
            Nat.le_trans hsz (by omega)⟩
          obtain ⟨hxL, hne⟩ := List.mem_filter.mp (hsubl x hx)
          rcases hsubL x hxL with rfl | hc
          · exact False.elim ((of_decide_eq_true hne) (by rw [hlF]; rfl))
          · exact List.mem_filter.mpr ⟨hc, hne⟩
        · simp only [hR, ↓reduceIte]
          obtain ⟨hvl, hsubl, hleL, hszL⟩ := ihL hvL hL
          obtain ⟨hvr, hsubr, hleR, hszR⟩ := ihR hvR hR
          have htoC : ∀ {b : Bool} {s : TreeResTree n} {tOrig : TreeResTree n},
              (∀ x ∈ tOrig.rootClause, x = ⟨v, b⟩ ∨ x ∈ c) →
              (∀ x ∈ s.rootClause, x ∈ tOrig.rootClause.filter (fun y => decide (y ≠ negLit l))) →
              ∀ x ∈ s.rootClause, x = ⟨v, b⟩ ∨ x ∈ c.filter (fun y => decide (y ≠ negLit l)) := by
            intro b s tOrig hsub hsr x hx
            obtain ⟨hxO, hne⟩ := List.mem_filter.mp (hsr x hx)
            rcases hsub x hxO with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr (List.mem_filter.mpr ⟨hc, hne⟩)
          by_cases hT : ⟨v, true⟩ ∈ (restrictTree l tL).rootClause
          · simp only [decide_eq_true hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hF : ⟨v, false⟩ ∈ (restrictTree l tR).rootClause
            · simp only [decide_eq_true hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvl, hvr⟩, hT⟩, trivial⟩, htoC hsubL hsubl⟩, htoC hsubR hsubr⟩,
                fun _ hx => hx, Nat.add_le_add hleL hleR, by dsimp [TreeResTree.size]; omega⟩
            · simp only [decide_eq_false hF, Bool.not_false, ↓reduceIte]
              refine ⟨hvr, fun x hx => ?_, Nat.le_trans hleR (Nat.le_add_left _ _),
                Nat.le_trans hszR (by omega)⟩
              rcases htoC hsubR hsubr x hx with rfl | hc
              · exact False.elim (hF hx)
              · exact hc
          · simp only [decide_eq_false hT, Bool.not_false, ↓reduceIte]
            refine ⟨hvl, fun x hx => ?_, Nat.le_trans hleL (Nat.le_add_right _ _),
              Nat.le_trans hszL (by omega)⟩
            rcases htoC hsubL hsubl x hx with rfl | hc
            · exact False.elim (hT hx)
            · exact hc

/-- Restricting a `TreeResProof cnf` along literal `l` yields a valid `TreeResProof` of
`restrictedCNF cnf l` with no more leaves and no larger size. -/
def restrictTreeProof {n : Nat} {cnf : CNF n} (l : Lit n) (t : TreeResProof cnf) :
    { t' : TreeResProof (restrictedCNF cnf l) //
      t'.tree.leaves ≤ t.tree.leaves ∧ t'.tree.size ≤ t.tree.size } :=
  let hnl : l ∉ t.tree.rootClause := by rw [t.root_nil]; exact fun h => by cases h
  let hsp := restrictTree_props l t.tree t.valid hnl
  let hroot : (restrictTree l t.tree).rootClause = [] := by
    cases hrc : (restrictTree l t.tree).rootClause with
    | nil => rfl
    | cons x _ =>
        exfalso
        have hmem := hsp.2.1 x (hrc ▸ List.mem_cons_self)
        rw [t.root_nil] at hmem
        cases hmem
  ⟨⟨restrictTree l t.tree, hsp.1, hroot⟩, hsp.2.2⟩

/-- Lifting a valid `TreeResTree` of `restrictedCNF cnf l` back over `cnf` produces a valid
`TreeResTree` over `cnf` whose root clause is contained in `t.rootClause ++ [negLit l]`. -/
theorem liftTree_props {n : Nat} (cnf : CNF n) (l : Lit n) (t : TreeResTree n)
    (ht : t.isValid (restrictedCNF cnf l) = true) :
    (liftTree cnf l t).isValid cnf = true ∧
    ∀ x ∈ (liftTree cnf l t).rootClause, x ∈ t.rootClause ++ [negLit l] := by
  induction t with
  | leaf c' =>
      have hc' : c' ∈ restrictedCNF cnf l := of_decide_eq_true ht
      obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hc'
      refine ⟨decide_eq_true hc_mem, fun x hx => ?_⟩
      by_cases heq : x = negLit l
      · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
      · exact List.mem_append_left _ (hc_filt ▸ List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩)
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩ := ht
      obtain ⟨hvl, hrl⟩ := ihL hvL
      obtain ⟨hvr, hrr⟩ := ihR hvR
      have hsub_lift : ∀ {b : Bool} {tl : TreeResTree n} {tOrig : TreeResTree n},
          (∀ x ∈ tl.rootClause, x ∈ tOrig.rootClause ++ [negLit l]) →
          (∀ x ∈ tOrig.rootClause, x = ⟨v, b⟩ ∨ x ∈ c) →
          ∀ x ∈ tl.rootClause, x = ⟨v, b⟩ ∨ x ∈ c ++ [negLit l] := fun h1 h2 x hx => by
        rcases List.mem_append.mp (h1 x hx) with h | h
        · rcases h2 x h with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ hc)
        · exact Or.inr (List.mem_append_right _ h)
      have hT' : ⟨v, true⟩ ∈ (liftTree cnf l tL).rootClause := by
        cases tL with
        | leaf c' =>
            obtain ⟨_, _, hfc⟩ := findOrigin_spec (of_decide_eq_true hvL)
            rw [← hfc] at hT; exact (List.mem_filter.mp hT).1
        | resolve _ _ _ _ => exact List.mem_append_left _ hT
      have hF' : ⟨v, false⟩ ∈ (liftTree cnf l tR).rootClause := by
        cases tR with
        | leaf c' =>
            obtain ⟨_, _, hfc⟩ := findOrigin_spec (of_decide_eq_true hvR)
            rw [← hfc] at hF; exact (List.mem_filter.mp hF).1
        | resolve _ _ _ _ => exact List.mem_append_left _ hF
      refine ⟨?_, fun _ hx => hx⟩
      simp only [liftTree, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨⟨⟨hvl, hvr⟩, hT'⟩, hF'⟩, hsub_lift hrl hsubL⟩, hsub_lift hrr hsubR⟩

/-- Combine a refutation `tSmall` of `restrictedCNF cnf ⟨w, val⟩` and a refutation `tLarge` of
`restrictedCNF cnf ⟨w, !val⟩` into a refutation of `cnf` by lifting both and resolving on `w`
at most once at the root. -/
def combineLiftedTrees {n : Nat} (w : Fin n) (val : Bool) (cnf : CNF n)
    (tSmall tLarge : TreeResTree n) : TreeResTree n :=
  let l : Lit n := ⟨w, val⟩
  let tl := liftTree cnf l tSmall
  let tr := liftTree cnf (negLit l) tLarge
  if tl.rootClause.isEmpty then tl
  else if tr.rootClause.isEmpty then tr
  else
    match val with
    | false => .resolve w [] tl tr
    | true => .resolve w [] tr tl

/-- Correctness and exact size/leaf bounds for `combineLiftedTrees`: when `tSmall` and
`tLarge` validly refute the two opposing restrictions of `cnf` along `w`, `combineLiftedTrees`
is a valid `TreeResTree` refuting `cnf` of size `≤ 1 + tSmall.size + tLarge.size`. -/
theorem combineLiftedTrees_spec {n : Nat} (w : Fin n) (val : Bool) (cnf : CNF n)
    (tSmall tLarge : TreeResTree n)
    (hSv : tSmall.isValid (restrictedCNF cnf ⟨w, val⟩) = true) (hSr : tSmall.rootClause = [])
    (hLv : tLarge.isValid (restrictedCNF cnf (negLit ⟨w, val⟩)) = true) (hLr : tLarge.rootClause = []) :
    let res := combineLiftedTrees w val cnf tSmall tLarge
    res.isValid cnf = true ∧
    res.rootClause = [] ∧
    res.size ≤ 1 + tSmall.size + tLarge.size ∧
    res.leaves ≤ tSmall.leaves + tLarge.leaves := by
  dsimp only [combineLiftedTrees]
  set l : Lit n := ⟨w, val⟩
  set tl := liftTree cnf l tSmall
  set tr := liftTree cnf (negLit l) tLarge
  obtain ⟨hvl, hsubl⟩ := liftTree_props cnf l tSmall hSv
  obtain ⟨hvr, hsubr⟩ := liftTree_props cnf (negLit l) tLarge hLv
  have hsubl' : ∀ x ∈ tl.rootClause, x = negLit l := fun x hx => by
    have h := hsubl x hx
    rw [hSr, List.nil_append, List.mem_singleton] at h
    exact h
  have hsubr' : ∀ x ∈ tr.rootClause, x = l := fun x hx => by
    have h := hsubr x hx
    rw [hLr, List.nil_append, List.mem_singleton, negLit_negLit] at h
    exact h
  by_cases hel : tl.rootClause.isEmpty = true
  · have hnil : tl.rootClause = [] := List.isEmpty_iff.mp hel
    simp only [hel, ↓reduceIte]
    refine ⟨hvl, hnil, ?_, ?_⟩
    · rw [liftTree_size]; omega
    · rw [liftTree_leaves]; omega
  · have hnel : tl.rootClause ≠ [] := fun h => hel (List.isEmpty_iff.mpr h)
    have hl_in : negLit l ∈ tl.rootClause := by
      cases hrc : tl.rootClause with
      | nil => exact absurd hrc hnel
      | cons x _ =>
          have hmem : x ∈ tl.rootClause := hrc ▸ List.mem_cons_self
          rw [hsubl' x hmem] at hmem
          rw [← hrc]
          exact hmem
    simp only [hel, Bool.false_eq_true, ↓reduceIte]
    by_cases her : tr.rootClause.isEmpty = true
    · have hnil : tr.rootClause = [] := List.isEmpty_iff.mp her
      simp only [her, ↓reduceIte]
      refine ⟨hvr, hnil, ?_, ?_⟩
      · rw [liftTree_size]; omega
      · rw [liftTree_leaves]; omega
    · have hner : tr.rootClause ≠ [] := fun h => her (List.isEmpty_iff.mpr h)
      have hr_in : l ∈ tr.rootClause := by
        cases hrc : tr.rootClause with
        | nil => exact absurd hrc hner
        | cons x _ =>
            have hmem : x ∈ tr.rootClause := hrc ▸ List.mem_cons_self
            rw [hsubr' x hmem] at hmem
            rw [← hrc]
            exact hmem
      simp only [her, Bool.false_eq_true, ↓reduceIte]
      cases hval : val
      · have hlF : l = ⟨w, false⟩ := by simp [l, hval]
        have hnlT : negLit l = ⟨w, true⟩ := by rw [hlF]; rfl
        have hv_res : (TreeResTree.resolve w [] tl tr).isValid cnf = true := by
          simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          exact ⟨⟨⟨⟨⟨hvl, hvr⟩, hnlT ▸ hl_in⟩, hlF ▸ hr_in⟩,
              fun x hx => Or.inl (hnlT ▸ hsubl' x hx)⟩,
            fun x hx => Or.inl (hlF ▸ hsubr' x hx)⟩
        refine ⟨hv_res, rfl, ?_, ?_⟩
        · simp only [TreeResTree.size, tl, tr, liftTree_size]; omega
        · simp only [TreeResTree.leaves, tl, tr, liftTree_leaves]; exact Nat.le_refl _
      · have hlT : l = ⟨w, true⟩ := by simp [l, hval]
        have hnlF : negLit l = ⟨w, false⟩ := by rw [hlT]; rfl
        have hv_res : (TreeResTree.resolve w [] tr tl).isValid cnf = true := by
          simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          exact ⟨⟨⟨⟨⟨hvr, hvl⟩, hlT ▸ hr_in⟩, hnlF ▸ hl_in⟩,
              fun x hx => Or.inl (hlT ▸ hsubr' x hx)⟩,
            fun x hx => Or.inl (hnlF ▸ hsubl' x hx)⟩
        refine ⟨hv_res, rfl, ?_, ?_⟩
        · simp only [TreeResTree.size, tl, tr, liftTree_size]; omega
        · simp only [TreeResTree.leaves, tl, tr, liftTree_leaves]; omega

private theorem exists_rootVar_in_avail_aux {n : Nat} {avail : List (Fin n)} {cnf : CNF n}
    (hS : CNFVarsIn avail cnf) :
    ∀ (L : Nat) (t : TreeResProof cnf), t.tree.leaves ≤ L →
      ∃ t' : TreeResProof cnf, t'.tree.leaves ≤ t.tree.leaves ∧
        (([] ∈ cnf ∧ t'.tree = .leaf []) ∨
         ∃ v c l r, v ∈ avail ∧ t'.tree = .resolve v c l r) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro t hL
      cases ht : t.tree with
      | leaf c =>
          have hnil : c = [] := by have hr := t.root_nil; rw [ht] at hr; exact hr
          subst hnil
          have hmem : [] ∈ cnf := of_decide_eq_true (by have hv := t.valid; rw [ht] at hv; exact hv)
          exact ⟨t, by rw [ht], Or.inl ⟨hmem, ht⟩⟩
      | resolve v c tL tR =>
          have hnil : c = [] := by have hr := t.root_nil; rw [ht] at hr; exact hr
          subst hnil
          by_cases hv : v ∈ avail
          · exact ⟨t, by rw [ht], Or.inr ⟨v, [], tL, tR, hv, ht⟩⟩
          · have hval := t.valid
            rw [ht] at hval
            simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.or_eq_true] at hval
            obtain ⟨⟨⟨⟨⟨hvL, _⟩, _⟩, _⟩, hsubL⟩, _⟩ := hval
            have hnl : (⟨v, false⟩ : Lit n) ∉ tL.rootClause := fun hm => by
              rcases hsubL ⟨v, false⟩ hm with heq | hmem
              · cases heq
              · cases hmem
            have hsp := restrictTree_props ⟨v, false⟩ tL hvL hnl
            have hreq : restrictedCNF cnf ⟨v, false⟩ = cnf :=
              restrictedCNF_eq_self_of_not_mem ⟨v, false⟩ hS hv
            have hroot : (restrictTree ⟨v, false⟩ tL).rootClause = [] := by
              cases hrc : (restrictTree ⟨v, false⟩ tL).rootClause with
              | nil => rfl
              | cons x _ =>
                  exfalso
                  have hmem := List.mem_filter.mp (hsp.2.1 x (hrc ▸ List.mem_cons_self))
                  rcases hsubL x hmem.1 with rfl | hc
                  · exact (of_decide_eq_true hmem.2) rfl
                  · cases hc
            let tSub : TreeResProof cnf :=
              ⟨restrictTree ⟨v, false⟩ tL, hreq ▸ hsp.1, hroot⟩
            have hlt : tSub.tree.leaves < t.tree.leaves := by
              have hle : tSub.tree.leaves ≤ tL.leaves := hsp.2.2.1
              have hR1 : 1 ≤ tR.leaves := tR.one_le_leaves
              rw [ht, TreeResTree.leaves]
              omega
            obtain ⟨t', hle', hprop⟩ := ih tSub.tree.leaves (Nat.lt_of_lt_of_le hlt hL)
              tSub (Nat.le_refl _)
            have hlt' : tSub.tree.leaves ≤ (TreeResTree.resolve v [] tL tR).leaves := by
              rw [← ht]; exact Nat.le_of_lt hlt
            exact ⟨t', Nat.le_trans hle' hlt', hprop⟩

/-- Any valid `TreeResProof cnf` with `CNFVarsIn avail cnf` normalizes without increasing `.leaves`
to either `.leaf []` (when `[] ∈ cnf`) or a resolution tree whose root pivot lies in `avail`. -/
theorem exists_rootVar_in_avail_of_treeRes {n : Nat} {avail : List (Fin n)} {cnf : CNF n}
    (hS : CNFVarsIn avail cnf) (t : TreeResProof cnf) :
    ∃ t' : TreeResProof cnf, t'.tree.leaves ≤ t.tree.leaves ∧
      (([] ∈ cnf ∧ t'.tree = .leaf []) ∨
       ∃ v c l r, v ∈ avail ∧ t'.tree = .resolve v c l r) :=
  exists_rootVar_in_avail_aux hS t.tree.leaves t (Nat.le_refl _)

/-! ## Section 2: Beame–Pitassi Recursive Search (`beamePitassiSearch`) -/

/-- Check whether `F : CNF n` contains a complementary unit-clause pair (`[⟨v, true⟩]` and
`[⟨v, false⟩]`) or the empty clause `[]`, returning a 1-step `TreeResTree` refutation of size `≤ 3`. -/
def unitContraSearch {n : Nat} (F : CNF n) : Option (TreeResProof F) :=
  if hnil : ([] : Clause n) ∈ F then
    some ⟨.leaf [], decide_eq_true hnil, rfl⟩
  else
    match (List.finRange n).find?
        (fun v => decide ([⟨v, true⟩] ∈ F) && decide ([⟨v, false⟩] ∈ F)) with
    | some v =>
        if h : ([⟨v, true⟩] ∈ F ∧ [⟨v, false⟩] ∈ F) then
          some ⟨.resolve v [] (.leaf [⟨v, true⟩]) (.leaf [⟨v, false⟩]), by
            simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨⟨⟨h.1, h.2⟩, List.mem_cons_self⟩, List.mem_cons_self⟩, ?_⟩, ?_⟩
            · intro lt hlt; rw [List.mem_singleton.mp hlt]; exact Or.inl rfl
            · intro lt hlt; rw [List.mem_singleton.mp hlt]; exact Or.inl rfl, rfl⟩
        else none
    | none => none

/-- Soundness and size bound (`≤ 3`) of the 1-step unit-contradiction scanner `unitContraSearch`. -/
theorem unitContraSearch_sound {n : Nat} {F : CNF n} {π : TreeResProof F}
    (h : unitContraSearch F = some π) :
    π.tree.size ≤ 3 ∧ F.Unsatisfiable ∧
    OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true := by
  have hunsat : F.Unsatisfiable := treeRes_sound π.valid π.root_nil
  have hsz : π.tree.size ≤ 3 := by
    dsimp only [unitContraSearch] at h
    split_ifs at h with hnil
    · injection h with heq; subst heq; simp [TreeResTree.size]
    · cases hf : (List.finRange n).find?
          (fun v => decide ([⟨v, true⟩] ∈ F) && decide ([⟨v, false⟩] ∈ F)) with
      | none => rw [hf] at h; cases h
      | some v =>
          rw [hf] at h
          dsimp only at h
          split_ifs at h with hp
          injection h with heq; subst heq; simp [TreeResTree.size]
  exact ⟨hsz, hunsat, (CNF.unsat_iff_unSatWord F).mp hunsat⟩

/-- Completeness of `unitContraSearch`: succeeds whenever `[] ∈ F` or `F` contains complementary
unit clauses `[⟨v, true⟩]` and `[⟨v, false⟩]`. -/
theorem unitContraSearch_complete {n : Nat} {F : CNF n}
    (h : ([] : Clause n) ∈ F ∨ ∃ v : Fin n, [⟨v, true⟩] ∈ F ∧ [⟨v, false⟩] ∈ F) :
    ∃ π : TreeResProof F, unitContraSearch F = some π ∧ π.tree.size ≤ 3 := by
  by_cases hnil : ([] : Clause n) ∈ F
  · exact ⟨⟨.leaf [], decide_eq_true hnil, rfl⟩,
      by simp [unitContraSearch, hnil], by simp [TreeResTree.size]⟩
  · have hex : ∃ v : Fin n, [⟨v, true⟩] ∈ F ∧ [⟨v, false⟩] ∈ F := h.resolve_left hnil
    obtain ⟨v₀, hvT, hvF⟩ := hex
    cases hf : (List.finRange n).find?
        (fun v => decide ([⟨v, true⟩] ∈ F) && decide ([⟨v, false⟩] ∈ F)) with
    | none =>
        exfalso
        have hn := List.find?_eq_none.mp hf v₀ (List.mem_finRange v₀)
        simp [hvT, hvF] at hn
    | some v =>
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        dsimp only [unitContraSearch]
        simp only [hnil, ↓reduceDIte, hf, hpred, true_and]
        exact ⟨_, rfl, by simp [TreeResTree.size]⟩

private def bpTryLit {n : Nat}
    (solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n))
    (avail : List (Fin n)) (F : CNF n) (w : Fin n) (val : Bool)
    (cont : Option (TreeResTree n)) : Option (TreeResTree n) :=
  let avail' := avail.filter (fun u => decide (u ≠ w))
  match solveSmall avail' (restrictedCNF F ⟨w, val⟩) with
  | none => cont
  | some tSmall =>
      match solveLarge avail' (restrictedCNF F ⟨w, !val⟩) with
      | none => none
      | some tLarge => some (combineLiftedTrees w val F tSmall tLarge)

private def bpTryCands {n : Nat}
    (solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n))
    (avail : List (Fin n)) (F : CNF n) : List (Fin n) → Option (TreeResTree n)
  | [] => none
  | w :: ws =>
      bpTryLit solveSmall solveLarge avail F w false
        (bpTryLit solveSmall solveLarge avail F w true
          (bpTryCands solveSmall solveLarge avail F ws))

/-- Core recursive Beame–Pitassi heavy-subtree search parameterized by log₂ budget `b` and
remaining-variable bound `k`. Returns a raw `TreeResTree n` refuting `F` when one with at most
`2 ^ b` leaves exists over variables in `avail`. -/
def bpSearchAux {n : Nat} : Nat → Nat → List (Fin n) → CNF n → Option (TreeResTree n)
  | 0, _, _, F =>
      if ([] : Clause n) ∈ F then some (.leaf []) else none
  | _ + 1, 0, _, F =>
      if ([] : Clause n) ∈ F then some (.leaf []) else none
  | b + 1, k + 1, avail, F =>
      if ([] : Clause n) ∈ F then some (.leaf [])
      else
        bpTryCands (fun a' F' => bpSearchAux b k a' F')
          (fun a' F' => bpSearchAux (b + 1) k a' F') avail F avail

/-- Constructive Beame–Pitassi (*FOCS 1996*) bounded-budget `TreeRes` automator: given `F : CNF n`
and log₂-size budget `b`, searches for a valid `TreeResProof F` using heavy-subtree branching. -/
def beamePitassiSearch {n : Nat} (F : CNF n) (b : Nat) : Option (TreeResProof F) :=
  match bpSearchAux b n (List.finRange n) F with
  | none => none
  | some t =>
      if hv : t.isValid F = true ∧ t.rootClause = [] then
        some ⟨t, hv.1, hv.2⟩
      else none

private theorem bpTryLit_sound {n : Nat}
    {solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n)}
    (hs_sound : ∀ a F' t, solveSmall a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    (hl_sound : ∀ a F' t, solveLarge a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    {avail : List (Fin n)} {F : CNF n} {w : Fin n} {val : Bool}
    {cont : Option (TreeResTree n)} {t : TreeResTree n}
    (hcont : cont = some t → t.isValid F = true ∧ t.rootClause = [])
    (h : bpTryLit solveSmall solveLarge avail F w val cont = some t) :
    t.isValid F = true ∧ t.rootClause = [] := by
  dsimp only [bpTryLit] at h
  cases h1 : solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) with
  | none => rw [h1] at h; exact hcont h
  | some tSmall =>
      rw [h1] at h
      cases h2 : solveLarge (avail.filter (fun u => decide (u ≠ w)))
          (restrictedCNF F ⟨w, !val⟩) with
      | none => rw [h2] at h; cases h
      | some tLarge =>
          rw [h2] at h
          injection h with heq
          subst heq
          obtain ⟨hSv, hSr⟩ := hs_sound _ _ _ h1
          obtain ⟨hLv, hLr⟩ := hl_sound _ _ _ h2
          have hsp := combineLiftedTrees_spec w val F tSmall tLarge hSv hSr hLv hLr
          exact ⟨hsp.1, hsp.2.1⟩

private theorem bpTryCands_sound {n : Nat}
    {solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n)}
    (hs_sound : ∀ a F' t, solveSmall a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    (hl_sound : ∀ a F' t, solveLarge a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    {avail : List (Fin n)} {F : CNF n} (cands : List (Fin n)) {t : TreeResTree n}
    (h : bpTryCands solveSmall solveLarge avail F cands = some t) :
    t.isValid F = true ∧ t.rootClause = [] := by
  induction cands with
  | nil => cases h
  | cons w ws ih =>
      unfold bpTryCands at h
      exact bpTryLit_sound hs_sound hl_sound
        (bpTryLit_sound hs_sound hl_sound ih) h

private theorem bpSearchAux_sound :
    ∀ (b k : Nat) {n : Nat} (avail : List (Fin n)) (F : CNF n) (t : TreeResTree n),
      bpSearchAux b k avail F = some t → t.isValid F = true ∧ t.rootClause = [] := by
  intro b
  induction b with
  | zero =>
      intro k n avail F t h
      unfold bpSearchAux at h
      split_ifs at h with hnil
      · injection h with heq; subst heq
        exact ⟨decide_eq_true hnil, rfl⟩
  | succ b ihB =>
      intro k
      induction k with
      | zero =>
          intro n avail F t h
          unfold bpSearchAux at h
          split_ifs at h with hnil
          · injection h with heq; subst heq
            exact ⟨decide_eq_true hnil, rfl⟩
      | succ k ihK =>
          intro n avail F t h
          unfold bpSearchAux at h
          split_ifs at h with hnil
          · injection h with heq; subst heq
            exact ⟨decide_eq_true hnil, rfl⟩
          · exact bpTryCands_sound (fun a' F' t' h' => ihB k a' F' t' h')
              (fun a' F' t' h' => ihK a' F' t' h') avail h

private theorem bpTryLit_size_le {n : Nat} {S_small S_large : Nat}
    {solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n)}
    (hs_sz : ∀ a F' t, solveSmall a F' = some t → t.size ≤ S_small)
    (hl_sz : ∀ a F' t, solveLarge a F' = some t → t.size ≤ S_large)
    {avail : List (Fin n)} {F : CNF n} {w : Fin n} {val : Bool}
    {cont : Option (TreeResTree n)} {t : TreeResTree n}
    (hSv_ok : ∀ a F' t, solveSmall a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    (hLv_ok : ∀ a F' t, solveLarge a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    (hcont : cont = some t → t.size ≤ 1 + S_small + S_large)
    (h : bpTryLit solveSmall solveLarge avail F w val cont = some t) :
    t.size ≤ 1 + S_small + S_large := by
  dsimp only [bpTryLit] at h
  cases h1 : solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) with
  | none => rw [h1] at h; exact hcont h
  | some tSmall =>
      rw [h1] at h
      cases h2 : solveLarge (avail.filter (fun u => decide (u ≠ w)))
          (restrictedCNF F ⟨w, !val⟩) with
      | none => rw [h2] at h; cases h
      | some tLarge =>
          rw [h2] at h
          injection h with heq
          subst heq
          obtain ⟨hSv, hSr⟩ := hSv_ok _ _ _ h1
          obtain ⟨hLv, hLr⟩ := hLv_ok _ _ _ h2
          have hsp := combineLiftedTrees_spec w val F tSmall tLarge hSv hSr hLv hLr
          have hsz1 := hs_sz _ _ _ h1
          have hsz2 := hl_sz _ _ _ h2
          omega

private theorem bpTryCands_size_le {n : Nat} {S_small S_large : Nat}
    {solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n)}
    (hs_sz : ∀ a F' t, solveSmall a F' = some t → t.size ≤ S_small)
    (hl_sz : ∀ a F' t, solveLarge a F' = some t → t.size ≤ S_large)
    (hSv_ok : ∀ a F' t, solveSmall a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    (hLv_ok : ∀ a F' t, solveLarge a F' = some t → t.isValid F' = true ∧ t.rootClause = [])
    {avail : List (Fin n)} {F : CNF n} (cands : List (Fin n)) {t : TreeResTree n}
    (h : bpTryCands solveSmall solveLarge avail F cands = some t) :
    t.size ≤ 1 + S_small + S_large := by
  induction cands with
  | nil => cases h
  | cons w ws ih =>
      unfold bpTryCands at h
      exact bpTryLit_size_le hs_sz hl_sz hSv_ok hLv_ok
        (bpTryLit_size_le hs_sz hl_sz hSv_ok hLv_ok ih) h

private theorem bpSearchAux_size_le :
    ∀ (b k : Nat) {n : Nat} (avail : List (Fin n)) (F : CNF n) (t : TreeResTree n),
      bpSearchAux b k avail F = some t → t.size ≤ (2 * k + 2) ^ b := by
  intro b
  induction b with
  | zero =>
      intro k n avail F t h
      unfold bpSearchAux at h
      split_ifs at h
      injection h with heq; subst heq
      rw [Nat.pow_zero]
      exact Nat.le_refl 1
  | succ b ihB =>
      intro k
      induction k with
      | zero =>
          intro n avail F t h
          unfold bpSearchAux at h
          split_ifs at h
          injection h with heq; subst heq
          dsimp only [TreeResTree.size]
          exact Nat.one_le_pow (b + 1) _ (by omega)
      | succ k ihK =>
          intro n avail F t h
          unfold bpSearchAux at h
          split_ifs at h
          · injection h with heq; subst heq
            dsimp only [TreeResTree.size]
            exact Nat.one_le_pow (b + 1) _ (by omega)
          · have hsz := bpTryCands_size_le
              (fun a' F' t' h' => ihB k a' F' t' h')
              (fun a' F' t' h' => ihK a' F' t' h')
              (fun a' F' t' h' => bpSearchAux_sound b k a' F' t' h')
              (fun a' F' t' h' => bpSearchAux_sound (b + 1) k a' F' t' h')
              avail ‹_›
            set A := 2 * k + 2
            have hA2 : 2 ≤ A := by omega
            have h1A : 1 ≤ A ^ b := Nat.one_le_pow b A (by omega)
            have hstep1 : 1 + A ^ b + A ^ (b + 1) ≤ A ^ (b + 1) + 2 * A ^ b := by omega
            have hstep2 : A ^ (b + 1) + 2 * A ^ b = (A + 2) * A ^ b := by
              rw [Nat.pow_succ, Nat.add_mul]
              ring
            have hstep3 : (A + 2) * A ^ b ≤ (A + 2) ^ (b + 1) := by
              rw [Nat.pow_succ']
              exact Nat.mul_le_mul_left (A + 2) (Nat.pow_le_pow_left (Nat.le_add_right A 2) b)
            have hA_next : A + 2 = 2 * (k + 1) + 2 := by omega
            rw [← hA_next]
            omega

/-- **Soundness & Size Guarantee of `beamePitassiSearch` (`100%` `[propext, Quot.sound]`):**
every returned `π` is a valid `TreeResProof F` of size `≤ (2 * n + 2) ^ b`, certifying both
`F.Unsatisfiable` and `OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true`. -/
theorem beamePitassiSearch_sound {n : Nat} {F : CNF n} {b : Nat} {π : TreeResProof F}
    (h : beamePitassiSearch F b = some π) :
    π.tree.size ≤ (2 * n + 2) ^ b ∧
    F.Unsatisfiable ∧
    OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true := by
  dsimp only [beamePitassiSearch] at h
  cases hx : bpSearchAux b n (List.finRange n) F with
  | none => rw [hx] at h; cases h
  | some t =>
      rw [hx] at h
      dsimp only at h
      split_ifs at h with hv
      injection h with heq; subst heq
      have hsz := bpSearchAux_size_le b n (List.finRange n) F t hx
      have hunsat : F.Unsatisfiable := treeRes_sound hv.1 hv.2
      exact ⟨hsz, hunsat, (CNF.unsat_iff_unSatWord F).mp hunsat⟩

private theorem bpTryLit_spec {n : Nat}
    (solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n))
    (avail : List (Fin n)) (F : CNF n) (w : Fin n) (val : Bool)
    (cont : Option (TreeResTree n))
    (hlarge_ok :
      (solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩)).isSome = true →
      (solveLarge (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, !val⟩)).isSome = true)
    (hwin :
      (solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩)).isSome = true ∨
      cont.isSome = true) :
    (bpTryLit solveSmall solveLarge avail F w val cont).isSome = true := by
  dsimp only [bpTryLit]
  cases hsm : solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) with
  | none =>
      rcases hwin with h | hc
      · rw [hsm] at h; cases h
      · exact hc
  | some tS =>
      have hlg := hlarge_ok (by rw [hsm]; rfl)
      rw [Option.isSome_iff_exists] at hlg
      obtain ⟨tL, htL⟩ := hlg
      rw [htL]; rfl

private theorem bpTryCands_spec {n : Nat}
    (solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n))
    (avail : List (Fin n)) (F : CNF n)
    (hlarge_ok : ∀ w ∈ avail, ∀ val : Bool,
      (solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩)).isSome = true →
      (solveLarge (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, !val⟩)).isSome = true) :
    ∀ cands : List (Fin n),
      (∀ w ∈ cands, w ∈ avail) →
      (∃ w ∈ cands, ∃ val : Bool,
        (solveSmall (avail.filter (fun u => decide (u ≠ w)))
          (restrictedCNF F ⟨w, val⟩)).isSome = true) →
      (bpTryCands solveSmall solveLarge avail F cands).isSome = true := by
  intro cands
  induction cands with
  | nil => intro _ ⟨w, hw, _⟩; cases hw
  | cons w ws ih =>
      intro hsub ⟨w0, hw0, val0, hok⟩
      unfold bpTryCands
      have hw_avail : w ∈ avail := hsub w List.mem_cons_self
      refine bpTryLit_spec solveSmall solveLarge avail F w false _ (hlarge_ok w hw_avail false) ?_
      rcases List.mem_cons.mp hw0 with hw_eq | hw_ws
      · subst hw_eq
        cases val0
        · exact Or.inl hok
        · exact Or.inr (bpTryLit_spec solveSmall solveLarge avail F w0 true _
            (hlarge_ok w0 hw_avail true) (Or.inl hok))
      · exact Or.inr (bpTryLit_spec solveSmall solveLarge avail F w true _
          (hlarge_ok w hw_avail true)
          (Or.inr (ih (fun x hx => hsub x (List.mem_cons_of_mem w hx))
            ⟨w0, hw_ws, val0, hok⟩)))

private theorem bpSearchAux_complete_aux :
    ∀ (b k : Nat) {n : Nat} (avail : List (Fin n)) (F : CNF n),
      avail.length ≤ k →
      CNFVarsIn avail F →
      (∃ t : TreeResProof F, t.tree.leaves ≤ 2 ^ b) →
      (bpSearchAux b k avail F).isSome = true := by
  intro b
  induction b with
  | zero =>
      intro k n avail F _ _ ⟨t, hle⟩
      unfold bpSearchAux
      cases ht : t.tree with
      | leaf c =>
          have hnil : c = [] := by have hr := t.root_nil; rw [ht] at hr; exact hr
          subst hnil
          have hmem : [] ∈ F := of_decide_eq_true (by have hv := t.valid; rw [ht] at hv; exact hv)
          simp [hmem]
      | resolve v c l r =>
          exfalso
          have h1 := l.one_le_leaves
          have h2 := r.one_le_leaves
          rw [ht, TreeResTree.leaves, Nat.pow_zero] at hle
          omega
  | succ b ihB =>
      intro k
      induction k with
      | zero =>
          intro n avail F hk hvars ⟨t, hle⟩
          have havail_nil : avail = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
          subst havail_nil
          obtain ⟨t', _, hprop⟩ := exists_rootVar_in_avail_of_treeRes hvars t
          rcases hprop with ⟨hnil, _⟩ | ⟨v, _, _, _, hv, _⟩
          · dsimp only [bpSearchAux]
            simp [hnil]
          · cases hv
      | succ k ihK =>
          intro n avail F hk hvars ⟨t, hle⟩
          dsimp only [bpSearchAux]
          by_cases hnil : ([] : Clause n) ∈ F
          · simp [hnil]
          · simp only [hnil, ↓reduceIte]
            obtain ⟨t', hle', hprop⟩ := exists_rootVar_in_avail_of_treeRes hvars t
            rcases hprop with ⟨hnil', _⟩ | ⟨v, c, tL, tR, hv, ht'⟩
            · exact absurd hnil' hnil
            · have hc_nil : c = [] := by
                have hr := t'.root_nil; rw [ht'] at hr; exact hr
              subst hc_nil
              have hval' := t'.valid
              rw [ht'] at hval'
              simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true] at hval'
              obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hval'
              have hleaves' : tL.leaves + tR.leaves ≤ 2 ^ (b + 1) := by
                have := Nat.le_trans hle' hle
                rwa [ht', TreeResTree.leaves] at this
              have hsum_split : tL.leaves ≤ 2 ^ b ∨ tR.leaves ≤ 2 ^ b := by
                rw [Nat.pow_succ] at hleaves'
                omega
              have hlarge_ok : ∀ w ∈ avail, ∀ val : Bool,
                  (bpSearchAux b k (avail.filter (fun u => decide (u ≠ w)))
                    (restrictedCNF F ⟨w, val⟩)).isSome = true →
                  (bpSearchAux (b + 1) k (avail.filter (fun u => decide (u ≠ w)))
                    (restrictedCNF F ⟨w, !val⟩)).isSome = true := by
                intro w hw val _
                have hlen_w : (avail.filter (fun u => decide (u ≠ w))).length ≤ k := by
                  have hlt := length_filter_ne_lt avail hw
                  omega
                have hvars_w : CNFVarsIn (avail.filter (fun u => decide (u ≠ w)))
                    (restrictedCNF F ⟨w, !val⟩) :=
                  restrictedCNF_varsIn ⟨w, !val⟩ hvars
                obtain ⟨tW, htW_leaves, _⟩ := restrictTreeProof ⟨w, !val⟩ t
                exact ihK _ _ hlen_w hvars_w ⟨tW, Nat.le_trans htW_leaves hle⟩
              refine bpTryCands_spec _ _ avail F hlarge_ok avail (fun _ h => h) ?_
              have hlen_v : (avail.filter (fun u => decide (u ≠ v))).length ≤ k := by
                have hlt := length_filter_ne_lt avail hv
                omega
              rcases hsum_split with hL_sm | hR_sm
              · have hnl : (⟨v, false⟩ : Lit n) ∉ tL.rootClause := fun hm => by
                  rcases hsubL ⟨v, false⟩ hm with heq | hmem
                  · cases heq
                  · cases hmem
                have hsp := restrictTree_props ⟨v, false⟩ tL hvL hnl
                have hroot : (restrictTree ⟨v, false⟩ tL).rootClause = [] := by
                  cases hrc : (restrictTree ⟨v, false⟩ tL).rootClause with
                  | nil => rfl
                  | cons x _ =>
                      exfalso
                      have hmem := List.mem_filter.mp (hsp.2.1 x (hrc ▸ List.mem_cons_self))
                      rcases hsubL x hmem.1 with rfl | hmem'
                      · exact (of_decide_eq_true hmem.2) rfl
                      · cases hmem'
                let pL : TreeResProof (restrictedCNF F ⟨v, false⟩) :=
                  ⟨restrictTree ⟨v, false⟩ tL, hsp.1, hroot⟩
                have hvarsL : CNFVarsIn (avail.filter (fun u => decide (u ≠ v)))
                    (restrictedCNF F ⟨v, false⟩) :=
                  restrictedCNF_varsIn ⟨v, false⟩ hvars
                exact ⟨v, hv, false, ihB k _ _ hlen_v hvarsL
                  ⟨pL, Nat.le_trans hsp.2.2.1 hL_sm⟩⟩
              · have hnl : (⟨v, true⟩ : Lit n) ∉ tR.rootClause := fun hm => by
                  rcases hsubR ⟨v, true⟩ hm with heq | hmem
                  · cases heq
                  · cases hmem
                have hsp := restrictTree_props ⟨v, true⟩ tR hvR hnl
                have hroot : (restrictTree ⟨v, true⟩ tR).rootClause = [] := by
                  cases hrc : (restrictTree ⟨v, true⟩ tR).rootClause with
                  | nil => rfl
                  | cons x _ =>
                      exfalso
                      have hmem := List.mem_filter.mp (hsp.2.1 x (hrc ▸ List.mem_cons_self))
                      rcases hsubR x hmem.1 with rfl | hmem'
                      · exact (of_decide_eq_true hmem.2) rfl
                      · cases hmem'
                let pR : TreeResProof (restrictedCNF F ⟨v, true⟩) :=
                  ⟨restrictTree ⟨v, true⟩ tR, hsp.1, hroot⟩
                have hvarsR : CNFVarsIn (avail.filter (fun u => decide (u ≠ v)))
                    (restrictedCNF F ⟨v, true⟩) :=
                  restrictedCNF_varsIn ⟨v, true⟩ hvars
                exact ⟨v, hv, true, ihB k _ _ hlen_v hvarsR
                  ⟨pR, Nat.le_trans hsp.2.2.1 hR_sm⟩⟩

/-- **Completeness & `n ^ {O(log S)}` Output-Size Bound (`beamePitassiSearch_complete_of_treeRes`):**
Whenever `F : CNF n` admits a `TreeResProof` with `t.tree.leaves ≤ 2 ^ b` (in particular
whenever `t.tree.size ≤ 2 ^ b`), `beamePitassiSearch F b` succeeds and returns a valid
`TreeResProof F` of size `≤ (2 * n + 2) ^ b`. -/
theorem beamePitassiSearch_complete_of_treeRes {n : Nat} {F : CNF n} {b : Nat}
    (hex : ∃ t : TreeResProof F, t.tree.leaves ≤ 2 ^ b) :
    ∃ π : TreeResProof F,
      beamePitassiSearch F b = some π ∧ π.tree.size ≤ (2 * n + 2) ^ b := by
  have hvars : CNFVarsIn (List.finRange n) F := fun _ _ lt _ => List.mem_finRange lt.var
  have hlen : (List.finRange n).length ≤ n := by rw [List.length_finRange]
  have hsome := bpSearchAux_complete_aux b n (List.finRange n) F hlen hvars hex
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨t, ht⟩ := hsome
  obtain ⟨hv, hr⟩ := bpSearchAux_sound b n (List.finRange n) F t ht
  have hsz := bpSearchAux_size_le b n (List.finRange n) F t ht
  dsimp only [beamePitassiSearch]
  simp only [ht, hv, hr, and_self, ↓reduceDIte]
  exact ⟨⟨t, hv, hr⟩, rfl, hsz⟩

/-- Corollary of `beamePitassiSearch_complete_of_treeRes` phrased directly in `t.tree.size ≤ 2 ^ b`. -/
theorem beamePitassiSearch_complete_of_treeRes_size {n : Nat} {F : CNF n} {b : Nat}
    (t : TreeResProof F) (hsz : t.tree.size ≤ 2 ^ b) :
    ∃ π : TreeResProof F,
      beamePitassiSearch F b = some π ∧ π.tree.size ≤ (2 * n + 2) ^ b :=
  beamePitassiSearch_complete_of_treeRes ⟨t, Nat.le_trans t.tree.leaves_le_size hsz⟩

/-! ## Section 3: Explicit Quasi-Polynomial Step Count & Iterative-Budget `TreeRes` Automator -/

private def bpTryLitSteps {n : Nat}
    (solveSmall : List (Fin n) → CNF n → Option (TreeResTree n))
    (stepsSmall stepsLarge : List (Fin n) → CNF n → Nat)
    (avail : List (Fin n)) (F : CNF n) (w : Fin n) (val : Bool)
    (contSteps : Nat) : Nat :=
  let avail' := avail.filter (fun u => decide (u ≠ w))
  stepsSmall avail' (restrictedCNF F ⟨w, val⟩) +
    match solveSmall avail' (restrictedCNF F ⟨w, val⟩) with
    | none => contSteps
    | some _ => stepsLarge avail' (restrictedCNF F ⟨w, !val⟩)

private def bpTryCandsSteps {n : Nat}
    (solveSmall _solveLarge : List (Fin n) → CNF n → Option (TreeResTree n))
    (stepsSmall stepsLarge : List (Fin n) → CNF n → Nat)
    (avail : List (Fin n)) (F : CNF n) : List (Fin n) → Nat
  | [] => 0
  | w :: ws =>
      bpTryLitSteps solveSmall stepsSmall stepsLarge avail F w false
        (bpTryLitSteps solveSmall stepsSmall stepsLarge avail F w true
          (bpTryCandsSteps solveSmall _solveLarge stepsSmall stepsLarge avail F ws))

/-- Exact computable recursive step count of `bpSearchAux b k avail F`, counting `F.length + 1`
per base empty-clause check and accumulating subproblem work cleanly. -/
def bpSearchSteps {n : Nat} : Nat → Nat → List (Fin n) → CNF n → Nat
  | 0, _, _, F => F.length + 1
  | _ + 1, 0, _, F => F.length + 1
  | b + 1, k + 1, avail, F =>
      if ([] : Clause n) ∈ F then F.length + 1
      else
        (F.length + 1) +
        bpTryCandsSteps
          (fun a' F' => bpSearchAux b k a' F')
          (fun a' F' => bpSearchAux (b + 1) k a' F')
          (fun a' F' => bpSearchSteps b k a' F')
          (fun a' F' => bpSearchSteps (b + 1) k a' F')
          avail F avail

/-- Exact step count of `beamePitassiSearch F b`. -/
def beamePitassiSteps {n : Nat} (F : CNF n) (b : Nat) : Nat :=
  bpSearchSteps b n (List.finRange n) F

private theorem bpTryLitSteps_bound {n : Nat} {S_sm S_lg K : Nat}
    {solveSmall : List (Fin n) → CNF n → Option (TreeResTree n)}
    {stepsSmall stepsLarge : List (Fin n) → CNF n → Nat}
    {avail : List (Fin n)} {F : CNF n} {w : Fin n} {val : Bool} {contSteps : Nat}
    (hsm : stepsSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) ≤ S_sm)
    (hlg : stepsLarge (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, !val⟩) ≤ S_lg)
    (hcont : contSteps ≤ K * S_sm + S_lg) :
    bpTryLitSteps solveSmall stepsSmall stepsLarge avail F w val contSteps ≤
      (K + 1) * S_sm + S_lg := by
  dsimp only [bpTryLitSteps]
  cases solveSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) with
  | none =>
      dsimp only
      have : (K + 1) * S_sm + S_lg = S_sm + (K * S_sm + S_lg) := by ring
      omega
  | some _ =>
      dsimp only
      have : (K + 1) * S_sm + S_lg = S_sm + K * S_sm + S_lg := by ring
      omega

private theorem bpTryCandsSteps_bound {n : Nat} {L S_sm S_lg : Nat}
    {solveSmall solveLarge : List (Fin n) → CNF n → Option (TreeResTree n)}
    {stepsSmall stepsLarge : List (Fin n) → CNF n → Nat}
    {avail : List (Fin n)} {F : CNF n}
    (_hF : F.length ≤ L)
    (hsm : ∀ w ∈ avail, ∀ val : Bool,
      stepsSmall (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, val⟩) ≤ S_sm)
    (hlg : ∀ w ∈ avail, ∀ val : Bool,
      stepsLarge (avail.filter (fun u => decide (u ≠ w))) (restrictedCNF F ⟨w, !val⟩) ≤ S_lg) :
    ∀ cands : List (Fin n),
      (∀ w ∈ cands, w ∈ avail) →
      bpTryCandsSteps solveSmall solveLarge stepsSmall stepsLarge avail F cands ≤
        2 * cands.length * S_sm + S_lg := by
  intro cands
  induction cands with
  | nil => intro _; exact Nat.zero_le _
  | cons w ws ih =>
      intro hsub
      have hw : w ∈ avail := hsub w List.mem_cons_self
      have hws : ∀ u ∈ ws, u ∈ avail := fun u hu => hsub u (List.mem_cons_of_mem w hu)
      have hih := ih hws
      unfold bpTryCandsSteps
      have h1 := bpTryLitSteps_bound (solveSmall := solveSmall)
        (hsm w hw true) (hlg w hw true) hih
      have h2 := bpTryLitSteps_bound (solveSmall := solveSmall)
        (hsm w hw false) (hlg w hw false) h1
      have hlen : 2 * (w :: ws).length = 2 * ws.length + 1 + 1 := by
        simp only [List.length_cons]; omega
      rw [hlen]
      exact h2

private theorem bpSearchSteps_bound :
    ∀ (b k : Nat) {n : Nat} (avail : List (Fin n)) (F : CNF n),
      avail.length ≤ k →
      bpSearchSteps b k avail F ≤ (2 * k + 2) ^ (2 * b + 1) * (F.length + 1) := by
  intro b
  induction b with
  | zero =>
      intro k n avail F _
      unfold bpSearchSteps
      rw [Nat.mul_zero, Nat.zero_add, Nat.pow_one]
      exact Nat.le_mul_of_pos_left (F.length + 1) (by omega)
  | succ b ihB =>
      intro k
      induction k with
      | zero =>
          intro n avail F _
          unfold bpSearchSteps
          have h1 : 1 ≤ (2 * 0 + 2) ^ (2 * (b + 1) + 1) :=
            Nat.one_le_pow _ _ (by omega)
          exact Nat.le_mul_of_pos_left (F.length + 1) h1
      | succ k ihK =>
          intro n avail F hk
          unfold bpSearchSteps
          by_cases hnil : ([] : Clause n) ∈ F
          · simp only [hnil, ↓reduceIte]
            have h1 : 1 ≤ (2 * (k + 1) + 2) ^ (2 * (b + 1) + 1) :=
              Nat.one_le_pow _ _ (by omega)
            exact Nat.le_mul_of_pos_left (F.length + 1) h1
          · simp only [hnil, ↓reduceIte]
            set A := 2 * k + 2
            have hA2 : 2 ≤ A := by omega
            let S_sm := A ^ (2 * b + 1) * (F.length + 1)
            let S_lg := A ^ (2 * (b + 1) + 1) * (F.length + 1)
            have htry := bpTryCandsSteps_bound
              (solveSmall := fun a' F' => bpSearchAux b k a' F')
              (solveLarge := fun a' F' => bpSearchAux (b + 1) k a' F')
              (stepsSmall := fun a' F' => bpSearchSteps b k a' F')
              (stepsLarge := fun a' F' => bpSearchSteps (b + 1) k a' F')
              (L := F.length) (S_sm := S_sm) (S_lg := S_lg) (Nat.le_refl _)
              (fun w hw val => by
                have hlen_w : (avail.filter (fun u => decide (u ≠ w))).length ≤ k := by
                  have hlt := length_filter_ne_lt avail hw; omega
                have hrec := ihB k _ (restrictedCNF F ⟨w, val⟩) hlen_w
                have hFl := Nat.add_le_add_right (restrictedCNF_length_le F ⟨w, val⟩) 1
                exact Nat.le_trans hrec (Nat.mul_le_mul_left _ hFl))
              (fun w hw val => by
                have hlen_w : (avail.filter (fun u => decide (u ≠ w))).length ≤ k := by
                  have hlt := length_filter_ne_lt avail hw; omega
                have hrec := ihK _ (restrictedCNF F ⟨w, !val⟩) hlen_w
                have hFl := Nat.add_le_add_right (restrictedCNF_length_le F ⟨w, !val⟩) 1
                exact Nat.le_trans hrec (Nat.mul_le_mul_left _ hFl))
              avail (fun _ h => h)
            have h2a : 2 * avail.length ≤ A := by omega
            have hmul_a : 2 * avail.length * S_sm ≤ A * S_sm :=
              Nat.mul_le_mul_right S_sm h2a
            have hASm : A * S_sm = A ^ (2 * b + 2) * (F.length + 1) := by
              dsimp only [S_sm]
              rw [← Nat.mul_assoc, ← Nat.pow_succ']
            have hpow_alg : 1 + A ^ (2 * b + 2) + A ^ (2 * b + 3) ≤ (A + 2) ^ (2 * b + 3) := by
              have h1A : 1 ≤ A ^ (2 * b + 2) := Nat.one_le_pow _ A (by omega)
              have hle1 : 1 + A ^ (2 * b + 2) + A ^ (2 * b + 3) ≤
                  A ^ (2 * b + 3) + 2 * A ^ (2 * b + 2) := by omega
              have hle2 : A ^ (2 * b + 3) + 2 * A ^ (2 * b + 2) = (A + 2) * A ^ (2 * b + 2) := by
                rw [Nat.pow_succ', Nat.add_mul]; ring
              have hle3 : (A + 2) * A ^ (2 * b + 2) ≤ (A + 2) ^ (2 * b + 3) := by
                conv_rhs => rw [Nat.pow_succ']
                exact Nat.mul_le_mul_left (A + 2)
                  (Nat.pow_le_pow_left (Nat.le_add_right A 2) (2 * b + 2))
              exact Nat.le_trans hle1 (hle2 ▸ hle3)
            have hcomb : (F.length + 1) + (2 * avail.length * S_sm + S_lg) ≤
                (1 + A ^ (2 * b + 2) + A ^ (2 * b + 3)) * (F.length + 1) := by
              have hdist : (1 + A ^ (2 * b + 2) + A ^ (2 * b + 3)) * (F.length + 1) =
                  (F.length + 1) + A ^ (2 * b + 2) * (F.length + 1) +
                    A ^ (2 * b + 3) * (F.length + 1) := by ring
              have hS_lg_eq : S_lg = A ^ (2 * b + 3) * (F.length + 1) := by
                dsimp only [S_lg]; rfl
              omega
            have hAnext : (A + 2) ^ (2 * b + 3) = (2 * (k + 1) + 2) ^ (2 * (b + 1) + 1) := by
              have h1 : A + 2 = 2 * (k + 1) + 2 := by omega
              have h2 : 2 * b + 3 = 2 * (b + 1) + 1 := by omega
              rw [h1, h2]
            rw [← hAnext]
            exact Nat.le_trans (Nat.add_le_add_left htry _)
              (Nat.le_trans hcomb (Nat.mul_le_mul_right (F.length + 1) hpow_alg))

/-- **Explicit Quasi-Polynomial Step Bound (`beamePitassiSearch_steps_quasipoly`):**
Unconditionally for every `F : CNF n` and budget `b : Nat`, `beamePitassiSteps F b` is bounded by
`(2 * n + 2) ^ (2 * b + 1) * (F.length + 1) = (n · |F|) ^ {O(log S)}`. -/
theorem beamePitassiSearch_steps_quasipoly {n : Nat} (F : CNF n) (b : Nat) :
    beamePitassiSteps F b ≤ (2 * n + 2) ^ (2 * b + 1) * (F.length + 1) :=
  bpSearchSteps_bound b n (List.finRange n) F (by rw [List.length_finRange])

private def bpAutoFrom {n : Nat} (F : CNF n) (cur rem : Nat) : Option (TreeResProof F) :=
  match beamePitassiSearch F cur with
  | some π => some π
  | none =>
      match rem with
      | 0 => none
      | r + 1 => bpAutoFrom F (cur + 1) r

/-- Iterative-budget Beame–Pitassi automator testing budgets `0, 1, ..., maxBudget` in sequence. -/
def beamePitassiAutomate {n : Nat} (F : CNF n) (maxBudget : Nat) : Option (TreeResProof F) :=
  bpAutoFrom F 0 maxBudget

private def bpAutoStepsFrom {n : Nat} (F : CNF n) (cur rem : Nat) : Nat :=
  beamePitassiSteps F cur +
    match beamePitassiSearch F cur with
    | some _ => 0
    | none =>
        match rem with
        | 0 => 0
        | r + 1 => bpAutoStepsFrom F (cur + 1) r

/-- Total step count executed by `beamePitassiAutomate F maxBudget`. -/
def beamePitassiAutomateSteps {n : Nat} (F : CNF n) (maxBudget : Nat) : Nat :=
  bpAutoStepsFrom F 0 maxBudget

private theorem bpAutoFrom_sound {n : Nat} {F : CNF n} :
    ∀ (cur rem : Nat) {π : TreeResProof F},
      bpAutoFrom F cur rem = some π →
      ∃ b, cur ≤ b ∧ b ≤ cur + rem ∧ beamePitassiSearch F b = some π := by
  intro cur rem
  induction rem generalizing cur with
  | zero =>
      intro π h
      unfold bpAutoFrom at h
      cases hs : beamePitassiSearch F cur with
      | none => rw [hs] at h; cases h
      | some π₀ =>
          rw [hs] at h; injection h with heq; subst heq
          exact ⟨cur, Nat.le_refl _, Nat.le_refl _, hs⟩
  | succ rem ih =>
      intro π h
      unfold bpAutoFrom at h
      cases hs : beamePitassiSearch F cur with
      | some π₀ =>
          rw [hs] at h; injection h with heq; subst heq
          exact ⟨cur, Nat.le_refl _, by omega, hs⟩
      | none =>
          rw [hs] at h
          obtain ⟨b, hb1, hb2, hbs⟩ := ih (cur + 1) h
          exact ⟨b, by omega, by omega, hbs⟩

private theorem bpAutoFrom_complete {n : Nat} {F : CNF n} :
    ∀ (rem cur bTarget : Nat),
      cur ≤ bTarget →
      bTarget ≤ cur + rem →
      (beamePitassiSearch F bTarget).isSome = true →
      ∃ b ≤ bTarget, ∃ π : TreeResProof F,
        bpAutoFrom F cur rem = some π ∧ beamePitassiSearch F b = some π := by
  intro rem
  induction rem with
  | zero =>
      intro cur bTarget h1 h2 hok
      have heq : cur = bTarget := by omega
      subst heq
      rw [Option.isSome_iff_exists] at hok
      obtain ⟨π, hπ⟩ := hok
      refine ⟨cur, Nat.le_refl _, π, ?_, hπ⟩
      unfold bpAutoFrom; rw [hπ]
  | succ rem ih =>
      intro cur bTarget h1 h2 hok
      cases hs : beamePitassiSearch F cur with
      | some π =>
          exact ⟨cur, h1, π, by unfold bpAutoFrom; rw [hs], hs⟩
      | none =>
          have hlt : cur < bTarget := by
            rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
            · rw [Option.isSome_iff_exists] at hok
              obtain ⟨π, hπ⟩ := hok
              rw [hs] at hπ; cases hπ
            · exact hlt'
          obtain ⟨b, hb_le, π, hrec, hbs⟩ := ih (cur + 1) bTarget hlt (by omega) hok
          refine ⟨b, hb_le, π, ?_, hbs⟩
          unfold bpAutoFrom; rw [hs]; exact hrec

private theorem exists_treeRes_leaves_le_pow {n : Nat} :
    ∀ (k : Nat) (avail : List (Fin n)) (cnf : CNF n),
      avail.length ≤ k → CNFVarsIn avail cnf → TreeResProof cnf →
      ∃ t0 : TreeResProof cnf, t0.tree.leaves ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
      intro avail cnf hk hvars t
      have havail : avail = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
      subst havail
      obtain ⟨t', _, hprop⟩ := exists_rootVar_in_avail_of_treeRes hvars t
      rcases hprop with ⟨hnil, _⟩ | ⟨_, _, _, _, hv, _⟩
      · exact ⟨⟨.leaf [], decide_eq_true hnil, rfl⟩, by simp [TreeResTree.leaves]⟩
      · cases hv
  | succ k ih =>
      intro avail cnf hk hvars t
      cases avail with
      | nil =>
          obtain ⟨t0, hle⟩ := ih [] cnf (Nat.zero_le k) hvars t
          exact ⟨t0, Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩
      | cons w ws =>
          have hlen : ((w :: ws).filter (fun u => decide (u ≠ w))).length ≤ k := by
            have hlt := length_filter_ne_lt (w :: ws) List.mem_cons_self
            omega
          let l0 : Lit n := ⟨w, false⟩
          let l1 : Lit n := ⟨w, true⟩
          obtain ⟨p0, _, _⟩ := restrictTreeProof l0 t
          obtain ⟨p1, _, _⟩ := restrictTreeProof l1 t
          obtain ⟨t0, h0⟩ := ih _ _ hlen (restrictedCNF_varsIn l0 hvars) p0
          obtain ⟨t1, h1⟩ := ih _ _ hlen (restrictedCNF_varsIn l1 hvars) p1
          have hcomb := combineLiftedTrees_spec w false cnf t0.tree t1.tree t0.valid t0.root_nil
            t1.valid t1.root_nil
          have hcl : (combineLiftedTrees w false cnf t0.tree t1.tree).leaves ≤
              t0.tree.leaves + t1.tree.leaves := hcomb.2.2.2
          refine ⟨⟨combineLiftedTrees w false cnf t0.tree t1.tree, hcomb.1, hcomb.2.1⟩, ?_⟩
          dsimp only
          rw [Nat.pow_succ]
          omega

private theorem bpAutoStepsFrom_bound_target {n : Nat} (F : CNF n) :
    ∀ (rem cur bTarget : Nat),
      cur ≤ bTarget →
      bTarget ≤ cur + rem →
      (beamePitassiSearch F bTarget).isSome = true →
      bpAutoStepsFrom F cur rem ≤
        (bTarget - cur + 1) * (2 * n + 2) ^ (2 * bTarget + 1) * (F.length + 1) := by
  intro rem
  induction rem with
  | zero =>
      intro cur bTarget h1 h2 _
      have heq : cur = bTarget := by omega
      subst heq
      unfold bpAutoStepsFrom
      have h0 := beamePitassiSearch_steps_quasipoly F cur
      cases beamePitassiSearch F cur <;> simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add,
        Nat.one_mul] <;> exact h0
  | succ rem ih =>
      intro cur bTarget h1 h2 hok
      unfold bpAutoStepsFrom
      have hcur := beamePitassiSearch_steps_quasipoly F cur
      have hpow_le : (2 * n + 2) ^ (2 * cur + 1) ≤ (2 * n + 2) ^ (2 * bTarget + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hcur' : beamePitassiSteps F cur ≤
          (2 * n + 2) ^ (2 * bTarget + 1) * (F.length + 1) :=
        Nat.le_trans hcur (Nat.mul_le_mul_right _ hpow_le)
      cases hs : beamePitassiSearch F cur with
      | some _ =>
          simp only [Nat.add_zero]
          have hpos : 1 ≤ bTarget - cur + 1 := by omega
          have h1mul := Nat.le_mul_of_pos_left
            ((2 * n + 2) ^ (2 * bTarget + 1) * (F.length + 1)) hpos
          rw [Nat.mul_assoc]
          exact Nat.le_trans hcur' h1mul
      | none =>
          dsimp only
          have hlt : cur < bTarget := by
            rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
            · rw [Option.isSome_iff_exists] at hok
              obtain ⟨π, hπ⟩ := hok
              rw [hs] at hπ; cases hπ
            · exact hlt'
          have hih := ih (cur + 1) bTarget hlt (by omega) hok
          have hdiff : bTarget - cur + 1 = 1 + (bTarget - (cur + 1) + 1) := by omega
          rw [hdiff]
          have hdist : (1 + (bTarget - (cur + 1) + 1)) * (2 * n + 2) ^ (2 * bTarget + 1) *
              (F.length + 1) =
              (2 * n + 2) ^ (2 * bTarget + 1) * (F.length + 1) +
              (bTarget - (cur + 1) + 1) * (2 * n + 2) ^ (2 * bTarget + 1) * (F.length + 1) := by
            ring
          omega

/-- **Beame–Pitassi (`FOCS 1996`) Quasi-Polynomial Tree-Resolution Automation Theorem
(`beamePitassi_quasipoly_automates_treeRes`):**
1. *Choice-free soundness:* every `π` returned by `beamePitassiAutomate F maxBudget` is a valid
   `TreeResProof F` of size `≤ (2 * n + 2) ^ maxBudget`, certifying `F.Unsatisfiable` and
   `OptimalProofSystems.unSatWord`.
2. *Quasi-polynomial automation:* if `F` admits ANY `TreeResProof` `t` (with `S := t.tree.size`
   and `b := Nat.clog 2 S`, so `b ≤ Nat.log2 S + 1` and `S ≤ 2 ^ b`), then
   `beamePitassiAutomate F b` succeeds and returns `π : TreeResProof F` with
   `π.tree.size ≤ (2 * n + 2) ^ b` in total search steps at most
   `(2 * n + 2) ^ (2 * b + 2) * (F.length + 1) = (n · |F|) ^ {O(log S)}`. -/
theorem beamePitassi_quasipoly_automates_treeRes {n : Nat} (F : CNF n) :
    (∀ (maxBudget : Nat) (π : TreeResProof F),
      beamePitassiAutomate F maxBudget = some π →
      π.tree.size ≤ (2 * n + 2) ^ maxBudget ∧
      F.Unsatisfiable ∧
      OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true) ∧
    (∀ t : TreeResProof F,
      let b := Nat.clog 2 t.tree.size
      ∃ π : TreeResProof F,
        beamePitassiAutomate F b = some π ∧
        π.tree.size ≤ (2 * n + 2) ^ b ∧
        beamePitassiAutomateSteps F b ≤
          (2 * n + 2) ^ (2 * b + 2) * (F.length + 1)) := by
  refine ⟨?_, ?_⟩
  · intro maxBudget π h
    obtain ⟨b, _, hb_le, hbs⟩ := bpAutoFrom_sound 0 maxBudget h
    obtain ⟨hsz, hunsat, hword⟩ := beamePitassiSearch_sound hbs
    exact ⟨Nat.le_trans hsz (Nat.pow_le_pow_right (by omega) (by omega)), hunsat, hword⟩
  · intro t
    let b := Nat.clog 2 t.tree.size
    let bTarget := min b n
    have hvarsAll : CNFVarsIn (List.finRange n) F := fun _ _ x _ => List.mem_finRange x.var
    have hokTarget : (beamePitassiSearch F bTarget).isSome = true := by
      by_cases hbn : b ≤ n
      · have heq : bTarget = b := Nat.min_eq_left hbn
        rw [heq]
        have hpow : t.tree.size ≤ 2 ^ b := Nat.le_pow_clog (by decide) t.tree.size
        obtain ⟨π₀, hπ₀, _⟩ := beamePitassiSearch_complete_of_treeRes_size t hpow
        rw [hπ₀]; rfl
      · have hnb : n ≤ b := Nat.le_of_not_ge hbn
        have heq : bTarget = n := Nat.min_eq_right hnb
        rw [heq]
        obtain ⟨t0, ht0_leaves⟩ := exists_treeRes_leaves_le_pow n (List.finRange n) F
          (by rw [List.length_finRange]) hvarsAll t
        obtain ⟨π₀, hπ₀, _⟩ := beamePitassiSearch_complete_of_treeRes ⟨t0, ht0_leaves⟩
        rw [hπ₀]; rfl
    obtain ⟨b', hb'_le, π, hauto, hπb'⟩ := bpAutoFrom_complete b 0 bTarget (Nat.zero_le _)
      (by simp only [Nat.zero_add]; exact Nat.min_le_left b n) hokTarget
    obtain ⟨hsz', _, _⟩ := beamePitassiSearch_sound hπb'
    have hb'_le_b : b' ≤ b := Nat.le_trans hb'_le (Nat.min_le_left b n)
    have hsz : π.tree.size ≤ (2 * n + 2) ^ b :=
      Nat.le_trans hsz' (Nat.pow_le_pow_right (by omega) hb'_le_b)
    have hsteps := bpAutoStepsFrom_bound_target F b 0 bTarget (Nat.zero_le _)
      (by simp only [Nat.zero_add]; exact Nat.min_le_left b n) hokTarget
    rw [Nat.sub_zero] at hsteps
    have hbt_n : bTarget + 1 ≤ 2 * n + 2 := by
      have hm : bTarget ≤ n := Nat.min_le_right b n
      omega
    have hbt_b : 2 * bTarget + 1 ≤ 2 * b + 1 := by
      have hm : bTarget ≤ b := Nat.min_le_left b n
      omega
    have hpow_b : (2 * n + 2) ^ (2 * bTarget + 1) ≤ (2 * n + 2) ^ (2 * b + 1) :=
      Nat.pow_le_pow_right (by omega) hbt_b
    have hmul_c : (bTarget + 1) * (2 * n + 2) ^ (2 * bTarget + 1) ≤
        (2 * n + 2) ^ (2 * b + 2) := by
      have h1 : (bTarget + 1) * (2 * n + 2) ^ (2 * bTarget + 1) ≤
          (2 * n + 2) * (2 * n + 2) ^ (2 * b + 1) :=
        Nat.mul_le_mul hbt_n hpow_b
      have h2 : (2 * n + 2) * (2 * n + 2) ^ (2 * b + 1) = (2 * n + 2) ^ (2 * b + 2) := by
        rw [← Nat.pow_succ']
      exact h2 ▸ h1
    refine ⟨π, hauto, hsz, Nat.le_trans hsteps (Nat.mul_le_mul_right _ hmul_c)⟩

end PNP.TreeResBeamePitassiAutomator
