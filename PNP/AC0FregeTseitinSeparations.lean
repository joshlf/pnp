/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0FregeTseitinCore

/-!
# Exponential `AC⁰`-Frege `Tseitin` Lower Bounds & Strict `AC⁰`-Frege `⊊_p` `AC⁰[2]`-Frege Separation

Completes Ben-Sasson (2002), Maciel–Pitassi (1998), and Krajíček (1995) by deriving every
substituted axiom of `benSassonTseitin n` from `fOntoPhpCNF n` in depth `≤ 2` and size `O(n²)`,
yielding the unconditional exponential lower bound `ac0Frege_tseitin_exponential_lower_bound`,
simulating Hilbert `ac0FregeSystem d` inside `ac0PKFregeSystem d`, giving polynomial-size depth-`6`
`AC⁰[2]`-Frege refutations of `benSassonTseitin n`, and proving
`ac02Frege_strictly_p_dominates_ac0Frege`.

Prior-art attribution:
- `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`, `Logics/Propositional/Frege.lean`)
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`)
-/

namespace PNP.AC0FregeTseitinSeparations

open PNP.PigeonholeTreeResolution
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPSwitching
open PNP.AC0FregePHPKEval
open PNP.AC0FregePHPLowerBound
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.AC02FregeWRPBarrier
open PNP.AC0FregeTseitinCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems

/-! ### Section 1: Depth-`2` `fOntoPhpCNF` Derivations of Substituted Ben-Sasson Axioms -/

private def deriveNegPair {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (a₀ b₀ : Fin m)
    (hc : [⟨a₀, false⟩, ⟨b₀, false⟩] ∈ cnf) (hsz : 16 ≤ maxSz) :
    StRes b ⟨[.var a₀, .var b₀], []⟩ 10 := by
  let c : Clause m := [⟨a₀, false⟩, ⟨b₀, false⟩]
  let A := AC02Formula.var a₀
  let B := AC02Formula.var b₀
  let C := AC02Formula.orList [.neg A, .neg B]
  have hC : clauseToAC02 c = C := rfl
  have h1 := pushSt b (.hyp c) (decide_eq_true hc)
    (by change (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).depth ≤ 2
        rw [hC]
        exact seqDepth_le_of_all [] [C] 2 (fun _ h => by cases h)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega))
    (by change (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).size ≤ maxSz
        rw [hC]
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, C, AC02Formula.size, A, B]
        omega)
  have h1' : ac0FregeGet (ac0FregeRun [] h1.builder.steps) h1.idx = some ⟨[], [C]⟩ := by
    have hg := h1.get_eq
    change ac0FregeGet (ac0FregeRun [] h1.builder.steps) h1.idx = some ⟨[], [clauseToAC02 c]⟩ at hg
    rwa [← hC]
  have h2 := pushSt h1.builder (.ax A) rfl
    (seqDepth_le_of_all [A] [A] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A]
        omega)
  have h3 := pushNegL h2.builder h2.idx A [A] [] h2.get_eq
    (seqDepth_le_of_all [.neg A, A] [] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A]; omega)
  have h4 := pushStruct h3.builder h3.idx [.neg A, A] [] [.neg A, A, B] [] h3.get_eq
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hx2 with rfl
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => by cases h) rfl rfl
    (seqDepth_le_of_all [.neg A, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h5 := pushSt h4.builder (.ax B) rfl
    (seqDepth_le_of_all [B] [B] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, B]
        omega)
  have h6 := pushNegL h5.builder h5.idx B [B] [] h5.get_eq
    (seqDepth_le_of_all [.neg B, B] [] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, B]; omega)
  have h7 := pushStruct h6.builder h6.idx [.neg B, B] [] [.neg B, A, B] [] h6.get_eq
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hx2 with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => by cases h) rfl rfl
    (seqDepth_le_of_all [.neg B, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h4m : ac0FregeGet (ac0FregeRun [] h7.builder.steps) h4.idx = some ⟨[.neg A, A, B], []⟩ :=
    h7.mono _ _ (h6.mono _ _ (h5.mono _ _ h4.get_eq))
  have h8 := pushOrL h7.builder [h4.idx, h7.idx] [.neg A, .neg B] [A, B] [] rfl rfl rfl
    (fun q hq => by
      simp only [List.zip_cons_cons, List.zip_nil_right] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h4m
      · rcases List.mem_cons.mp hq' with rfl | hnil
        · exact h7.get_eq
        · cases hnil)
    (seqDepth_le_of_all [C, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · change 1 ≤ 2; omega
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h1m : ac0FregeGet (ac0FregeRun [] h8.builder.steps) h1.idx = some ⟨[], [C]⟩ :=
    h8.mono _ _ (h7.mono _ _ (h6.mono _ _ (h5.mono _ _ (h4.mono _ _ (h3.mono _ _ (h2.mono _ _ h1'))))))
  have h9 := pushStruct h8.builder h1.idx [] [C] [A, B] [C] h1m (fun _ h => by cases h)
    (fun x hx => hx) rfl
    (by change (AC02Formula.orList [.neg A, .neg B]).hasNoXor && true = true; rfl)
    (seqDepth_le_of_all [A, B] [C] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega))
    (by
      simp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B, C]
      omega)
  have h8m : ac0FregeGet (ac0FregeRun [] h9.builder.steps) h8.idx = some ⟨[C, A, B], []⟩ :=
    h9.mono _ _ h8.get_eq
  have h10 := pushCut h9.builder h9.idx h8.idx C [A, B] [] h9.get_eq h8m
    (seqDepth_le_of_all [A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  refine
    { builder := h10.builder
      idx := h10.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
        (monoExt_trans h4.mono (monoExt_trans h5.mono (monoExt_trans h6.mono
          (monoExt_trans h7.mono (monoExt_trans h8.mono (monoExt_trans h9.mono h10.mono))))))))
      idx_eq := ?_
      get_eq := h10.get_eq
      len_eq := ?_ }
  · rw [h10.idx_eq, h9.len_eq, h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq,
      h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
  · rw [h10.len_eq, h9.len_eq, h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq,
      h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]

private def derivePrefixPairBranches {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (x : Fin m) (hsz : 16 ≤ maxSz) :
    ∀ (ps : List (Fin m)),
      (∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf) →
      BrRes b (ps.map fun a => ⟨[.var a, .var x], []⟩) (10 * ps.length)
  | [], _ =>
    { builder := b
      idxs := []
      mono := fun _ _ h => h
      len_idxs := rfl
      get_all := fun _ h => by simp at h
      len_eq := rfl }
  | a :: as, hall => by
    have hfirst := deriveNegPair b a x (hall a List.mem_cons_self) hsz
    have hrest := derivePrefixPairBranches hfirst.builder x hsz as
      (fun u hu => hall u (List.mem_cons_of_mem a hu))
    refine
      { builder := hrest.builder
        idxs := hfirst.idx :: hrest.idxs
        mono := monoExt_trans hfirst.mono hrest.mono
        len_idxs := by simp [hrest.len_idxs]
        get_all := fun q hq => by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqrest
          · exact hrest.mono _ _ hfirst.get_eq
          · exact hrest.get_all q hqrest
        len_eq := by rw [hrest.len_eq, hfirst.len_eq, List.length_cons, Nat.mul_succ]; omega }

private theorem zip_br_map_eq {m : Nat} (idxs : List Nat) (ps : List (Fin m))
    (seq : List (AC0Sequent m)) (f : AC02Formula m → AC0Sequent m)
    (hl : idxs.length = ps.length)
    (hall : ∀ q ∈ idxs.zip (ps.map fun v => f (.var v)),
      ac0FregeGet seq q.1 = some q.2) :
    ∀ q ∈ idxs.zip (ps.map AC02Formula.var), ac0FregeGet seq q.1 = some (f q.2) := by
  intro q hq
  have hzip_map : idxs.zip (ps.map fun v => f (.var v)) =
      (idxs.zip (ps.map AC02Formula.var)).map fun p => (p.1, f p.2) := by
    clear * - hl
    induction idxs generalizing ps with
    | nil => cases ps with | nil => rfl | cons _ _ => simp at hl
    | cons ix ixs ih =>
      cases ps with
      | nil => simp at hl
      | cons a as =>
        simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
        exact ⟨trivial, ih as (by simpa using hl)⟩
  have hm : (q.1, f q.2) ∈ idxs.zip (ps.map fun v => f (.var v)) := by
    rw [hzip_map, List.mem_map]
    exact ⟨q, hq, rfl⟩
  exact hall _ hm

private def derivePrefixNegOr {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (ps : List (Fin m)) (x : Fin m)
    (hall : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf) (hsz : 16 + ps.length ≤ maxSz) :
    StRes b ⟨[], [.neg (.var x), .neg (.orList (ps.map AC02Formula.var))]⟩ (10 * ps.length + 3) := by
  let L := AC02Formula.orList (ps.map AC02Formula.var)
  let X := AC02Formula.var x
  have hnxL : L.hasNoXor = true := by change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
  have hdL : L.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
  have hsL : L.size = 1 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 1 + ps.length; rw [sumSize_varMap]
  have hbr := derivePrefixPairBranches b x (by omega) ps hall
  have hbr_len : hbr.idxs.length = ps.length := by simpa using hbr.len_idxs
  have hlen_br : hbr.idxs.length = (ps.map AC02Formula.var).length := by
    rw [hbr_len, List.length_map]
  have hbr_vars : ∀ q ∈ hbr.idxs.zip (ps.map AC02Formula.var),
      ac0FregeGet (ac0FregeRun [] hbr.builder.steps) q.1 = some ⟨[q.2, X], []⟩ :=
    zip_br_map_eq hbr.idxs ps (ac0FregeRun [] hbr.builder.steps)
      (fun φ => ⟨[φ, X], []⟩) hbr_len hbr.get_all
  have h1 := pushOrL hbr.builder hbr.idxs (ps.map AC02Formula.var) [X] []
    hlen_br rfl rfl hbr_vars
    (seqDepth_le_of_all [L, X] [] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · omega
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun _ h => by cases h))
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, L]
      rw [sumSize_varMap]
      omega)
  have h2 := pushNegR h1.builder h1.idx L [X] [] h1.get_eq
    (seqDepth_le_of_all [X] [.neg L] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdL (Nat.le_succ 1)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  have h3 := pushNegR h2.builder h2.idx X [] [.neg L] h2.get_eq
    (seqDepth_le_of_all [] [.neg X, .neg L] 2 (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.le_trans hdL (Nat.le_succ 1)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  refine
    { builder := h3.builder
      idx := h3.idx
      mono := monoExt_trans hbr.mono (monoExt_trans h1.mono (monoExt_trans h2.mono h3.mono))
      idx_eq := by rw [h3.idx_eq, h2.len_eq, h1.len_eq, hbr.len_eq]; omega
      get_eq := h3.get_eq
      len_eq := by rw [h3.len_eq, h2.len_eq, h1.len_eq, hbr.len_eq]; omega }

private def derivePrefixOrRSub {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (fs : List (Fin m)) (Δ : List (AC02Formula m))
    (hnxΔ : Δ.all AC02Formula.hasNoXor = true) (hdΔ : ∀ φ ∈ Δ, φ.depth ≤ 2)
    (hsz : fs.length + AC02Formula.size.sumSize Δ + 8 ≤ maxSz) :
    ∀ (k : Nat) (rem : List (Fin m)),
      (∀ t (ht : t < rem.length),
        (fs.map AC02Formula.var).getD (k + t) (.const false) = .var (rem[t]'ht)) →
      k + rem.length ≤ fs.length →
      BrRes b (rem.map fun v => ⟨[.var v], .orList (fs.map AC02Formula.var) :: Δ⟩) (3 * rem.length)
  | _, [], _, _ =>
    { builder := b
      idxs := []
      mono := fun _ _ h => h
      len_idxs := rfl
      get_all := fun _ h => by simp at h
      len_eq := rfl }
  | k, v :: vs, hmatch, hlen => by
    let F := AC02Formula.orList (fs.map AC02Formula.var)
    let V := AC02Formula.var v
    have hnxF : F.hasNoXor = true := by change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
    have hdF : F.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
    have hsF : F.size = 1 + fs.length := by
      change 1 + AC02Formula.size.sumSize _ = 1 + fs.length; rw [sumSize_varMap]
    have hget : (fs.map AC02Formula.var).getD k (.const false) = V := by
      have hm := hmatch 0 (by simp)
      rwa [Nat.add_zero] at hm
    have h1 := pushSt b (.ax V) rfl
      (seqDepth_le_of_all [V] [V] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, V]
          omega)
    have h2 := pushOrR h1.builder h1.idx k (fs.map AC02Formula.var) [V] []
      (by rw [List.length_map]; simp only [List.length_cons] at hlen; omega)
      (all_hasNoXor_of_varMap _) (by rw [hget]; exact h1.get_eq)
      (seqDepth_le_of_all [V] [F] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdF (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, V]
        rw [sumSize_varMap]
        omega)
    have h3 := pushStruct h2.builder h2.idx [V] [F] [V] (F :: Δ) h2.get_eq
      (fun x hx => hx) (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
      rfl (by simp [hnxF, hnxΔ])
      (seqDepth_le_of_all [V] (F :: Δ) 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hrest
          · exact Nat.le_trans hdF (Nat.le_succ 1)
          · exact hdΔ φ hrest))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, V]; omega)
    have hrec := derivePrefixOrRSub h3.builder fs Δ hnxΔ hdΔ hsz (k + 1) vs
      (fun t ht => by
        have hm := hmatch (t + 1) (by simp only [List.length_cons]; omega)
        have hidx : k + (t + 1) = k + 1 + t := by omega
        rw [hidx] at hm
        exact hm)
      (by simp only [List.length_cons] at hlen; omega)
    refine
      { builder := hrec.builder
        idxs := h3.idx :: hrec.idxs
        mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono hrec.mono))
        len_idxs := by simp [hrec.len_idxs]
        get_all := fun q hq => by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqrest
          · exact hrec.mono _ _ h3.get_eq
          · exact hrec.get_all q hqrest
        len_eq := by rw [hrec.len_eq, h3.len_eq, h2.len_eq, h1.len_eq, List.length_cons, Nat.mul_succ]
                     omega }

private theorem varMap_getD_prefix {m : Nat} (ps xs : List (Fin m)) (t : Nat)
    (ht : t < ps.length) :
    ((ps ++ xs).map AC02Formula.var).getD t (.const false) = .var (ps[t]'ht) := by
  dsimp only [List.getD]
  rw [List.getElem?_map, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  rfl

private theorem clauseToAC02_pos_map {m : Nat} (vs : List (Fin m)) :
    clauseToAC02 (vs.map fun v => ⟨v, true⟩) = .orList (vs.map AC02Formula.var) := by
  dsimp only [clauseToAC02]
  congr 1
  rw [List.map_map]
  rfl

private def deriveTotalitySplit {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (ps : List (Fin m)) (x : Fin m)
    (htot : (ps ++ [x]).map (fun v => ⟨v, true⟩) ∈ cnf) (hsz : 3 * ps.length + 14 ≤ maxSz) :
    StRes b ⟨[], [.var x, .orList (ps.map AC02Formula.var)]⟩ (3 * ps.length + 7) := by
  let L := AC02Formula.orList (ps.map AC02Formula.var)
  let X := AC02Formula.var x
  let full := (ps ++ [x]).map AC02Formula.var
  let F := AC02Formula.orList full
  have hnxL : L.hasNoXor = true := by change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
  have hdL : L.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
  have hsL : L.size = 1 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 1 + ps.length; rw [sumSize_varMap]
  have hsF : F.size = 2 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 2 + ps.length
    rw [sumSize_varMap, List.length_append, List.length_singleton]
    omega
  have hsFull : AC02Formula.size.sumSize full = 1 + ps.length := by
    dsimp only [full]
    rw [sumSize_varMap, List.length_append, List.length_singleton]
    omega
  have hnxF : F.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
  have hdF : F.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
  have hLbr := derivePrefixOrRSub b ps [X] (by simp [X, AC02Formula.hasNoXor])
    (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size, X]; omega) 0 ps
    (fun t ht => by
      rw [Nat.zero_add]
      dsimp only [List.getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem ht]
      rfl)
    (by omega)
  have hLlen : hLbr.idxs.length = ps.length := by simpa using hLbr.len_idxs
  have hLbr_vars : ∀ q ∈ hLbr.idxs.zip (ps.map AC02Formula.var),
      ac0FregeGet (ac0FregeRun [] hLbr.builder.steps) q.1 = some ⟨[q.2], [L, X]⟩ :=
    zip_br_map_eq hLbr.idxs ps (ac0FregeRun [] hLbr.builder.steps)
      (fun φ => ⟨[φ], [L, X]⟩) hLlen hLbr.get_all
  have hx1 := pushSt hLbr.builder (.ax X) rfl
    (seqDepth_le_of_all [X] [X] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]
        omega)
  have hx2 := pushStruct hx1.builder hx1.idx [X] [X] [X] [L, X] hx1.get_eq (fun a ha => ha)
    (fun a ha => by
      rcases List.mem_singleton.mp ha with rfl
      exact List.mem_cons_of_mem L List.mem_cons_self)
    (by simp [X, AC02Formula.hasNoXor]) (by simp [X, hnxL, AC02Formula.hasNoXor])
    (seqDepth_le_of_all [X] [L, X] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.le_trans hdL (Nat.le_succ 1)
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  have hzip : (hLbr.idxs ++ [hx2.idx]).zip full =
      (hLbr.idxs.zip (ps.map AC02Formula.var)) ++ [(hx2.idx, X)] := by
    dsimp only [full]
    rw [List.map_append, List.map_singleton]
    exact List.zip_append (by rw [hLlen, List.length_map])
  have hor := pushOrL hx2.builder (hLbr.idxs ++ [hx2.idx]) full [] [L, X]
    (by rw [List.length_append, List.length_singleton, hLlen]; simp [full])
    rfl (by simp [hnxL, X, AC02Formula.hasNoXor])
    (fun q hq => by
      rw [hzip, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq1 | rfl
      · exact hx2.mono _ _ (hx1.mono _ _ (hLbr_vars q hq1))
      · exact hx2.get_eq)
    (seqDepth_le_of_all [F] [L, X] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdF (Nat.le_succ 1))
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.le_trans hdL (Nat.le_succ 1)
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2))
    (by change F.size + 0 + (L.size + (X.size + 0)) + 1 ≤ maxSz
        have hXsz : X.size = 1 := rfl
        omega)
  have hhy_c : clauseToAC02 ((ps ++ [x]).map fun v => ⟨v, true⟩) = F :=
    clauseToAC02_pos_map (ps ++ [x])
  have hhy := pushSt hor.builder (.hyp ((ps ++ [x]).map (fun v => ⟨v, true⟩))) (decide_eq_true htot)
    (by dsimp only [AC0FregeStep.sequent]
        rw [hhy_c]
        exact seqDepth_le_of_all [] [F] 2 (fun _ h => by cases h) (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdF (Nat.le_succ 1)))
    (by dsimp only [AC0FregeStep.sequent]
        rw [hhy_c]
        change 0 + (F.size + 0) + 1 ≤ maxSz
        omega)
  have hhy_eq : ac0FregeGet (ac0FregeRun [] hhy.builder.steps) hhy.idx = some ⟨[], [F]⟩ := by
    have h := hhy.get_eq
    dsimp only [AC0FregeStep.sequent] at h
    simpa only [hhy_c] using h
  have hhyw := pushStruct hhy.builder hhy.idx [] [F] [] [F, L, X] hhy_eq (fun _ h => by cases h)
    (fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact List.mem_cons_self)
    rfl (by simp [hnxF, hnxL, X, AC02Formula.hasNoXor])
    (seqDepth_le_of_all [] [F, L, X] 2 (fun _ h => by cases h) (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.le_trans hdF (Nat.le_succ 1)
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.le_trans hdL (Nat.le_succ 1)
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  have hor_m : ac0FregeGet (ac0FregeRun [] hhyw.builder.steps) hor.idx = some ⟨[F], [L, X]⟩ :=
    hhyw.mono _ _ (hhy.mono _ _ hor.get_eq)
  have hcut := pushCut hhyw.builder hhyw.idx hor.idx F [] [L, X] hhyw.get_eq hor_m
    (seqDepth_le_of_all [] [L, X] 2 (fun _ h => by cases h) (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.le_trans hdL (Nat.le_succ 1)
      rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  have hswap := pushStruct hcut.builder hcut.idx [] [L, X] [] [X, L] hcut.get_eq (fun _ h => by cases h)
    (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | h1'
      · exact List.mem_cons_of_mem X List.mem_cons_self
      · rcases List.mem_singleton.mp h1' with rfl; exact List.mem_cons_self)
    rfl (by simp [hnxL, X, AC02Formula.hasNoXor])
    (seqDepth_le_of_all [] [X, L] 2 (fun _ h => by cases h) (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h1' with rfl; exact Nat.le_trans hdL (Nat.le_succ 1)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  refine
    { builder := hswap.builder
      idx := hswap.idx
      mono := monoExt_trans hLbr.mono (monoExt_trans hx1.mono (monoExt_trans hx2.mono
        (monoExt_trans hor.mono (monoExt_trans hhy.mono (monoExt_trans hhyw.mono
          (monoExt_trans hcut.mono hswap.mono))))))
      idx_eq := by
        rw [hswap.idx_eq, hcut.len_eq, hhyw.len_eq, hhy.len_eq, hor.len_eq, hx2.len_eq,
          hx1.len_eq, hLbr.len_eq]
        omega
      get_eq := hswap.get_eq
      len_eq := by
        rw [hswap.len_eq, hcut.len_eq, hhyw.len_eq, hhy.len_eq, hor.len_eq, hx2.len_eq,
          hx1.len_eq, hLbr.len_eq]
        omega }

private def deriveBaseParityCore {m : Nat} (cnf : CNF m) (x : Fin m) :
    (s0 s1 : Bool) → xor s0 s1 = true →
    { p : AC0FregeBuilder cnf 2 40 × Nat //
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [if s0 then .var x else .neg (.var x),
                   if s1 then .orList [.var x] else .neg (.orList [.var x])]⟩ ∧
      p.1.steps.length ≤ 4 }
  | false, false, hpar => False.elim (by cases hpar)
  | true, true, hpar => False.elim (by cases hpar)
  | false, true, _ =>
    let X : AC02Formula m := .var x
    let P : AC02Formula m := .orList [X]
    let b0 := AC0FregeBuilder.empty cnf 2 40
    let h1 := pushSt b0 (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, X,
          AC02Formula.size]
        omega)
    let h2 := pushOrR h1.builder h1.idx 0 [X] [X] [] (by simp)
      (by simp [X, AC02Formula.hasNoXor]) h1.get_eq
      (seqDepth_le_of_all [X] [P] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          dsimp only [P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, P, X, AC02Formula.size]
        omega)
    let h3 := pushNegR h2.builder h2.idx X [] [P] h2.get_eq
      (seqDepth_le_of_all [] [.neg X, P] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_singleton.mp h1' with rfl
          dsimp only [P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, P, X, AC02Formula.size]
        omega)
    ⟨(h3.builder, h3.idx), h3.get_eq, by
      rw [h3.len_eq, h2.len_eq, h1.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩
  | true, false, _ =>
    let X : AC02Formula m := .var x
    let P : AC02Formula m := .orList [X]
    let b0 := AC0FregeBuilder.empty cnf 2 40
    let h1 := pushSt b0 (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, X,
          AC02Formula.size]
        omega)
    let h2 := pushOrL h1.builder [h1.idx] [X] [] [X] rfl rfl
      (by simp [X, AC02Formula.hasNoXor])
      (fun q hq => by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
        subst hq
        exact h1.get_eq)
      (seqDepth_le_of_all [P] [X] 2
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          dsimp only [P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, P, X, AC02Formula.size]
        omega)
    let h3 := pushNegR h2.builder h2.idx P [] [X] h2.get_eq
      (seqDepth_le_of_all [] [.neg P, X] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · dsimp only [P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega
        · rcases List.mem_singleton.mp h1' with rfl
          exact Nat.zero_le 2))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, P, X, AC02Formula.size]
        omega)
    let h4 := pushStruct h3.builder h3.idx [] [.neg P, X] [] [X, .neg P] h3.get_eq
      (fun _ h => by cases h)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h1'
        · exact List.mem_cons_of_mem X List.mem_cons_self
        · rcases List.mem_singleton.mp h1' with rfl
          exact List.mem_cons_self)
      rfl (by simp [X, P, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
      (seqDepth_le_of_all [] [X, .neg P] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_singleton.mp h1' with rfl
          dsimp only [P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, P, X, AC02Formula.size]
        omega)
    ⟨(h4.builder, h4.idx), h4.get_eq, by
      rw [h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]⟩

private def deriveBaseParityClause {m : Nat} (cnf : CNF m) (x : Fin m)
    (s0 s1 : Bool) (hpar : xor s0 s1 = true) :
    { πc : AC0FregeDerivation cnf 2
        ⟨[], [.orList [if s0 then .var x else .neg (.var x),
                       if s1 then .orList [.var x] else .neg (.orList [.var x])]]⟩ //
      πc.symbolSize ≤ 450 } := by
  let X := AC02Formula.var x
  let P := AC02Formula.orList [X]
  let A0 := if s0 then X else .neg X
  let A1 := if s1 then P else .neg P
  have hL := deriveBaseParityCore cnf x s0 s1 hpar
  have hnxA0 : A0.hasNoXor = true := by
    cases s0
    · rfl
    · rfl
  have hnxA1 : A1.hasNoXor = true := by
    cases s1
    · rfl
    · rfl
  have hnxA : ([A0, A1] : List (AC02Formula m)).all AC02Formula.hasNoXor = true := by
    simp only [List.all_cons, List.all_nil, hnxA0, hnxA1, Bool.and_self]
  have hdA0 : A0.depth ≤ 1 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.depth]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.depth]
      omega
  have hdA1 : A1.depth ≤ 1 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, P, X, AC02Formula.depth,
        AC02Formula.depth.maxDepth]
      omega
    · simp only [A1, ↓reduceIte, P, X, AC02Formula.depth, AC02Formula.depth.maxDepth]
      omega
  have hdA : ∀ φ ∈ ([A0, A1] : List (AC02Formula m)), φ.depth ≤ 1 := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | h1'
    · exact hdA0
    · rcases List.mem_singleton.mp h1' with rfl
      exact hdA1
  have hsA0 : A0.size ≤ 2 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.size]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.size]
      omega
  have hsA1 : A1.size ≤ 3 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, P, X, AC02Formula.size,
        AC02Formula.size.sumSize]
      omega
    · simp only [A1, ↓reduceIte, P, X, AC02Formula.size, AC02Formula.size.sumSize]
      omega
  have hszA : 3 * AC02Formula.size.sumSize ([A0, A1] : List (AC02Formula m)) + 6 ≤ 40 := by
    dsimp only [AC02Formula.size.sumSize]
    omega
  exact packOrFinish hL.1.1 hL.1.2 [A0, A1] hL.2.1 hnxA hdA hszA (by
    have h4 := hL.2.2
    simp only [List.length_cons, List.length_nil]
    omega)

private def deriveStepParityCore {m : Nat} (cnf : CNF m) (ps : List (Fin m)) (x : Fin m)
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf) :
    (s0 s1 s2 : Bool) → xor s0 (xor s1 s2) = false →
    { p : AC0FregeBuilder cnf 2 (12 * ps.length + 40) × Nat //
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [if s0 then .var x else .neg (.var x),
                   if s1 then .orList (ps.map AC02Formula.var)
                     else .neg (.orList (ps.map AC02Formula.var)),
                   if s2 then .orList ((ps ++ [x]).map AC02Formula.var)
                     else .neg (.orList ((ps ++ [x]).map AC02Formula.var))]⟩ ∧
      p.1.steps.length ≤ 10 * ps.length + 10 }
  | false, false, true, hpar => False.elim (by cases hpar)
  | false, true, false, hpar => False.elim (by cases hpar)
  | true, false, false, hpar => False.elim (by cases hpar)
  | true, true, true, hpar => False.elim (by cases hpar)
  | false, false, false, _ =>
    let X := AC02Formula.var x
    let P := AC02Formula.orList (ps.map AC02Formula.var)
    let Q := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
    let maxSz := 12 * ps.length + 40
    let b0 := AC0FregeBuilder.empty cnf 2 maxSz
    have hnxP : P.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hnxQ : Q.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hdP : P.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hdQ : Q.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hsumP : AC02Formula.size.sumSize (ps.map AC02Formula.var) = ps.length := sumSize_varMap ps
    have hsumQ : AC02Formula.size.sumSize ((ps ++ [x]).map AC02Formula.var) = ps.length + 1 := by
      rw [sumSize_varMap, List.length_append, List.length_singleton]
    let hneg := derivePrefixNegOr b0 ps x hpairs (by omega)
    let hw := pushStruct hneg.builder hneg.idx [] [.neg X, .neg P] [] [.neg X, .neg P, .neg Q]
      hneg.get_eq (fun _ h => by cases h)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp h1' with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP, hnxQ])
      (seqDepth_le_of_all [] [.neg X, .neg P, .neg Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl
            exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, P, Q]
        rw [hsumP, hsumQ]
        omega)
    ⟨(hw.builder, hw.idx), hw.get_eq, by
      rw [hw.len_eq, hneg.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩
  | false, true, true, _ =>
    let X := AC02Formula.var x
    let P := AC02Formula.orList (ps.map AC02Formula.var)
    let Q := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
    let maxSz := 12 * ps.length + 40
    let b0 := AC0FregeBuilder.empty cnf 2 maxSz
    have hnxP : P.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hnxQ : Q.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hdP : P.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hdQ : Q.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hsumP : AC02Formula.size.sumSize (ps.map AC02Formula.var) = ps.length := sumSize_varMap ps
    have hsumQ : AC02Formula.size.sumSize ((ps ++ [x]).map AC02Formula.var) = ps.length + 1 := by
      rw [sumSize_varMap, List.length_append, List.length_singleton]
    let hx1 := pushSt b0 (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz, X,
          AC02Formula.size]
        omega)
    have hgetx : ((ps ++ [x]).map AC02Formula.var).getD ps.length (.const false) = X := by
      dsimp only [List.getD]
      rw [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
      rfl
    let hx2 := pushOrR hx1.builder hx1.idx ps.length ((ps ++ [x]).map AC02Formula.var) [X] []
      (by rw [List.length_map, List.length_append, List.length_singleton]; omega)
      (all_hasNoXor_of_varMap _) (by rw [hgetx]; exact hx1.get_eq)
      (seqDepth_le_of_all [X] [Q] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz, X, AC02Formula.size, Q]
        rw [hsumQ]
        omega)
    let hx3 := pushNegR hx2.builder hx2.idx X [] [Q] hx2.get_eq
      (seqDepth_le_of_all [] [.neg X, Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_singleton.mp h1' with rfl
          exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, Q]
        rw [hsumQ]
        omega)
    let hw := pushStruct hx3.builder hx3.idx [] [.neg X, Q] [] [.neg X, P, Q] hx3.get_eq
      (fun _ h => by cases h)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp h1' with rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP, hnxQ])
      (seqDepth_le_of_all [] [.neg X, P, Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl
            exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, P, Q]
        rw [hsumP, hsumQ]
        omega)
    ⟨(hw.builder, hw.idx), hw.get_eq, by
      rw [hw.len_eq, hx3.len_eq, hx2.len_eq, hx1.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩
  | true, false, true, _ =>
    let X := AC02Formula.var x
    let P := AC02Formula.orList (ps.map AC02Formula.var)
    let Q := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
    let maxSz := 12 * ps.length + 40
    let b0 := AC0FregeBuilder.empty cnf 2 maxSz
    have hnxP : P.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hnxQ : Q.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hdP : P.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hdQ : Q.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hsumP : AC02Formula.size.sumSize (ps.map AC02Formula.var) = ps.length := sumSize_varMap ps
    have hsumQ : AC02Formula.size.sumSize ((ps ++ [x]).map AC02Formula.var) = ps.length + 1 := by
      rw [sumSize_varMap, List.length_append, List.length_singleton]
    let hbr := derivePrefixOrRSub b0 (ps ++ [x]) [] rfl (fun _ h => by cases h)
      (by
        dsimp only [AC02Formula.size.sumSize, maxSz]
        rw [List.length_append, List.length_singleton]
        omega)
      0 ps (fun t ht => by rw [Nat.zero_add]; exact varMap_getD_prefix ps [x] t ht)
      (by rw [List.length_append, List.length_singleton]; omega)
    have hbr_len : hbr.idxs.length = ps.length := by simpa using hbr.len_idxs
    have hbr_vars : ∀ q ∈ hbr.idxs.zip (ps.map AC02Formula.var),
        ac0FregeGet (ac0FregeRun [] hbr.builder.steps) q.1 = some ⟨[q.2], [Q]⟩ :=
      zip_br_map_eq hbr.idxs ps (ac0FregeRun [] hbr.builder.steps)
        (fun φ => ⟨[φ], [Q]⟩) hbr_len hbr.get_all
    let h1 := pushOrL hbr.builder hbr.idxs (ps.map AC02Formula.var) [] [Q]
      (by rw [hbr_len, List.length_map]) rfl (by simp [hnxQ]) hbr_vars
      (seqDepth_le_of_all [P] [Q] 2
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          exact Nat.le_trans hdP (Nat.le_succ 1))
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, P, Q]
        rw [hsumP, hsumQ]
        omega)
    let h2 := pushNegR h1.builder h1.idx P [] [Q] h1.get_eq
      (seqDepth_le_of_all [] [.neg P, Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.le_trans hdP (Nat.le_succ 1)
        · rcases List.mem_singleton.mp h1' with rfl
          exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, P, Q]
        rw [hsumP, hsumQ]
        omega)
    let hw := pushStruct h2.builder h2.idx [] [.neg P, Q] [] [X, .neg P, Q] h2.get_eq
      (fun _ h => by cases h) (fun u hu => List.mem_cons_of_mem X hu)
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP, hnxQ])
      (seqDepth_le_of_all [] [X, .neg P, Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl
            exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, P, Q]
        rw [hsumP, hsumQ]
        omega)
    ⟨(hw.builder, hw.idx), hw.get_eq, by
      rw [hw.len_eq, h2.len_eq, h1.len_eq, hbr.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩
  | true, true, false, _ =>
    let X := AC02Formula.var x
    let P := AC02Formula.orList (ps.map AC02Formula.var)
    let Q := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
    let maxSz := 12 * ps.length + 40
    let b0 := AC0FregeBuilder.empty cnf 2 maxSz
    have hnxP : P.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hnxQ : Q.hasNoXor = true := by
      change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    have hdP : P.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hdQ : Q.depth ≤ 1 := by
      change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    have hsumP : AC02Formula.size.sumSize (ps.map AC02Formula.var) = ps.length := sumSize_varMap ps
    have hsumQ : AC02Formula.size.sumSize ((ps ++ [x]).map AC02Formula.var) = ps.length + 1 := by
      rw [sumSize_varMap, List.length_append, List.length_singleton]
    let hPbr := derivePrefixOrRSub b0 ps [X] (by simp [X, AC02Formula.hasNoXor])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (by
        dsimp only [AC02Formula.size.sumSize, maxSz, X, AC02Formula.size]
        omega)
      0 ps
      (fun t ht => by
        rw [Nat.zero_add]
        dsimp only [List.getD]
        rw [List.getElem?_map, List.getElem?_eq_getElem ht]
        rfl)
      (by omega)
    have hPlen : hPbr.idxs.length = ps.length := by simpa using hPbr.len_idxs
    have hPbr_vars : ∀ q ∈ hPbr.idxs.zip (ps.map AC02Formula.var),
        ac0FregeGet (ac0FregeRun [] hPbr.builder.steps) q.1 = some ⟨[q.2], [P, X]⟩ :=
      zip_br_map_eq hPbr.idxs ps (ac0FregeRun [] hPbr.builder.steps)
        (fun φ => ⟨[φ], [P, X]⟩) hPlen hPbr.get_all
    let hx1 := pushSt hPbr.builder (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz, X,
          AC02Formula.size]
        omega)
    let hx2 := pushStruct hx1.builder hx1.idx [X] [X] [X] [P, X] hx1.get_eq
      (fun a ha => ha)
      (fun a ha => by
        rcases List.mem_singleton.mp ha with rfl
        exact List.mem_cons_of_mem P List.mem_cons_self)
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP])
      (seqDepth_le_of_all [X] [P, X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz, X, AC02Formula.size, P]
        rw [hsumP]
        omega)
    have hzip : (hPbr.idxs ++ [hx2.idx]).zip ((ps ++ [x]).map AC02Formula.var) =
        (hPbr.idxs.zip (ps.map AC02Formula.var)) ++ [(hx2.idx, X)] := by
      rw [List.map_append, List.map_singleton]
      exact List.zip_append (by rw [hPlen, List.length_map])
    let hor := pushOrL hx2.builder (hPbr.idxs ++ [hx2.idx]) ((ps ++ [x]).map AC02Formula.var)
      [] [P, X]
      (by rw [List.length_append, List.length_singleton, hPlen]; simp)
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP])
      (fun q hq => by
        rw [hzip, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq1 | rfl
        · exact hx2.mono _ _ (hx1.mono _ _ (hPbr_vars q hq1))
        · exact hx2.get_eq)
      (seqDepth_le_of_all [Q] [P, X] 2
        (fun φ hφ => by
          rcases List.mem_singleton.mp hφ with rfl
          exact Nat.le_trans hdQ (Nat.le_succ 1))
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz, X, AC02Formula.size, P, Q]
        rw [hsumP, hsumQ]
        omega)
    let hnegQ := pushNegR hor.builder hor.idx Q [] [P, X] hor.get_eq
      (seqDepth_le_of_all [] [.neg Q, P, X] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.le_trans hdQ (Nat.le_succ 1)
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, P, Q]
        rw [hsumP, hsumQ]
        omega)
    let hw := pushStruct hnegQ.builder hnegQ.idx [] [.neg Q, P, X] [] [X, P, .neg Q]
      hnegQ.get_eq (fun _ h => by cases h)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_singleton.mp h2' with rfl; exact List.mem_cons_self)
      rfl (by simp [X, AC02Formula.hasNoXor, hnxP, hnxQ])
      (seqDepth_le_of_all [] [X, P, .neg Q] 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact Nat.zero_le 2
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact Nat.le_trans hdP (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl
            exact Nat.le_trans hdQ (Nat.le_succ 1)))
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz, X, P, Q]
        rw [hsumP, hsumQ]
        omega)
    ⟨(hw.builder, hw.idx), hw.get_eq, by
      rw [hw.len_eq, hnegQ.len_eq, hor.len_eq, hx2.len_eq, hx1.len_eq, hPbr.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩

private def deriveStepParityClause {m : Nat} (cnf : CNF m) (ps : List (Fin m)) (x : Fin m)
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf)
    (s0 s1 s2 : Bool) (hpar : xor s0 (xor s1 s2) = false) :
    { πc : AC0FregeDerivation cnf 2
        ⟨[], [.orList [if s0 then .var x else .neg (.var x),
                       if s1 then .orList (ps.map AC02Formula.var)
                         else .neg (.orList (ps.map AC02Formula.var)),
                       if s2 then .orList ((ps ++ [x]).map AC02Formula.var)
                         else .neg (.orList ((ps ++ [x]).map AC02Formula.var))]]⟩ //
      πc.symbolSize ≤ (15 * ps.length + 30) * (12 * ps.length + 40) + 1 } := by
  let X := AC02Formula.var x
  let P := AC02Formula.orList (ps.map AC02Formula.var)
  let Q := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
  let A0 := if s0 then X else .neg X
  let A1 := if s1 then P else .neg P
  let A2 := if s2 then Q else .neg Q
  let maxSz := 12 * ps.length + 40
  have hnxP : P.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true
    exact allNoXor_varMap _
  have hnxQ : Q.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true
    exact allNoXor_varMap _
  have hdP : P.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1
    rw [maxDepth_varMap]
  have hdQ : Q.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1
    rw [maxDepth_varMap]
  have hsX : X.size = 1 := rfl
  have hsP : P.size = 1 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 1 + ps.length
    rw [sumSize_varMap]
  have hsQ : Q.size = 2 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 2 + ps.length
    rw [sumSize_varMap, List.length_append, List.length_singleton]
    omega
  have hnxA0 : A0.hasNoXor = true := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.hasNoXor]
    · simp only [A0, ↓reduceIte, X, AC02Formula.hasNoXor]
  have hnxA1 : A1.hasNoXor = true := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.hasNoXor, hnxP]
    · simp only [A1, ↓reduceIte, hnxP]
  have hnxA2 : A2.hasNoXor = true := by
    cases s2
    · simp only [A2, Bool.false_eq_true, ↓reduceIte, AC02Formula.hasNoXor, hnxQ]
    · simp only [A2, ↓reduceIte, hnxQ]
  have hnxA : ([A0, A1, A2] : List (AC02Formula m)).all AC02Formula.hasNoXor = true := by
    simp only [List.all_cons, List.all_nil, hnxA0, hnxA1, hnxA2, Bool.and_self]
  have hdA0 : A0.depth ≤ 1 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.depth]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.depth]
      omega
  have hdA1 : A1.depth ≤ 1 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.depth, hdP]
    · simp only [A1, ↓reduceIte, hdP]
  have hdA2 : A2.depth ≤ 1 := by
    cases s2
    · simp only [A2, Bool.false_eq_true, ↓reduceIte, AC02Formula.depth, hdQ]
    · simp only [A2, ↓reduceIte, hdQ]
  have hdA : ∀ φ ∈ ([A0, A1, A2] : List (AC02Formula m)), φ.depth ≤ 1 := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | h1'
    · exact hdA0
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · exact hdA1
      · rcases List.mem_singleton.mp h2' with rfl
        exact hdA2
  have hsA0 : A0.size ≤ 2 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.size]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.size]
      omega
  have hsA1 : A1.size ≤ ps.length + 2 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.size, hsP]
      omega
    · simp only [A1, ↓reduceIte, hsP]
      omega
  have hsA2 : A2.size ≤ ps.length + 3 := by
    cases s2
    · simp only [A2, Bool.false_eq_true, ↓reduceIte, AC02Formula.size, hsQ]
      omega
    · simp only [A2, ↓reduceIte, hsQ]
      omega
  have hszA : 3 * AC02Formula.size.sumSize ([A0, A1, A2] : List (AC02Formula m)) + 6 ≤ maxSz := by
    dsimp only [AC02Formula.size.sumSize, maxSz]
    omega
  have hL := deriveStepParityCore cnf ps x hpairs s0 s1 s2 hpar
  exact packOrFinish hL.1.1 hL.1.2 [A0, A1, A2] hL.2.1 hnxA hdA hszA (by
    have h10 := hL.2.2
    have hlen : hL.1.1.steps.length + 1 + 2 * ([A0, A1, A2] : List (AC02Formula m)).length ≤
        15 * ps.length + 30 := by
      simp only [List.length_cons, List.length_nil]
      omega
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right maxSz hlen) 1) (Nat.le_refl _))

private def deriveEndParityCore {m : Nat} (cnf : CNF m) (ps : List (Fin m)) (x : Fin m)
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf)
    (htot : (ps ++ [x]).map (fun v => ⟨v, true⟩) ∈ cnf) :
    (s0 s1 : Bool) → xor s0 s1 = false →
    { p : AC0FregeBuilder cnf 2 (12 * ps.length + 40) × Nat //
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [if s0 then .var x else .neg (.var x),
                   if s1 then .orList (ps.map AC02Formula.var)
                     else .neg (.orList (ps.map AC02Formula.var))]⟩ ∧
      p.1.steps.length ≤ 10 * ps.length + 10 }
  | false, true, hpar => False.elim (by cases hpar)
  | true, false, hpar => False.elim (by cases hpar)
  | false, false, _ =>
    let b0 := AC0FregeBuilder.empty cnf 2 (12 * ps.length + 40)
    let hneg := derivePrefixNegOr b0 ps x hpairs (by omega)
    ⟨(hneg.builder, hneg.idx), hneg.get_eq, by
      rw [hneg.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩
  | true, true, _ =>
    let b0 := AC0FregeBuilder.empty cnf 2 (12 * ps.length + 40)
    let htot' := deriveTotalitySplit b0 ps x htot (by omega)
    ⟨(htot'.builder, htot'.idx), htot'.get_eq, by
      rw [htot'.len_eq]
      dsimp only [b0, AC0FregeBuilder.empty]
      rw [List.length_nil]
      omega⟩

private def deriveEndParityClause {m : Nat} (cnf : CNF m) (ps : List (Fin m)) (x : Fin m)
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf)
    (htot : (ps ++ [x]).map (fun v => ⟨v, true⟩) ∈ cnf)
    (s0 s1 : Bool) (hpar : xor s0 s1 = false) :
    { πc : AC0FregeDerivation cnf 2
        ⟨[], [.orList [if s0 then .var x else .neg (.var x),
                       if s1 then .orList (ps.map AC02Formula.var)
                         else .neg (.orList (ps.map AC02Formula.var))]]⟩ //
      πc.symbolSize ≤ (15 * ps.length + 30) * (12 * ps.length + 40) + 1 } := by
  let X := AC02Formula.var x
  let P := AC02Formula.orList (ps.map AC02Formula.var)
  let A0 := if s0 then X else .neg X
  let A1 := if s1 then P else .neg P
  let maxSz := 12 * ps.length + 40
  have hnxP : P.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true
    exact allNoXor_varMap _
  have hdP : P.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1
    rw [maxDepth_varMap]
  have hsP : P.size = 1 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 1 + ps.length
    rw [sumSize_varMap]
  have hnxA0 : A0.hasNoXor = true := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.hasNoXor]
    · simp only [A0, ↓reduceIte, X, AC02Formula.hasNoXor]
  have hnxA1 : A1.hasNoXor = true := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.hasNoXor, hnxP]
    · simp only [A1, ↓reduceIte, hnxP]
  have hnxA : ([A0, A1] : List (AC02Formula m)).all AC02Formula.hasNoXor = true := by
    simp only [List.all_cons, List.all_nil, hnxA0, hnxA1, Bool.and_self]
  have hdA0 : A0.depth ≤ 1 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.depth]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.depth]
      omega
  have hdA1 : A1.depth ≤ 1 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.depth, hdP]
    · simp only [A1, ↓reduceIte, hdP]
  have hdA : ∀ φ ∈ ([A0, A1] : List (AC02Formula m)), φ.depth ≤ 1 := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | h1'
    · exact hdA0
    · rcases List.mem_singleton.mp h1' with rfl
      exact hdA1
  have hsA0 : A0.size ≤ 2 := by
    cases s0
    · simp only [A0, Bool.false_eq_true, ↓reduceIte, X, AC02Formula.size]
      omega
    · simp only [A0, ↓reduceIte, X, AC02Formula.size]
      omega
  have hsA1 : A1.size ≤ ps.length + 2 := by
    cases s1
    · simp only [A1, Bool.false_eq_true, ↓reduceIte, AC02Formula.size, hsP]
      omega
    · simp only [A1, ↓reduceIte, hsP]
      omega
  have hszA : 3 * AC02Formula.size.sumSize ([A0, A1] : List (AC02Formula m)) + 6 ≤ maxSz := by
    dsimp only [AC02Formula.size.sumSize, maxSz]
    omega
  have hL := deriveEndParityCore cnf ps x hpairs htot s0 s1 hpar
  exact packOrFinish hL.1.1 hL.1.2 [A0, A1] hL.2.1 hnxA hdA hszA (by
    have h10 := hL.2.2
    have hlen : hL.1.1.steps.length + 1 + 2 * ([A0, A1] : List (AC02Formula m)).length ≤
        15 * ps.length + 30 := by
      simp only [List.length_cons, List.length_nil]
      omega
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right maxSz hlen) 1) (Nat.le_refl _))

private theorem pigeonRowVars_take_get {n : Nat} (i : Fin (n + 1)) (k : Nat) (hk : k < n) :
    ((pigeonRowVars n i).take (k + 1)) =
      (pigeonRowVars n i).take k ++ [phpVar n i ⟨k, hk⟩] := by
  dsimp only [pigeonRowVars]
  rw [← List.map_take, ← List.map_take]
  have hlt : k < (List.finRange n).length := by rw [List.length_finRange]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp

private theorem holeColVars_take_get {n : Nat} (j : Fin n) (k : Nat) (hk : k < n + 1) :
    ((holeColVars n j).take (k + 1)) =
      (holeColVars n j).take k ++ [phpVar n ⟨k, hk⟩ j] := by
  dsimp only [holeColVars]
  rw [← List.map_take, ← List.map_take]
  have hlt : k < (List.finRange (n + 1)).length := by rw [List.length_finRange]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp

private theorem mem_pigeonRowVars_take_lt {n : Nat} (i : Fin (n + 1)) (k : Nat) (_hk : k ≤ n)
    {a : Fin ((n + 1) * n)} (ha : a ∈ (pigeonRowVars n i).take k) :
    ∃ r : Fin n, r.val < k ∧ a = phpVar n i r := by
  dsimp only [pigeonRowVars] at ha
  rw [← List.map_take] at ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.length_take, List.length_finRange] at hidx_lt
  have hidx_n : idx < n := by omega
  let tk := (List.finRange n).take k
  have hget : tk[idx] = ⟨idx, hidx_n⟩ := by simp [tk]
  exact ⟨⟨idx, hidx_n⟩, Nat.lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _), by rw [hget]⟩

private theorem mem_holeColVars_take_lt {n : Nat} (j : Fin n) (k : Nat) (_hk : k ≤ n + 1)
    {a : Fin ((n + 1) * n)} (ha : a ∈ (holeColVars n j).take k) :
    ∃ r : Fin (n + 1), r.val < k ∧ a = phpVar n r j := by
  dsimp only [holeColVars] at ha
  rw [← List.map_take] at ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.length_take, List.length_finRange] at hidx_lt
  have hidx_n : idx < n + 1 := by omega
  let tk := (List.finRange (n + 1)).take k
  have hget : tk[idx] = ⟨idx, hidx_n⟩ := by simp [tk]
  exact ⟨⟨idx, hidx_n⟩, Nat.lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _), by rw [hget]⟩

private theorem pigeonFuncClause_mem_fOnto {n : Nat} (i : Fin (n + 1)) (j₁ j₂ : Fin n)
    (hlt : j₁.val < j₂.val) :
    pigeonFuncClause n i j₁ j₂ ∈ fOntoPhpCNF n := by
  dsimp only [fOntoPhpCNF, pigeonFuncCNF]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, List.mem_map.mpr ⟨j₂, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩

private theorem phpInjectivityClause_mem_fOnto {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (hlt : i₁.val < i₂.val) :
    phpInjectivityClause n i₁ i₂ j ∈ fOntoPhpCNF n := by
  dsimp only [fOntoPhpCNF, phpCNF]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
  refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem phpTotalityClause_mem_fOnto {n : Nat} (i : Fin (n + 1)) :
    phpTotalityClause n i ∈ fOntoPhpCNF n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))

private theorem ontoHoleClause_mem_fOnto {n : Nat} (j : Fin n) :
    ontoHoleClause n j ∈ fOntoPhpCNF n :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private theorem pigeonRowVars_full_take {n : Nat} (i : Fin (n + 1)) :
    (pigeonRowVars n i).take n = pigeonRowVars n i :=
  List.take_of_length_le (by rw [pigeonRowVars_length])

private theorem holeColVars_full_take {n : Nat} (j : Fin n) :
    (holeColVars n j).take (n + 1) = holeColVars n j :=
  List.take_of_length_le (by rw [holeColVars_length])

private theorem mem_parity2_false {m : Nat} (e0 e1 : Fin m) (c : Clause m) :
    c ∈ parityClausesAux [e0, e1] false ↔
      c = [⟨e0, false⟩, ⟨e1, true⟩] ∨ c = [⟨e0, true⟩, ⟨e1, false⟩] := by
  dsimp only [parityClausesAux]
  simp

private theorem mem_parity2_true {m : Nat} (e0 e1 : Fin m) (c : Clause m) :
    c ∈ parityClausesAux [e0, e1] true ↔
      c = [⟨e0, false⟩, ⟨e1, false⟩] ∨ c = [⟨e0, true⟩, ⟨e1, true⟩] := by
  dsimp only [parityClausesAux]
  simp

private theorem mem_parity3_false {m : Nat} (e0 e1 e2 : Fin m) (c : Clause m) :
    c ∈ parityClausesAux [e0, e1, e2] false ↔
      c = [⟨e0, false⟩, ⟨e1, false⟩, ⟨e2, false⟩] ∨
      c = [⟨e0, false⟩, ⟨e1, true⟩, ⟨e2, true⟩] ∨
      c = [⟨e0, true⟩, ⟨e1, false⟩, ⟨e2, true⟩] ∨
      c = [⟨e0, true⟩, ⟨e1, true⟩, ⟨e2, false⟩] := by
  dsimp only [parityClausesAux]
  simp

private def castSubstDeriv {n B : Nat} {f₁ f₂ : AC02Formula ((n + 1) * n)} (hf : f₁ = f₂)
    (res : { πc : AC0FregeDerivation (fOntoPhpCNF n) 2 ⟨[], [f₁]⟩ // πc.symbolSize ≤ B }) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2 ⟨[], [f₂]⟩ // πc.symbolSize ≤ B } := by
  subst hf
  exact res

private def deriveBaseSubstClause {n B : Nat} (e0 e1 : Fin (bsNumE n)) (x : Fin ((n + 1) * n))
    (hs0 : benSassonSubst n e0 = .var x)
    (hs1 : benSassonSubst n e1 = .orList [.var x])
    (c : Clause (bsNumE n))
    (hc : c ∈ parityClausesAux [e0, e1] false)
    (hB450 : 450 ≤ B) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (benSassonSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ B } :=
  if h0 : c = [⟨e0, false⟩, ⟨e1, true⟩] then
    let res := deriveBaseParityClause (fOntoPhpCNF n) x false true rfl
    have heq : .orList [.neg (.var x), .orList [.var x]] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h0, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hB450⟩
  else if h1 : c = [⟨e0, true⟩, ⟨e1, false⟩] then
    let res := deriveBaseParityClause (fOntoPhpCNF n) x true false rfl
    have heq : .orList [.var x, .neg (.orList [.var x])] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h1, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hB450⟩
  else
    False.elim (by
      have hm := (mem_parity2_false e0 e1 c).mp hc
      rcases hm with rfl | rfl
      · exact h0 rfl
      · exact h1 rfl)

private def deriveStepSubstClause {n B : Nat} (e0 e1 e2 : Fin (bsNumE n))
    (ps : List (Fin ((n + 1) * n))) (x : Fin ((n + 1) * n))
    (hs0 : benSassonSubst n e0 = .var x)
    (hs1 : benSassonSubst n e1 = .orList (ps.map AC02Formula.var))
    (hs2 : benSassonSubst n e2 = .orList ((ps ++ [x]).map AC02Formula.var))
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ fOntoPhpCNF n)
    (c : Clause (bsNumE n))
    (hc : c ∈ parityClausesAux [e0, e1, e2] false)
    (hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (benSassonSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ B } :=
  if h0 : c = [⟨e0, false⟩, ⟨e1, false⟩, ⟨e2, false⟩] then
    let res := deriveStepParityClause (fOntoPhpCNF n) ps x hpairs false false false rfl
    have heq : .orList [.neg (.var x), .neg (.orList (ps.map AC02Formula.var)),
          .neg (.orList ((ps ++ [x]).map AC02Formula.var))] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h0, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1, hs2]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else if h1 : c = [⟨e0, false⟩, ⟨e1, true⟩, ⟨e2, true⟩] then
    let res := deriveStepParityClause (fOntoPhpCNF n) ps x hpairs false true true rfl
    have heq : .orList [.neg (.var x), .orList (ps.map AC02Formula.var),
          .orList ((ps ++ [x]).map AC02Formula.var)] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h1, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1, hs2]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else if h2 : c = [⟨e0, true⟩, ⟨e1, false⟩, ⟨e2, true⟩] then
    let res := deriveStepParityClause (fOntoPhpCNF n) ps x hpairs true false true rfl
    have heq : .orList [.var x, .neg (.orList (ps.map AC02Formula.var)),
          .orList ((ps ++ [x]).map AC02Formula.var)] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h2, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1, hs2]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else if h3 : c = [⟨e0, true⟩, ⟨e1, true⟩, ⟨e2, false⟩] then
    let res := deriveStepParityClause (fOntoPhpCNF n) ps x hpairs true true false rfl
    have heq : .orList [.var x, .orList (ps.map AC02Formula.var),
          .neg (.orList ((ps ++ [x]).map AC02Formula.var))] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h3, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1, hs2]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else
    False.elim (by
      have hm := (mem_parity3_false e0 e1 e2 c).mp hc
      rcases hm with rfl | rfl | rfl | rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl)

private def deriveEndSubstClause {n B : Nat} (e0 e1 : Fin (bsNumE n))
    (ps : List (Fin ((n + 1) * n))) (x : Fin ((n + 1) * n))
    (hs0 : benSassonSubst n e0 = .var x)
    (hs1 : benSassonSubst n e1 = .orList (ps.map AC02Formula.var))
    (hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ fOntoPhpCNF n)
    (htot : (ps ++ [x]).map (fun v => ⟨v, true⟩) ∈ fOntoPhpCNF n)
    (c : Clause (bsNumE n))
    (hc : c ∈ parityClausesAux [e0, e1] true)
    (hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (benSassonSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ B } :=
  if h0 : c = [⟨e0, false⟩, ⟨e1, false⟩] then
    let res := deriveEndParityClause (fOntoPhpCNF n) ps x hpairs htot false false rfl
    have heq : .orList [.neg (.var x), .neg (.orList (ps.map AC02Formula.var))] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h0, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0, hs1]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else if h1 : c = [⟨e0, true⟩, ⟨e1, true⟩] then
    let res := deriveEndParityClause (fOntoPhpCNF n) ps x hpairs htot true true rfl
    have heq : .orList [.var x, .orList (ps.map AC02Formula.var)] =
        substAC02 (benSassonSubst n) (clauseToAC02 c) := by
      rw [h1, substAC02_clauseToAC02]
      simp only [List.map_cons, List.map_nil, substLit, ↓reduceIte, hs0, hs1]
    castSubstDeriv heq ⟨res.1, Nat.le_trans res.2 hBps⟩
  else
    False.elim (by
      have hm := (mem_parity2_true e0 e1 c).mp hc
      rcases hm with rfl | rfl
      · exact h0 rfl
      · exact h1 rfl)

private def litEqB {m : Nat} (a b : Lit m) : Bool :=
  a.var == b.var && a.sign == b.sign

private theorem litEqB_eq_true_iff {m : Nat} (a b : Lit m) :
    litEqB a b = true ↔ a = b := by
  dsimp only [litEqB]
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  cases a; cases b
  simp

private def clauseEqB {m : Nat} : Clause m → Clause m → Bool
  | [], [] => true
  | a :: as, b :: bs => litEqB a b && clauseEqB as bs
  | _, _ => false

private theorem clauseEqB_eq_true_iff {m : Nat} :
    ∀ (c₁ c₂ : Clause m), clauseEqB c₁ c₂ = true ↔ c₁ = c₂
  | [], [] => by simp [clauseEqB]
  | [], _ :: _ => by simp [clauseEqB]
  | _ :: _, [] => by simp [clauseEqB]
  | a :: as, b :: bs => by
    dsimp only [clauseEqB]
    rw [Bool.and_eq_true, litEqB_eq_true_iff, clauseEqB_eq_true_iff as bs]
    simp

private def findTseitinVertex (n : Nat) (c : Clause (bsNumE n)) : Option (Fin (bsNumV n)) :=
  (List.finRange (bsNumV n)).find? fun w =>
    (parityClausesAux (incEdges (benSassonGraph n) w) (benSassonCharge n w)).any (clauseEqB c)

private theorem findTseitinVertex_spec {n : Nat} {c : Clause (bsNumE n)}
    (hc : c ∈ benSassonTseitin n) :
    ∃ w : Fin (bsNumV n), findTseitinVertex n c = some w ∧
      c ∈ parityClausesAux (incEdges (benSassonGraph n) w) (benSassonCharge n w) := by
  dsimp only [benSassonTseitin, tseitinCNF, benSassonGraph] at hc
  obtain ⟨w₀, hw₀, hcw₀⟩ := List.mem_flatMap.mp hc
  have hdec : (parityClausesAux (incEdges (benSassonGraph n) w₀) (benSassonCharge n w₀)).any
      (clauseEqB c) = true :=
    List.any_eq_true.mpr ⟨c, hcw₀, (clauseEqB_eq_true_iff c c).mpr rfl⟩
  have hne : findTseitinVertex n c ≠ none := by
    intro hnone
    dsimp only [findTseitinVertex] at hnone
    have hf := List.find?_eq_none.mp hnone w₀ hw₀
    rw [hdec] at hf
    exact hf rfl
  cases hf : findTseitinVertex n c with
  | none => exact False.elim (hne hf)
  | some w =>
    have hp := List.find?_some hf
    obtain ⟨c', hc', heqc⟩ := List.any_eq_true.mp hp
    have heq := (clauseEqB_eq_true_iff c c').mp heqc
    exact ⟨w, rfl, heq ▸ hc'⟩

private theorem div_lt_of_prod_lt {a b k : Nat} (hk : k < a * b) : k / b < a := by
  by_cases hb : b = 0
  · subst hb; simp at hk
  · cases Nat.lt_or_ge (k / b) a with
    | inl h => exact h
    | inr h =>
      exfalso
      have hmul : a * b ≤ (k / b) * b := Nat.mul_le_mul_right b h
      have hdm := Nat.div_add_mod k b
      have hm : k % b < b := Nat.mod_lt k (Nat.pos_of_ne_zero hb)
      rw [Nat.mul_comm] at hdm
      omega

private theorem mod_lt_of_prod_lt {a b k : Nat} (hk : k < a * b) : k % b < b := by
  by_cases hb : b = 0
  · subst hb; simp at hk
  · exact Nat.mod_lt k (Nat.pos_of_ne_zero hb)

/-- For every `n ≥ 2` and every clause `c ∈ benSassonTseitin n`, its substituted image
`substAC02 (benSassonSubst n) (clauseToAC02 c)` is derivable in pure `AC⁰`-Frege from
`fOntoPhpCNF n` at alternation depth `≤ 2` and symbol size `≤ (15(n+1)+30)(12(n+1)+40) + 1`. -/
def benSassonTseitin_hyps_derived (n : Nat) (hn : 2 ≤ n) :
    ∀ c ∈ benSassonTseitin n,
      { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
          ⟨[], [substAC02 (benSassonSubst n) (clauseToAC02 c)]⟩ //
        πc.symbolSize ≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1 } := by
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  have hB450 : 450 ≤ B := by
    dsimp only [B]
    have h1 : 60 ≤ 15 * (n + 1) + 30 := by omega
    have h2 : 60 ≤ 12 * (n + 1) + 40 := by omega
    have hm := Nat.mul_le_mul h1 h2
    omega
  intro c hc
  cases hw : findTseitinVertex n c with
  | none =>
    exact False.elim (by
      obtain ⟨w, hsome, _⟩ := findTseitinVertex_spec hc
      rw [hw] at hsome
      cases hsome)
  | some w =>
    have hcw : c ∈ parityClausesAux (incEdges (benSassonGraph n) w) (benSassonCharge n w) := by
      obtain ⟨w', hsome, hw'⟩ := findTseitinVertex_spec hc
      rw [hw] at hsome
      cases Option.some.inj hsome
      exact hw'
    exact if hwp : w.val < (n + 1) * n then
      let i : Fin (n + 1) := ⟨w.val / n, div_lt_of_prod_lt hwp⟩
      let j : Fin n := ⟨w.val % n, mod_lt_of_prod_lt hwp⟩
      have hweq : w = bsPVert n i j := by
        apply Fin.ext
        dsimp only [bsPVert, i, j]
        have hdm := Nat.div_add_mod w.val n
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      have hcw_p : c ∈ parityClausesAux (bsPVertIncList n i j) (decide (j.val = n - 1)) := by
        rw [hweq, incEdges_bsPVert, benSassonCharge_pVert (by omega)] at hcw
        exact hcw
      if hj0 : 0 < j.val then
        if hj1 : j.val + 1 < n then
          have hcw_step : c ∈ parityClausesAux
              [bsCrossEdge n i j, bsPSpineEdge n i ⟨j.val - 1, by omega⟩,
               bsPSpineEdge n i ⟨j.val, by omega⟩] false := by
            dsimp only [bsPVertIncList] at hcw_p
            simp only [hj0, hj1, ↓reduceDIte] at hcw_p
            rwa [decide_eq_false (by omega)] at hcw_p
          let ps := (pigeonRowVars n i).take j.val
          have hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨phpVar n i j, false⟩] ∈ fOntoPhpCNF n := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := mem_pigeonRowVars_take_lt i j.val (Nat.le_of_lt j.isLt) ha
            exact pigeonFuncClause_mem_fOnto i r j hr
          have hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B := by
            have hplen : ps.length ≤ n + 1 := by
              dsimp only [ps]; rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
          deriveStepSubstClause (bsCrossEdge n i j) (bsPSpineEdge n i ⟨j.val - 1, by omega⟩)
            (bsPSpineEdge n i ⟨j.val, by omega⟩) ps (phpVar n i j)
            (benSassonSubst_cross n i j)
            (by rw [benSassonSubst_pSpine]
                have heq : (⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1 = j.val := by
                  dsimp; omega
                rw [heq])
            (by rw [benSassonSubst_pSpine, ← pigeonRowVars_take_get i j.val j.isLt])
            hpairs c hcw_step hBps
        else
          have hcw_end : c ∈ parityClausesAux
              [bsCrossEdge n i j, bsPSpineEdge n i ⟨j.val - 1, by omega⟩] true := by
            dsimp only [bsPVertIncList] at hcw_p
            simp only [hj0, hj1, ↓reduceDIte, List.append_nil] at hcw_p
            rwa [decide_eq_true (by omega)] at hcw_p
          let ps := (pigeonRowVars n i).take j.val
          have hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨phpVar n i j, false⟩] ∈ fOntoPhpCNF n := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := mem_pigeonRowVars_take_lt i j.val (Nat.le_of_lt j.isLt) ha
            exact pigeonFuncClause_mem_fOnto i r j hr
          have htot : (ps ++ [phpVar n i j]).map (fun v => ⟨v, true⟩) ∈ fOntoPhpCNF n := by
            dsimp only [ps]
            have htake : (pigeonRowVars n i).take j.val ++ [phpVar n i j] = pigeonRowVars n i := by
              have h1 := pigeonRowVars_take_get i j.val j.isLt
              have h2 : j.val + 1 = n := by omega
              rw [← h1, h2, pigeonRowVars_full_take]
            rw [htake]
            have htot_eq : (pigeonRowVars n i).map (fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) =
                phpTotalityClause n i := by
              dsimp only [pigeonRowVars, phpTotalityClause]
              rw [List.map_map]
              rfl
            rw [htot_eq]
            exact phpTotalityClause_mem_fOnto i
          have hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B := by
            have hplen : ps.length ≤ n + 1 := by
              dsimp only [ps]; rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
          deriveEndSubstClause (bsCrossEdge n i j) (bsPSpineEdge n i ⟨j.val - 1, by omega⟩)
            ps (phpVar n i j) (benSassonSubst_cross n i j)
            (by rw [benSassonSubst_pSpine]
                have heq : (⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1 = j.val := by
                  dsimp; omega
                rw [heq])
            hpairs htot c hcw_end hBps
      else
        have hj1 : j.val + 1 < n := by omega
        have hcw_base : c ∈ parityClausesAux
            [bsCrossEdge n i j, bsPSpineEdge n i ⟨j.val, by omega⟩] false := by
          dsimp only [bsPVertIncList] at hcw_p
          simp only [hj0, hj1, ↓reduceDIte, List.append_nil] at hcw_p
          rwa [decide_eq_false (by omega)] at hcw_p
        have hs1 : benSassonSubst n (bsPSpineEdge n i ⟨j.val, by omega⟩) =
            .orList [.var (phpVar n i j)] := by
          rw [benSassonSubst_pSpine]
          have h0 : j.val = 0 := by omega
          have htake : (pigeonRowVars n i).take (j.val + 1) = [phpVar n i j] := by
            have h1 := pigeonRowVars_take_get i 0 (by omega)
            simp only [List.take_zero, List.nil_append] at h1
            have hjeq : (⟨0, by omega⟩ : Fin n) = j := Fin.ext h0.symm
            rw [h0, Nat.zero_add, h1, hjeq]
          rw [htake, List.map_singleton]
        deriveBaseSubstClause (bsCrossEdge n i j) (bsPSpineEdge n i ⟨j.val, by omega⟩)
          (phpVar n i j) (benSassonSubst_cross n i j) hs1 c hcw_base hB450
    else
      have hrem : w.val - (n + 1) * n < (n + 1) * n := by
        have hwlt := w.isLt
        dsimp only [bsNumV] at hwlt
        omega
      let i : Fin (n + 1) := ⟨(w.val - (n + 1) * n) / n, div_lt_of_prod_lt hrem⟩
      let j : Fin n := ⟨(w.val - (n + 1) * n) % n, mod_lt_of_prod_lt hrem⟩
      have hweq : w = bsHVert n i j := by
        apply Fin.ext
        dsimp only [bsHVert, i, j]
        have hdm := Nat.div_add_mod (w.val - (n + 1) * n) n
        rw [Nat.mul_comm] at hdm
        omega
      have hcw_h : c ∈ parityClausesAux (bsHVertIncList n i j) (decide (i.val = n)) := by
        rw [hweq, incEdges_bsHVert, benSassonCharge_hVert] at hcw
        exact hcw
      if hi0 : 0 < i.val then
        if hi1 : i.val < n then
          have hcw_step : c ∈ parityClausesAux
              [bsCrossEdge n i j, bsHSpineEdge n ⟨i.val - 1, by omega⟩ j,
               bsHSpineEdge n ⟨i.val, hi1⟩ j] false := by
            dsimp only [bsHVertIncList] at hcw_h
            simp only [hi0, hi1, ↓reduceDIte] at hcw_h
            rwa [decide_eq_false (by omega)] at hcw_h
          let ps := (holeColVars n j).take i.val
          have hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨phpVar n i j, false⟩] ∈ fOntoPhpCNF n := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := mem_holeColVars_take_lt j i.val (Nat.le_of_lt i.isLt) ha
            exact phpInjectivityClause_mem_fOnto r i j hr
          have hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B := by
            have hplen : ps.length ≤ n + 1 := by
              dsimp only [ps]; rw [List.length_take, holeColVars_length]; exact Nat.min_le_right _ _
            exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
          deriveStepSubstClause (bsCrossEdge n i j) (bsHSpineEdge n ⟨i.val - 1, by omega⟩ j)
            (bsHSpineEdge n ⟨i.val, hi1⟩ j) ps (phpVar n i j)
            (benSassonSubst_cross n i j)
            (by rw [benSassonSubst_hSpine]
                have heq : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 = i.val := by
                  dsimp; omega
                rw [heq])
            (by rw [benSassonSubst_hSpine, ← holeColVars_take_get j i.val i.isLt])
            hpairs c hcw_step hBps
        else
          have hcw_end : c ∈ parityClausesAux
              [bsCrossEdge n i j, bsHSpineEdge n ⟨i.val - 1, by omega⟩ j] true := by
            dsimp only [bsHVertIncList] at hcw_h
            simp only [hi0, hi1, ↓reduceDIte, List.append_nil] at hcw_h
            rwa [decide_eq_true (by omega)] at hcw_h
          let ps := (holeColVars n j).take i.val
          have hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨phpVar n i j, false⟩] ∈ fOntoPhpCNF n := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := mem_holeColVars_take_lt j i.val (Nat.le_of_lt i.isLt) ha
            exact phpInjectivityClause_mem_fOnto r i j hr
          have htot : (ps ++ [phpVar n i j]).map (fun v => ⟨v, true⟩) ∈ fOntoPhpCNF n := by
            dsimp only [ps]
            have htake : (holeColVars n j).take i.val ++ [phpVar n i j] = holeColVars n j := by
              have h1 := holeColVars_take_get j i.val i.isLt
              have h2 : i.val + 1 = n + 1 := by omega
              rw [← h1, h2, holeColVars_full_take]
            rw [htake]
            have htot_eq : (holeColVars n j).map (fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) =
                ontoHoleClause n j := by
              dsimp only [holeColVars, ontoHoleClause]
              rw [List.map_map]
              rfl
            rw [htot_eq]
            exact ontoHoleClause_mem_fOnto j
          have hBps : (15 * ps.length + 30) * (12 * ps.length + 40) + 1 ≤ B := by
            have hplen : ps.length ≤ n + 1 := by
              dsimp only [ps]; rw [List.length_take, holeColVars_length]; exact Nat.min_le_right _ _
            exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
          deriveEndSubstClause (bsCrossEdge n i j) (bsHSpineEdge n ⟨i.val - 1, by omega⟩ j)
            ps (phpVar n i j) (benSassonSubst_cross n i j)
            (by rw [benSassonSubst_hSpine]
                have heq : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 = i.val := by
                  dsimp; omega
                rw [heq])
            hpairs htot c hcw_end hBps
      else
        have hi1 : i.val < n := by omega
        have hcw_base : c ∈ parityClausesAux
            [bsCrossEdge n i j, bsHSpineEdge n ⟨i.val, hi1⟩ j] false := by
          dsimp only [bsHVertIncList] at hcw_h
          simp only [hi0, hi1, ↓reduceDIte, List.append_nil] at hcw_h
          rwa [decide_eq_false (by omega)] at hcw_h
        have hs1 : benSassonSubst n (bsHSpineEdge n ⟨i.val, hi1⟩ j) =
            .orList [.var (phpVar n i j)] := by
          rw [benSassonSubst_hSpine]
          have h0 : i.val = 0 := by omega
          have htake : (holeColVars n j).take (i.val + 1) = [phpVar n i j] := by
            have h1 := holeColVars_take_get j 0 (by omega)
            simp only [List.take_zero, List.nil_append] at h1
            have hieq : (⟨0, by omega⟩ : Fin (n + 1)) = i := Fin.ext h0.symm
            rw [h0, Nat.zero_add, h1, hieq]
          rw [htake, List.map_singleton]
        deriveBaseSubstClause (bsCrossEdge n i j) (bsHSpineEdge n ⟨i.val, hi1⟩ j)
          (phpVar n i j) (benSassonSubst_cross n i j) hs1 c hcw_base hB450

private theorem eight_sq_le_two_pow : ∀ u : Nat, 10 ≤ u → 8 * u ^ 2 ≤ 2 ^ u
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h => by omega
  | 10, _ => by decide
  | u + 11, _ => by
    have ih := eight_sq_le_two_pow (u + 10) (by omega)
    have hsq1 : (u + 11) ^ 2 = (u + 10) ^ 2 + 2 * (u + 10) + 1 := by
      have heq : u + 11 = (u + 10) + 1 := by omega
      rw [heq, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hsq2 : 16 * (u + 10) + 8 ≤ 8 * (u + 10) ^ 2 := by
      rw [Nat.pow_two]
      have hm : 10 * (u + 10) ≤ (u + 10) * (u + 10) := Nat.mul_le_mul_right (u + 10) (by omega)
      omega
    rw [Nat.pow_succ 2 (u + 10)]
    omega

/-- **Ben-Sasson (2002) Constant-Depth `AC⁰`-Frege Exponential Lower Bound for Bounded-Degree
`Tseitin` Contradictions (`ac0Frege_tseitin_exponential_lower_bound`):**
For every depth `d`, let `E₀ := 5 ^ (d + 4)`, `E := 5 ^ (d + 5)`, and `N₀ := (200 * E₀ ^ 2) ^ E`.
For every `n ≥ N₀`, every depth-`d` pure `AC⁰`-Frege sequent refutation
`π : AC0FregeRefutation (benSassonTseitin n) d` satisfies `2 ^ (natRoot E n) ≤ π.symbolSize`
(`2 ^ ⌊n ^ (1 / 5 ^ (d + 5))⌋`). -/
theorem ac0Frege_tseitin_exponential_lower_bound (d : Nat) :
    let E₀ := 5 ^ (d + 4)
    let E := 5 ^ (d + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (benSassonTseitin n) d),
      4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize := by
  intro E₀ E N₀ n hn π
  have hE₀pos : 1 ≤ E₀ := Nat.pow_pos (by omega)
  have hE₀25 : 25 ≤ E₀ := by
    dsimp only [E₀]
    calc 25 = 5 ^ 2 := rfl
      _ ≤ 5 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hEpos : 1 ≤ E := Nat.pow_pos (by omega)
  have hEeq : E = 5 * E₀ := by
    dsimp only [E, E₀]; rw [Nat.mul_comm, ← Nat.pow_succ]
  have hm2_ge : 200 * E₀ ^ 2 ≤ natRoot E n := natRoot_ge_of_pow_le hEpos hn
  have hm2_4 : 4 ≤ natRoot E n := by
    have h1 : 1 ≤ E₀ ^ 2 := Nat.pow_pos (by omega)
    omega
  have hm2_pow : (natRoot E n) ^ E ≤ n := natRoot_pow_le E n hEpos
  have hn2 : 2 ≤ n := by
    have h4 : 4 ≤ (natRoot E n) ^ E := by
      calc 4 ≤ natRoot E n := hm2_4
        _ = (natRoot E n) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (natRoot E n) ^ E := Nat.pow_le_pow_right (by omega) hEpos
    omega
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  have hBpos : 1 ≤ B := by dsimp only [B]; omega
  obtain ⟨π', hsz'⟩ := ac0Frege_cnf_pullback (d := d) (d₀ := 1) (s₀ := n + 2) (d_hyp := 2) (B := B)
    (benSassonSubst n) (benSassonSubst_hasNoXor n) (benSassonSubst_depth_le n)
    (by omega) (benSassonSubst_size_le n) hBpos (benSassonTseitin_hyps_derived n hn2) π
  have hd_le : max (d + 1) 2 ≤ d + 2 := by omega
  let π'' : AC0FregeRefutation (fOntoPhpCNF n) (d + 2) :=
    { steps := π'.steps
      valid := π'.valid
      nonempty := π'.nonempty
      last_eq := π'.last_eq
      depth_le := Nat.le_trans π'.depth_le hd_le
      no_xor := π'.no_xor }
  let m₂ := natRoot E n
  let m₁ := natRoot E₀ n
  have hm1_pow5 : m₂ ^ 5 ≤ m₁ := by
    refine natRoot_ge_of_pow_le hE₀pos ?_
    rw [← Nat.pow_mul, ← hEeq]
    exact hm2_pow
  have hm1_ge_m2 : 2 * m₂ ≤ m₁ := by
    have h2 : 2 ≤ m₂ ^ 4 := by
      calc 2 ≤ 4 ^ 4 := by decide
        _ ≤ m₂ ^ 4 := Nat.pow_le_pow_left hm2_4 4
    have hm2_5 : m₂ ^ 5 = m₂ ^ 4 * m₂ := by rw [Nat.pow_succ]
    have hmul : 2 * m₂ ≤ m₂ ^ 4 * m₂ := Nat.mul_le_mul_right m₂ h2
    omega
  have hm1_ge : 200 * E₀ ^ 2 ≤ m₁ := by omega
  have hm1_pow : m₁ ^ E₀ ≤ n := natRoot_pow_le E₀ n hE₀pos
  have hn_lt : n < (m₁ + 1) ^ E₀ := lt_succ_natRoot_pow E₀ n hE₀pos
  have hlb : 2 ^ m₁ ≤ π''.symbolSize :=
    ac0Frege_fOntoPhp_exp_lower_bound_of_pow (d + 2) n m₁ (by omega) hm1_pow π''
  have hB_le : max (n + 2) B ≤ 1024 * (n + 2) ^ 2 := by
    have h1 : 15 * (n + 1) + 31 ≤ 32 * (n + 2) := by omega
    have h2 : 12 * (n + 1) + 40 ≤ 32 * (n + 2) := by omega
    have hm : B ≤ 1024 * (n + 2) ^ 2 := by
      have hmul := Nat.mul_le_mul h1 h2
      have hstep : B ≤ (15 * (n + 1) + 31) * (12 * (n + 1) + 40) := by
        dsimp only [B]
        have hadd : (15 * (n + 1) + 31) * (12 * (n + 1) + 40) =
            (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + (12 * (n + 1) + 40) := by ring
        omega
      have hrew : 32 * (n + 2) * (32 * (n + 2)) = 1024 * (n + 2) ^ 2 := by ring
      omega
    have hs : n + 2 ≤ 1024 * (n + 2) ^ 2 := by
      rw [Nat.pow_two]
      have hge1 : 1 ≤ n + 2 := by omega
      have hmul : (n + 2) * 1 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_left (n + 2) hge1
      omega
    exact Nat.max_le.mpr ⟨hs, hm⟩
  let u := m₁ / (8 * E₀)
  have hu_ge : 2 * E₀ + 20 ≤ u := by
    have hE₀sq : 25 * E₀ ≤ E₀ ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right E₀ hE₀25
    have hprod : 8 * E₀ * (2 * E₀ + 20) ≤ 200 * E₀ ^ 2 := by
      have hlin : 8 * E₀ * (2 * E₀ + 20) = 16 * E₀ ^ 2 + 160 * E₀ := by
        rw [Nat.pow_two]; ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans hprod hm1_ge)
  have hu10 : 10 ≤ u := by omega
  have hm1_mod : m₁ < 8 * E₀ * (u + 1) := by
    have hdiv := Nat.div_add_mod m₁ (8 * E₀)
    have hmod := Nat.mod_lt m₁ (by omega : 0 < 8 * E₀)
    have hu_def : u = m₁ / (8 * E₀) := rfl
    rw [← hu_def] at hdiv
    have hmul : 8 * E₀ * (u + 1) = 8 * E₀ * u + 8 * E₀ := by ring
    omega
  have hm1_bound : m₁ + 2 ≤ 2 ^ u := by
    have h1 : m₁ + 2 ≤ 8 * u ^ 2 := by
      have hm1_step : 8 * E₀ * (u + 1) + 2 ≤ 8 * E₀ * (2 * u) := by
        have hstep : u + 1 + 1 ≤ 2 * u := by omega
        have hmul_step := Nat.mul_le_mul_left (8 * E₀) hstep
        have hrew : 8 * E₀ * (u + 1 + 1) = 8 * E₀ * (u + 1) + 8 * E₀ := by ring
        omega
      have hmul1 : 8 * E₀ * (2 * u) ≤ 8 * (u / 2) * (2 * u) := by
        have hE : 2 * E₀ ≤ u := by omega
        have hE2 : E₀ ≤ u / 2 := by omega
        exact Nat.mul_le_mul_right (2 * u) (Nat.mul_le_mul_left 8 hE2)
      have hmul2 : 8 * (u / 2) * (2 * u) ≤ 8 * u ^ 2 := by
        have h2u : 2 * (u / 2) ≤ u := by omega
        calc 8 * (u / 2) * (2 * u) = 8 * (2 * (u / 2)) * u := by ring
          _ ≤ 8 * u * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 8 h2u)
          _ = 8 * u ^ 2 := by ring
      omega
    exact Nat.le_trans h1 (eight_sq_le_two_pow u hu10)
  have h1024_le : 1024 * (n + 2) ^ 2 ≤ 2 ^ (m₁ / 2) := by
    have hpow_le : (m₁ + 2) ^ (2 * E₀) ≤ 2 ^ (2 * E₀ * u) := by
      calc (m₁ + 2) ^ (2 * E₀) ≤ (2 ^ u) ^ (2 * E₀) := Nat.pow_le_pow_left hm1_bound _
        _ = 2 ^ (u * (2 * E₀)) := (Nat.pow_mul 2 u (2 * E₀)).symm
        _ = 2 ^ (2 * E₀ * u) := by rw [Nat.mul_comm]
    have hnpow : (n + 2) ^ 2 ≤ (m₁ + 2) ^ (2 * E₀) := by
      have hn2_le : n + 2 ≤ (m₁ + 2) ^ E₀ := by
        have hbi : (m₁ + 1) ^ E₀ + E₀ ≤ (m₁ + 2) ^ E₀ := by
          have hbase : ∀ k a : Nat, 1 ≤ a → a ^ k + k ≤ (a + 1) ^ k := by
            intro k a ha
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [Nat.pow_succ, Nat.pow_succ]
              have hge1 : 1 ≤ (a + 1) ^ k := Nat.pow_pos (by omega)
              have hdist : (a ^ k + k) * a = a ^ k * a + k * a := by ring
              have h1 : a ^ k * a + (k + 1) ≤ (a ^ k + k) * a + 1 := by
                have hka : k ≤ k * a := Nat.le_mul_of_pos_right k ha
                omega
              have h2 : (a ^ k + k) * a + 1 ≤ (a + 1) ^ k * a + (a + 1) ^ k := by
                have hm := Nat.mul_le_mul_right a ihk
                omega
              calc a ^ k * a + (k + 1) ≤ (a + 1) ^ k * a + (a + 1) ^ k := Nat.le_trans h1 h2
                _ = (a + 1) ^ k * (a + 1) := by ring
          exact hbase E₀ (m₁ + 1) (by omega)
        omega
      calc (n + 2) ^ 2 ≤ ((m₁ + 2) ^ E₀) ^ 2 := Nat.pow_le_pow_left hn2_le 2
        _ = (m₁ + 2) ^ (E₀ * 2) := (Nat.pow_mul _ _ _).symm
        _ = (m₁ + 2) ^ (2 * E₀) := by rw [Nat.mul_comm]
    have hmul1024 : 1024 * (n + 2) ^ 2 ≤ 2 ^ (10 + 2 * E₀ * u) := by
      have h10 : 1024 = 2 ^ 10 := rfl
      rw [h10, Nat.pow_add]
      exact Nat.mul_le_mul_left (2 ^ 10) (Nat.le_trans hnpow hpow_le)
    have hexp : 10 + 2 * E₀ * u ≤ m₁ / 2 := by
      have h8 : 8 * E₀ * u ≤ m₁ := Nat.mul_div_le m₁ (8 * E₀)
      have hE1 : 1 ≤ E₀ := by omega
      have hEu : 10 ≤ E₀ * u := Nat.le_trans hu10 (Nat.le_mul_of_pos_left u hE1)
      have h4Eu : 4 * E₀ * u = 4 * (E₀ * u) := by ring
      have h84 : 4 * E₀ * u + 4 * E₀ * u = 8 * E₀ * u := by ring
      have h2x_eq : (10 + 2 * E₀ * u) * 2 = 20 + 4 * E₀ * u := by ring
      have h2x : (10 + 2 * E₀ * u) * 2 ≤ m₁ := by omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2x
    exact Nat.le_trans hmul1024 (Nat.pow_le_pow_right (by omega) hexp)
  have hmul_lb : 2 ^ m₂ * (1024 * (n + 2) ^ 2) ≤ π.symbolSize * (1024 * (n + 2) ^ 2) := by
    have h2prod : 2 ^ m₂ * (1024 * (n + 2) ^ 2) ≤ 2 ^ m₁ := by
      calc 2 ^ m₂ * (1024 * (n + 2) ^ 2)
          ≤ 2 ^ m₂ * 2 ^ (m₁ / 2) := Nat.mul_le_mul_left _ h1024_le
        _ = 2 ^ (m₂ + m₁ / 2) := (Nat.pow_add 2 m₂ (m₁ / 2)).symm
        _ ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by omega) (by omega)
    have hsym : π''.symbolSize ≤ π.symbolSize * (1024 * (n + 2) ^ 2) := by
      change π'.symbolSize ≤ π.symbolSize * (1024 * (n + 2) ^ 2)
      exact Nat.le_trans hsz' (Nat.mul_le_mul_left π.symbolSize hB_le)
    exact Nat.le_trans (Nat.le_trans h2prod hlb) hsym
  have hpos : 0 < 1024 * (n + 2) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  exact ⟨hm2_4, Nat.le_of_mul_le_mul_right hmul_lb hpos⟩

/-! ### Section 2: `AC⁰` vs. `AC⁰[2]`-Frege `p`-Simulations & Strict Separation -/

/-- Monotonicity of `AC⁰[2]`-Frege `p`-simulation over `AC⁰`-Frege with respect to depth `d₁ ≤ d₂`. -/
theorem ac02_p_simulates_ac0Frege_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    PSimulates (ac02FregeSystem d₂) (ac0FregeSystem d₁) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  refine ⟨⟨π.proof.proof, Nat.le_trans π.proof.depth_le hle⟩, ?_⟩
  show π.proof.proof.symbolSize ≤ 1 * (π.proof.proof.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- Every depth-`d` `AC⁰[2]`-Frege system `p`-simulates depth-`d` pure `AC⁰`-Frege (`ac0FregeSystem d`). -/
theorem ac02_p_simulates_ac0Frege (d : Nat) :
    PSimulates (ac02FregeSystem d) (ac0FregeSystem d) :=
  ac02_p_simulates_ac0Frege_mono (Nat.le_refl d)

private def pushAndL {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i k : Nat) (fs Γ Δ : List (AC02Formula m))
    (hk : k < fs.length) (hnx : fs.all AC02Formula.hasNoXor = true)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨fs.getD k (.const false) :: Γ, Δ⟩)
    (hd : (AC0Sequent.mk (.andList fs :: Γ) Δ).depth ≤ d)
    (hsz : (AC0Sequent.mk (.andList fs :: Γ) Δ).size ≤ maxSz) :
    StRes b ⟨.andList fs :: Γ, Δ⟩ 1 :=
  pushSt b (.andL i k fs Γ Δ)
    (by
      dsimp only [AC0FregeStep.isValid]
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ac0FregeGet_eq]
      exact ⟨⟨hk, hnx⟩, hi⟩)
    hd hsz

private def pushAndR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (idxs : List Nat) (fs Γ Δ : List (AC02Formula m))
    (hlen : idxs.length = fs.length)
    (hnxΓ : Γ.all AC02Formula.hasNoXor = true) (hnxΔ : Δ.all AC02Formula.hasNoXor = true)
    (hall : ∀ q ∈ idxs.zip fs, ac0FregeGet (ac0FregeRun [] b.steps) q.1 = some ⟨Γ, q.2 :: Δ⟩)
    (hd : (AC0Sequent.mk Γ (.andList fs :: Δ)).depth ≤ d)
    (hsz : (AC0Sequent.mk Γ (.andList fs :: Δ)).size ≤ maxSz) :
    StRes b ⟨Γ, .andList fs :: Δ⟩ 1 :=
  pushSt b (.andR idxs fs Γ Δ)
    (by
      dsimp only [AC0FregeStep.isValid]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hlen, hnxΓ⟩, hnxΔ⟩, ?_⟩
      rw [List.all_eq_true]
      intro q hq
      rw [decide_eq_true_eq, ac0FregeGet_eq]
      exact hall q hq)
    hd hsz

private theorem depth_mem_maxDepth_sep {m : Nat} {fs : List (AC02Formula m)} {φ : AC02Formula m}
    (h : φ ∈ fs) : φ.depth ≤ AC02Formula.depth.maxDepth fs := by
  induction fs with
  | nil => cases h
  | cons x xs ih =>
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

private theorem size_mem_sumSize_sep {m : Nat} {fs : List (AC02Formula m)} {φ : AC02Formula m}
    (h : φ ∈ fs) : φ.size ≤ AC02Formula.size.sumSize fs := by
  induction fs with
  | nil => cases h
  | cons x xs ih =>
      dsimp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp h with rfl | hrest
      · omega
      · exact Nat.le_trans (ih hrest) (by omega)

private theorem hasNoXor_all_of_list {m : Nat} {fs : List (AC02Formula m)}
    (h : (AC02Formula.orList fs).hasNoXor = true) :
    fs.all AC02Formula.hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor] at h
  rwa [← AC0FregeTseitinCore.allNoXor_eq_all fs]

private theorem hasNoXor_all_of_and {m : Nat} {fs : List (AC02Formula m)}
    (h : (AC02Formula.andList fs).hasNoXor = true) :
    fs.all AC02Formula.hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor] at h
  rwa [← AC0FregeTseitinCore.allNoXor_eq_all fs]

private theorem sd0 {m : Nat} (d : Nat) : (AC0Sequent.mk ([] : List (AC02Formula m)) []).depth ≤ d :=
  seqDepth_le_of_all [] [] d (fun _ h => by cases h) (fun _ h => by cases h)

private theorem sd01 {m : Nat} {a : AC02Formula m} {d : Nat} (ha : a.depth ≤ d) :
    (AC0Sequent.mk [] [a]).depth ≤ d :=
  seqDepth_le_of_all [] [a] d (fun _ h => by cases h)
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact ha)

private theorem sd10 {m : Nat} {a : AC02Formula m} {d : Nat} (ha : a.depth ≤ d) :
    (AC0Sequent.mk [a] []).depth ≤ d :=
  seqDepth_le_of_all [a] [] d
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact ha) (fun _ h => by cases h)

private theorem sd11 {m : Nat} {a b : AC02Formula m} {d : Nat} (ha : a.depth ≤ d) (hb : b.depth ≤ d) :
    (AC0Sequent.mk [a] [b]).depth ≤ d :=
  seqDepth_le_of_all [a] [b] d
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact ha)
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact hb)

private theorem sd20 {m : Nat} {a b : AC02Formula m} {d : Nat} (ha : a.depth ≤ d) (hb : b.depth ≤ d) :
    (AC0Sequent.mk [a, b] []).depth ≤ d :=
  seqDepth_le_of_all [a, b] [] d
    (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | h'
      · exact ha
      · rcases List.mem_singleton.mp h' with rfl; exact hb)
    (fun _ h => by cases h)

private theorem sd21 {m : Nat} {a b c : AC02Formula m} {d : Nat}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) :
    (AC0Sequent.mk [a, b] [c]).depth ≤ d :=
  seqDepth_le_of_all [a, b] [c] d
    (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | h'
      · exact ha
      · rcases List.mem_singleton.mp h' with rfl; exact hb)
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact hc)

private theorem sd02 {m : Nat} {a b : AC02Formula m} {d : Nat} (ha : a.depth ≤ d) (hb : b.depth ≤ d) :
    (AC0Sequent.mk [] [a, b]).depth ≤ d :=
  seqDepth_le_of_all [] [a, b] d (fun _ h => by cases h)
    (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | h'
      · exact ha
      · rcases List.mem_singleton.mp h' with rfl; exact hb)

private theorem depth_imp_left {m : Nat} (φ ψ : AC02Formula m) :
    φ.depth ≤ (φ.imp ψ).depth := by
  dsimp only [AC02Formula.imp, AC02Formula.depth, AC02Formula.depth.maxDepth]
  omega

private theorem depth_imp_right {m : Nat} (φ ψ : AC02Formula m) :
    ψ.depth ≤ (φ.imp ψ).depth := by
  dsimp only [AC02Formula.imp, AC02Formula.depth, AC02Formula.depth.maxDepth]
  omega

private theorem hasNoXor_imp_left {m : Nat} {φ ψ : AC02Formula m}
    (h : (φ.imp ψ).hasNoXor = true) : φ.hasNoXor = true := by
  dsimp only [AC02Formula.imp, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor] at h
  rw [Bool.and_eq_true] at h
  exact h.1

private theorem hasNoXor_imp_right {m : Nat} {φ ψ : AC02Formula m}
    (h : (φ.imp ψ).hasNoXor = true) : ψ.hasNoXor = true := by
  dsimp only [AC02Formula.imp, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.2.1

private theorem ac0Sep_size_imp {m : Nat} (φ ψ : AC02Formula m) :
    (φ.imp ψ).size = φ.size + ψ.size + 2 := by
  dsimp only [AC02Formula.imp, AC02Formula.size, AC02Formula.size.sumSize]
  omega

private theorem depth_orList_le_of_all {m : Nat} {fs : List (AC02Formula m)} {d : Nat}
    (h : (AC02Formula.orList fs).depth ≤ d) {φ : AC02Formula m} (hφ : φ ∈ fs) :
    φ.depth ≤ d := by
  dsimp only [AC02Formula.depth] at h
  exact Nat.le_trans (depth_mem_maxDepth_sep hφ) (by omega)

private theorem depth_andList_le_of_all {m : Nat} {fs : List (AC02Formula m)} {d : Nat}
    (h : (AC02Formula.andList fs).depth ≤ d) {φ : AC02Formula m} (hφ : φ ∈ fs) :
    φ.depth ≤ d := by
  dsimp only [AC02Formula.depth] at h
  exact Nat.le_trans (depth_mem_maxDepth_sep hφ) (by omega)

private theorem ac0Sep_run_prefix {m : Nat} :
    ∀ (ss : List (AC02Step m)) (prev : List (AC02Formula m)),
      ∃ tail, ac02Run prev ss = prev ++ tail
  | [], prev => ⟨[], (List.append_nil prev).symm⟩
  | s :: ss, prev => by
      obtain ⟨t, ht⟩ := ac0Sep_run_prefix ss (prev ++ [s.formula prev])
      refine ⟨s.formula prev :: t, ?_⟩
      rw [ac02Run, ht, List.append_assoc, List.singleton_append]

private theorem ac0Sep_foldl_max_depth_le {m : Nat} :
    ∀ (l : List (AC02Formula m)) (init d : Nat),
      l.foldl (fun acc φ => max acc φ.depth) init ≤ d →
      init ≤ d ∧ ∀ φ ∈ l, φ.depth ≤ d
  | [], init, d, h => ⟨h, fun _ hmem => by cases hmem⟩
  | φ :: fs, init, d, h => by
      have rec_h := ac0Sep_foldl_max_depth_le fs (max init φ.depth) d h
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) rec_h.1, fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) rec_h.1
      · exact rec_h.2 ψ hrest

private theorem ac0Sep_foldl_sum_size_ge {m : Nat} :
    ∀ (l : List (AC02Formula m)) (init : Nat),
      init ≤ l.foldl (fun acc φ => acc + φ.size) init ∧
      ∀ φ ∈ l, φ.size ≤ l.foldl (fun acc φ => acc + φ.size) init
  | [], init => ⟨Nat.le_refl init, fun _ h => by cases h⟩
  | φ :: fs, init => by
      have rec_h := ac0Sep_foldl_sum_size_ge fs (init + φ.size)
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) rec_h.1, fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact Nat.le_trans (Nat.le_add_left _ _) rec_h.1
      · exact rec_h.2 ψ hrest

private theorem xorEqFormula_hasNoXor_false {m : Nat} (fs : List (AC02Formula m)) (r : Bool) :
    (xorEqFormula fs r).hasNoXor = false := by
  cases r
  · rfl
  · rfl

private structure SimPKState {n : Nat} (cnf : CNF n) (d maxSz : Nat)
    (prev : List (AC02Formula n)) where
  builder : AC0FregeBuilder cnf d maxSz
  lineMap : List Nat
  len_eq : lineMap.length = prev.length
  mapped : ∀ (k : Nat) (φ : AC02Formula n),
    prev[k]? = some φ →
    ∃ idx, lineMap[k]? = some idx ∧
      ac0FregeGet (ac0FregeRun [] builder.steps) idx = some ⟨[], [φ]⟩

private def simLookup {n : Nat} {cnf : CNF n} {d maxSz : Nat} {prev : List (AC02Formula n)}
    (st : SimPKState cnf d maxSz prev) (k : Nat) (φ : AC02Formula n)
    (hk : prev[k]? = some φ) :
    { idx : Nat // ac0FregeGet (ac0FregeRun [] st.builder.steps) idx = some ⟨[], [φ]⟩ } :=
  match hm : st.lineMap[k]? with
  | none =>
      False.elim (by
        obtain ⟨idx, hidx, _⟩ := st.mapped k φ hk
        rw [hm] at hidx
        cases hidx)
  | some idx =>
      ⟨idx, by
        obtain ⟨idx', hidx', hget⟩ := st.mapped k φ hk
        rw [hm, Option.some.injEq] at hidx'
        subst hidx'
        exact hget⟩

private def simPushFinal {n : Nat} {cnf : CNF n} {d maxSz k : Nat}
    {prev : List (AC02Formula n)} (st : SimPKState cnf d maxSz prev) (F : AC02Formula n)
    (res : StRes st.builder ⟨[], [F]⟩ k) :
    SimPKState cnf d maxSz (prev ++ [F]) where
  builder := res.builder
  lineMap := st.lineMap ++ [res.idx]
  len_eq := by rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton,
    st.len_eq]
  mapped := fun j ψ hj => by
    by_cases hj_lt : j < prev.length
    · have hj_map : j < st.lineMap.length := st.len_eq ▸ hj_lt
      rw [List.getElem?_append_left hj_lt] at hj
      obtain ⟨idx, hidx, hget⟩ := st.mapped j ψ hj
      refine ⟨idx, ?_, res.mono _ _ hget⟩
      rw [List.getElem?_append_left hj_map]
      exact hidx
    · have hj_ge : prev.length ≤ j := Nat.le_of_not_lt hj_lt
      rw [List.getElem?_append_right hj_ge, List.getElem?_cons] at hj
      rcases hsub : j - prev.length with _ | j'
      · rw [hsub] at hj
        simp only [Option.some.injEq, ite_true] at hj
        subst hj
        refine ⟨res.idx, ?_, res.get_eq⟩
        rw [List.getElem?_append_right (st.len_eq ▸ hj_ge), st.len_eq, hsub]
        rfl
      · rw [hsub] at hj
        simp only [List.getElem?_nil, Nat.succ_ne_zero, ↓reduceIte] at hj
        cases hj

private def pushImpR {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (φ ψ : AC02Formula n)
    (Γ : List (AC02Formula n))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨φ :: Γ, [ψ]⟩)
    (hdΓ : ∀ γ ∈ Γ, γ.depth ≤ d) (hnxΓ : Γ.all AC02Formula.hasNoXor = true)
    (hdImp : (φ.imp ψ).depth ≤ d) (hnxφ : φ.hasNoXor = true) (hnxψ : ψ.hasNoXor = true)
    (hsz : AC02Formula.size.sumSize Γ + 2 * (φ.imp ψ).size + 2 ≤ maxSz) :
    StRes b ⟨Γ, [φ.imp ψ]⟩ 5 := by
  have hdφ : φ.depth ≤ d := Nat.le_trans (depth_imp_left φ ψ) hdImp
  have hdψ : ψ.depth ≤ d := Nat.le_trans (depth_imp_right φ ψ) hdImp
  have hnxImp : (φ.imp ψ).hasNoXor = true := by simp [AC02Formula.imp, AC02Formula.hasNoXor,
    AC02Formula.hasNoXor.allNoXor, hnxφ, hnxψ]
  have hnxOr : [AC02Formula.neg φ, ψ].all AC02Formula.hasNoXor = true := by
    simp [AC02Formula.hasNoXor, hnxφ, hnxψ]
  have h1 := pushNegR b i φ Γ [ψ] hi
    (seqDepth_le_of_all Γ [.neg φ, ψ] d hdΓ (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hdφ
      · rcases List.mem_singleton.mp hu' with rfl; exact hdψ))
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, AC02Formula.imp] at hsz ⊢
      omega)
  have h2 := pushOrR h1.builder h1.idx 0 [.neg φ, ψ] Γ [ψ] (by dsimp only [List.length]; omega)
    hnxOr h1.get_eq
    (seqDepth_le_of_all Γ [φ.imp ψ, ψ] d hdΓ (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hdImp
      · rcases List.mem_singleton.mp hu' with rfl; exact hdψ))
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.imp, AC02Formula.size] at hsz ⊢
      omega)
  have h3 := pushStruct h2.builder h2.idx Γ [φ.imp ψ, ψ] Γ [ψ, φ.imp ψ] h2.get_eq
    (fun _ h => h)
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp hu' with rfl; exact List.mem_cons_self)
    hnxΓ (by simp [hnxImp, hnxψ])
    (seqDepth_le_of_all Γ [ψ, φ.imp ψ] d hdΓ (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hdψ
      · rcases List.mem_singleton.mp hu' with rfl; exact hdImp))
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.imp, AC02Formula.size] at hsz ⊢
      omega)
  have h4 := pushOrR h3.builder h3.idx 1 [.neg φ, ψ] Γ [φ.imp ψ] (by dsimp only [List.length]; omega)
    hnxOr h3.get_eq
    (seqDepth_le_of_all Γ [φ.imp ψ, φ.imp ψ] d hdΓ (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hdImp
      · rcases List.mem_singleton.mp hu' with rfl; exact hdImp))
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      change AC02Formula.size.sumSize Γ + ((φ.imp ψ).size + ((φ.imp ψ).size + 0)) + 1 ≤ maxSz
      omega)
  have h5 := pushStruct h4.builder h4.idx Γ [φ.imp ψ, φ.imp ψ] Γ [φ.imp ψ] h4.get_eq
    (fun _ h => h)
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hu' with rfl; exact List.mem_cons_self)
    hnxΓ (by simp [hnxImp])
    (seqDepth_le_of_all Γ [φ.imp ψ] d hdΓ (fun _ hu => by
      rcases List.mem_singleton.mp hu with rfl; exact hdImp))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  refine
    { builder := h5.builder
      idx := h5.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
        (monoExt_trans h4.mono h5.mono)))
      idx_eq := by rw [h5.idx_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h5.get_eq
      len_eq := by rw [h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def pushImpSplitAx {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ ψ : AC02Formula n)
    (hdφ : φ.depth ≤ d) (hdψ : ψ.depth ≤ d) (hdImp : (φ.imp ψ).depth ≤ d)
    (hnxφ : φ.hasNoXor = true) (hnxψ : ψ.hasNoXor = true)
    (hsz : φ.size + ψ.size + (φ.imp ψ).size + 6 ≤ maxSz) :
    StRes b ⟨[φ.imp ψ, φ], [ψ]⟩ 6 := by
  have hsImp : (φ.imp ψ).size = φ.size + ψ.size + 2 := ac0Sep_size_imp φ ψ
  have h1 := pushSt b (.ax φ) hnxφ (sd11 hdφ hdφ)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h2 := pushNegL h1.builder h1.idx φ [φ] [] h1.get_eq (sd20 hdφ hdφ)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have h3 := pushStruct h2.builder h2.idx [.neg φ, φ] [] [.neg φ, φ] [ψ] h2.get_eq
    (fun _ h => h) (fun _ h => by cases h) (by simp [hnxφ, AC02Formula.hasNoXor]) (by simp [hnxψ])
    (sd21 hdφ hdφ hdψ)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have h4 := pushSt h3.builder (.ax ψ) hnxψ (sd11 hdψ hdψ)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h5 := pushStruct h4.builder h4.idx [ψ] [ψ] [ψ, φ] [ψ] h4.get_eq
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
    (fun _ h => h) (by simp [hnxφ, hnxψ]) (by simp [hnxψ]) (sd21 hdψ hdφ hdψ)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h3m : ac0FregeGet (ac0FregeRun [] h5.builder.steps) h3.idx = some ⟨[.neg φ, φ], [ψ]⟩ :=
    h5.mono _ _ (h4.mono _ _ h3.get_eq)
  have h6 := pushOrL h5.builder [h3.idx, h5.idx] [.neg φ, ψ] [φ] [ψ] rfl
    (by simp [hnxφ]) (by simp [hnxψ])
    (fun q hq => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact h3m
      · rcases hq' with rfl | hnil
        · exact h5.get_eq
        · cases hnil)
    (sd21 hdImp hdφ hdψ)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      change (φ.imp ψ).size + (φ.size + 0) + (ψ.size + 0) + 1 ≤ maxSz
      omega)
  refine
    { builder := h6.builder
      idx := h6.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
        (monoExt_trans h4.mono (monoExt_trans h5.mono h6.mono))))
      idx_eq := by rw [h6.idx_eq, h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h6.get_eq
      len_eq := by rw [h6.len_eq, h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def simImpElimAux {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ ψ : AC02Formula n) (idx_imp : Nat)
    (himp : ac0FregeGet (ac0FregeRun [] b.steps) idx_imp = some ⟨[], [.orList [.neg φ, ψ]]⟩)
    (hd1 : φ.depth ≤ d) (hd2 : ψ.depth ≤ d) (hdp : (φ.imp ψ).depth ≤ d)
    (hnx1 : φ.hasNoXor = true) (hnx2 : ψ.hasNoXor = true)
    (hsz : φ.size + ψ.size + (φ.imp ψ).size + 6 ≤ maxSz) :
    StRes b ⟨[φ], [ψ]⟩ 8 := by
  have h6 := pushImpSplitAx b φ ψ hd1 hd2 hdp hnx1 hnx2 hsz
  have himp_m : ac0FregeGet (ac0FregeRun [] h6.builder.steps) idx_imp = some ⟨[], [φ.imp ψ]⟩ :=
    h6.mono _ _ himp
  have hnxI : (φ.imp ψ).hasNoXor = true := by
    simp [AC02Formula.imp, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnx1, hnx2]
  have h7 := pushStruct h6.builder idx_imp [] [φ.imp ψ] [φ] [φ.imp ψ, ψ] himp_m
    (fun _ h => by cases h)
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
    (by simp [hnx1]) (by simp [hnxI, hnx2])
    (seqDepth_le_of_all [φ] [φ.imp ψ, ψ] d
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hd1)
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h'
        · exact hdp
        · rcases List.mem_singleton.mp h' with rfl; exact hd2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h6m : ac0FregeGet (ac0FregeRun [] h7.builder.steps) h6.idx = some ⟨[φ.imp ψ, φ], [ψ]⟩ :=
    h7.mono _ _ h6.get_eq
  have h8 := pushCut h7.builder h7.idx h6.idx (φ.imp ψ) [φ] [ψ] h7.get_eq h6m (sd11 hd1 hd2)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  refine
    { builder := h8.builder
      idx := h8.idx
      mono := monoExt_trans h6.mono (monoExt_trans h7.mono h8.mono)
      idx_eq := by rw [h8.idx_eq, h7.len_eq, h6.len_eq]
      get_eq := h8.get_eq
      len_eq := by rw [h8.len_eq, h7.len_eq, h6.len_eq] }

private def simMP {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ ψ : AC02Formula n) (idx_φ idx_imp : Nat)
    (hφ : ac0FregeGet (ac0FregeRun [] b.steps) idx_φ = some ⟨[], [φ]⟩)
    (himp : ac0FregeGet (ac0FregeRun [] b.steps) idx_imp = some ⟨[], [.orList [.neg φ, ψ]]⟩)
    (hd1 : φ.depth ≤ d) (hd2 : ψ.depth ≤ d) (hdp : (φ.imp ψ).depth ≤ d)
    (hnx1 : φ.hasNoXor = true) (hnx2 : ψ.hasNoXor = true)
    (hsz : φ.size + ψ.size + (φ.imp ψ).size + 6 ≤ maxSz) :
    StRes b ⟨[], [ψ]⟩ 10 := by
  have he := simImpElimAux b φ ψ idx_imp himp hd1 hd2 hdp hnx1 hnx2 hsz
  have hφ_m : ac0FregeGet (ac0FregeRun [] he.builder.steps) idx_φ = some ⟨[], [φ]⟩ :=
    he.mono _ _ hφ
  have h9 := pushStruct he.builder idx_φ [] [φ] [] [φ, ψ] hφ_m (fun _ h => by cases h)
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
    rfl (by simp [hnx1, hnx2]) (sd02 hd1 hd2)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have he_m : ac0FregeGet (ac0FregeRun [] h9.builder.steps) he.idx = some ⟨[φ], [ψ]⟩ :=
    h9.mono _ _ he.get_eq
  have h10 := pushCut h9.builder h9.idx he.idx φ [] [ψ] h9.get_eq he_m (sd01 hd2)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  refine
    { builder := h10.builder
      idx := h10.idx
      mono := monoExt_trans he.mono (monoExt_trans h9.mono h10.mono)
      idx_eq := by rw [h10.idx_eq, h9.len_eq, he.len_eq]
      get_eq := h10.get_eq
      len_eq := by rw [h10.len_eq, h9.len_eq, he.len_eq] }

private def simAxK {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ ψ : AC02Formula n)
    (hd : (φ.imp (ψ.imp φ)).depth ≤ d) (hnx : (φ.imp (ψ.imp φ)).hasNoXor = true)
    (hsz : 2 * (φ.imp (ψ.imp φ)).size + 4 ≤ maxSz) :
    StRes b ⟨[], [φ.imp (ψ.imp φ)]⟩ 12 := by
  have hnx1 : φ.hasNoXor = true := hasNoXor_imp_left hnx
  have hnxR : (ψ.imp φ).hasNoXor = true := hasNoXor_imp_right hnx
  have hnx2 : ψ.hasNoXor = true := hasNoXor_imp_left hnxR
  have hdR : (ψ.imp φ).depth ≤ d := Nat.le_trans (depth_imp_right φ (ψ.imp φ)) hd
  have hd1 : φ.depth ≤ d := Nat.le_trans (depth_imp_left φ (ψ.imp φ)) hd
  have hd2 : ψ.depth ≤ d := Nat.le_trans (depth_imp_left ψ φ) hdR
  have hs_imp : (φ.imp (ψ.imp φ)).size = 2 * φ.size + ψ.size + 4 := by
    rw [ac0Sep_size_imp, ac0Sep_size_imp]; omega
  have hsR : (ψ.imp φ).size = ψ.size + φ.size + 2 := ac0Sep_size_imp ψ φ
  have h1 := pushSt b (.ax φ) hnx1 (sd11 hd1 hd1)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h2 := pushStruct h1.builder h1.idx [φ] [φ] [ψ, φ] [φ] h1.get_eq
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_of_mem ψ List.mem_cons_self)
    (fun _ h => h) (by simp [hnx1, hnx2]) (by simp [hnx1]) (sd21 hd2 hd1 hd1)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h3 := pushImpR h2.builder h2.idx ψ φ [φ] h2.get_eq
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hd1) (by simp [hnx1])
    hdR hnx2 hnx1 (by dsimp only [AC02Formula.size.sumSize]; omega)
  have h4 := pushImpR h3.builder h3.idx φ (ψ.imp φ) [] h3.get_eq
    (fun _ h => by cases h) rfl hd hnx1 hnxR (by dsimp only [AC02Formula.size.sumSize]; omega)
  refine
    { builder := h4.builder
      idx := h4.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono h4.mono))
      idx_eq := by rw [h4.idx_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h4.get_eq
      len_eq := by rw [h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def simAxDN {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ : AC02Formula n)
    (hd : (φ.neg.neg.imp φ).depth ≤ d) (hnx : (φ.neg.neg.imp φ).hasNoXor = true)
    (hsz : 2 * (φ.neg.neg.imp φ).size + 4 ≤ maxSz) :
    StRes b ⟨[], [φ.neg.neg.imp φ]⟩ 8 := by
  have hnx1 : φ.hasNoXor = true := hasNoXor_imp_right hnx
  have hd1 : φ.depth ≤ d := Nat.le_trans (depth_imp_right φ.neg.neg φ) hd
  have hs_dn : (φ.neg.neg.imp φ).size = 2 * φ.size + 4 := by
    rw [ac0Sep_size_imp]; dsimp only [AC02Formula.size]; omega
  have h1 := pushSt b (.ax φ) hnx1 (sd11 hd1 hd1)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h2 := pushNegR h1.builder h1.idx φ [] [φ] h1.get_eq (sd02 hd1 hd1)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have h3 := pushNegL h2.builder h2.idx (.neg φ) [] [φ] h2.get_eq (sd11 hd1 hd1)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have h4 := pushImpR h3.builder h3.idx φ.neg.neg φ [] h3.get_eq
    (fun _ h => by cases h) rfl hd hnx1 hnx1 (by dsimp only [AC02Formula.size.sumSize]; omega)
  refine
    { builder := h4.builder
      idx := h4.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono h4.mono))
      idx_eq := by rw [h4.idx_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h4.get_eq
      len_eq := by rw [h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def simAxS {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (φ ψ χ : AC02Formula n)
    (hd : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).depth ≤ d)
    (hnx : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).hasNoXor = true)
    (hsz : 4 * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).size + 12 ≤ maxSz) :
    StRes b ⟨[], [(φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))]⟩ 42 := by
  let A := φ.imp (ψ.imp χ)
  let B := φ.imp ψ
  let C := φ.imp χ
  have hnxA : A.hasNoXor = true := hasNoXor_imp_left hnx
  have hnxBC : (B.imp C).hasNoXor = true := hasNoXor_imp_right hnx
  have hnxB : B.hasNoXor = true := hasNoXor_imp_left hnxBC
  have hnxC : C.hasNoXor = true := hasNoXor_imp_right hnxBC
  have hnxφ : φ.hasNoXor = true := hasNoXor_imp_left hnxA
  have hnxψχ : (ψ.imp χ).hasNoXor = true := hasNoXor_imp_right hnxA
  have hnxψ : ψ.hasNoXor = true := hasNoXor_imp_left hnxψχ
  have hnxχ : χ.hasNoXor = true := hasNoXor_imp_right hnxψχ
  have hdA : A.depth ≤ d := Nat.le_trans (depth_imp_left A (B.imp C)) hd
  have hdBC : (B.imp C).depth ≤ d := Nat.le_trans (depth_imp_right A (B.imp C)) hd
  have hdB : B.depth ≤ d := Nat.le_trans (depth_imp_left B C) hdBC
  have hdC : C.depth ≤ d := Nat.le_trans (depth_imp_right B C) hdBC
  have hdφ : φ.depth ≤ d := Nat.le_trans (depth_imp_left φ (ψ.imp χ)) hdA
  have hdψχ : (ψ.imp χ).depth ≤ d := Nat.le_trans (depth_imp_right φ (ψ.imp χ)) hdA
  have hdψ : ψ.depth ≤ d := Nat.le_trans (depth_imp_left ψ χ) hdψχ
  have hdχ : χ.depth ≤ d := Nat.le_trans (depth_imp_right ψ χ) hdψχ
  have hsψχ : (ψ.imp χ).size = ψ.size + χ.size + 2 := ac0Sep_size_imp ψ χ
  have hsA : A.size = φ.size + ψ.size + χ.size + 4 := by
    dsimp only [A]; rw [ac0Sep_size_imp, ac0Sep_size_imp]; omega
  have hsB : B.size = φ.size + ψ.size + 2 := ac0Sep_size_imp φ ψ
  have hsC : C.size = φ.size + χ.size + 2 := ac0Sep_size_imp φ χ
  have hsBC : (B.imp C).size = 2 * φ.size + ψ.size + χ.size + 6 := by
    rw [ac0Sep_size_imp, hsB, hsC]; omega
  have hsF : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).size =
      3 * φ.size + 2 * ψ.size + 2 * χ.size + 12 := by
    change (A.imp (B.imp C)).size = _
    rw [ac0Sep_size_imp, hsA, hsBC]; omega
  have hsz_ok : 4 * (3 * φ.size + 2 * ψ.size + 2 * χ.size + 12) + 12 ≤ maxSz := by omega
  have h1 := pushImpSplitAx b φ ψ hdφ hdψ hdB hnxφ hnxψ (by dsimp only [B] at hsB ⊢; omega)
  have h2 := pushStruct h1.builder h1.idx [B, φ] [ψ] [A, B, φ] [ψ, χ] h1.get_eq
    (fun _ hu => List.mem_cons_of_mem A hu)
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
    (by simp [hnxA, hnxB, hnxφ]) (by simp [hnxψ, hnxχ])
    (seqDepth_le_of_all [A, B, φ] [ψ, χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdA
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdB
          · rcases List.mem_singleton.mp h2' with rfl; exact hdφ)
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h0
        · exact hdψ
        · rcases List.mem_singleton.mp h0 with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h3 := pushImpSplitAx h2.builder φ (ψ.imp χ) hdφ hdψχ hdA hnxφ hnxψχ
    (by dsimp only [A] at hsA ⊢; omega)
  have h4 := pushStruct h3.builder h3.idx [A, φ] [ψ.imp χ] [A, φ] [ψ.imp χ, χ] h3.get_eq
    (fun _ hu => hu)
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
    (by simp [hnxA, hnxφ]) (by simp [hnxψχ, hnxχ])
    (seqDepth_le_of_all [A, φ] [ψ.imp χ, χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h0
        · exact hdA
        · rcases List.mem_singleton.mp h0 with rfl; exact hdφ)
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h0
        · exact hdψχ
        · rcases List.mem_singleton.mp h0 with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h5 := pushImpSplitAx h4.builder ψ χ hdψ hdχ hdψχ hnxψ hnxχ (by omega)
  have h6 := pushStruct h5.builder h5.idx [ψ.imp χ, ψ] [χ] [ψ.imp χ, A, φ, ψ] [χ] h5.get_eq
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h0
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp h0 with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun _ hu => hu) (by simp [hnxψχ, hnxA, hnxφ, hnxψ]) (by simp [hnxχ])
    (seqDepth_le_of_all [ψ.imp χ, A, φ, ψ] [χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdψχ
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdA
          · rcases List.mem_cons.mp h2' with rfl | h3'
            · exact hdφ
            · rcases List.mem_singleton.mp h3' with rfl; exact hdψ)
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h4m : ac0FregeGet (ac0FregeRun [] h6.builder.steps) h4.idx = some ⟨[A, φ], [ψ.imp χ, χ]⟩ :=
    h6.mono _ _ (h5.mono _ _ h4.get_eq)
  have h7 := pushStruct h6.builder h4.idx [A, φ] [ψ.imp χ, χ] [A, φ, ψ] [ψ.imp χ, χ] h4m
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h0
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp h0 with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ hu => hu) (by simp [hnxA, hnxφ, hnxψ]) (by simp [hnxψχ, hnxχ])
    (seqDepth_le_of_all [A, φ, ψ] [ψ.imp χ, χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdA
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdφ
          · rcases List.mem_singleton.mp h2' with rfl; exact hdψ)
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h0
        · exact hdψχ
        · rcases List.mem_singleton.mp h0 with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h6m : ac0FregeGet (ac0FregeRun [] h7.builder.steps) h6.idx =
      some ⟨[ψ.imp χ, A, φ, ψ], [χ]⟩ :=
    h7.mono _ _ h6.get_eq
  have h8 := pushCut h7.builder h7.idx h6.idx (ψ.imp χ) [A, φ, ψ] [χ] h7.get_eq h6m
    (seqDepth_le_of_all [A, φ, ψ] [χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdA
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdφ
          · rcases List.mem_singleton.mp h2' with rfl; exact hdψ)
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h9 := pushStruct h8.builder h8.idx [A, φ, ψ] [χ] [ψ, A, B, φ] [χ] h8.get_eq
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h1'
      · exact List.mem_cons_of_mem ψ List.mem_cons_self
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · exact List.mem_cons_of_mem ψ (List.mem_cons_of_mem A (List.mem_cons_of_mem B
            List.mem_cons_self))
        · rcases List.mem_singleton.mp h2' with rfl; exact List.mem_cons_self)
    (fun _ hu => hu) (by simp [hnxψ, hnxA, hnxB, hnxφ]) (by simp [hnxχ])
    (seqDepth_le_of_all [ψ, A, B, φ] [χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdψ
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdA
          · rcases List.mem_cons.mp h2' with rfl | h3'
            · exact hdB
            · rcases List.mem_singleton.mp h3' with rfl; exact hdφ)
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h2m : ac0FregeGet (ac0FregeRun [] h9.builder.steps) h2.idx = some ⟨[A, B, φ], [ψ, χ]⟩ :=
    h9.mono _ _ (h8.mono _ _ (h7.mono _ _ (h6.mono _ _ (h5.mono _ _ (h4.mono _ _ (h3.mono _ _
      h2.get_eq))))))
  have h10 := pushCut h9.builder h2.idx h9.idx ψ [A, B, φ] [χ] h2m h9.get_eq
    (seqDepth_le_of_all [A, B, φ] [χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdA
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdB
          · rcases List.mem_singleton.mp h2' with rfl; exact hdφ)
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hsw := pushStruct h10.builder h10.idx [A, B, φ] [χ] [φ, A, B] [χ] h10.get_eq
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h1'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_singleton.mp h2' with rfl; exact List.mem_cons_self)
    (fun _ h => h) (by simp [hnxφ, hnxA, hnxB]) (by simp [hnxχ])
    (seqDepth_le_of_all [φ, A, B] [χ] d
      (fun _ hu => by
        rcases List.mem_cons.mp hu with rfl | h1'
        · exact hdφ
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hdA
          · rcases List.mem_singleton.mp h2' with rfl; exact hdB)
      (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdχ))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h11 := pushImpR hsw.builder hsw.idx φ χ [A, B] hsw.get_eq
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h0
      · exact hdA
      · rcases List.mem_singleton.mp h0 with rfl; exact hdB)
    (by simp [hnxA, hnxB]) hdC hnxφ hnxχ
    (by dsimp only [AC02Formula.size.sumSize, C] at hsC ⊢; omega)
  have hsw2 := pushStruct h11.builder h11.idx [A, B] [C] [B, A] [C] h11.get_eq
    (fun _ hu => by
      rcases List.mem_cons.mp hu with rfl | h0
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h0 with rfl; exact List.mem_cons_self)
    (fun _ h => h) (by simp [hnxA, hnxB]) (by simp [hnxC]) (sd21 hdB hdA hdC)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h12 := pushImpR hsw2.builder hsw2.idx B C [A] hsw2.get_eq
    (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdA) (by simp [hnxA])
    hdBC hnxB hnxC (by dsimp only [AC02Formula.size.sumSize] at *; omega)
  have h13 := pushImpR h12.builder h12.idx A (B.imp C) [] h12.get_eq
    (fun _ h => by cases h) rfl hd hnxA hnxBC
    (by dsimp only [AC02Formula.size.sumSize, A, B, C] at hsA hsBC ⊢; omega)
  refine
    { builder := h13.builder
      idx := h13.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
        (monoExt_trans h4.mono (monoExt_trans h5.mono (monoExt_trans h6.mono
          (monoExt_trans h7.mono (monoExt_trans h8.mono (monoExt_trans h9.mono
            (monoExt_trans h10.mono (monoExt_trans hsw.mono (monoExt_trans h11.mono
              (monoExt_trans hsw2.mono (monoExt_trans h12.mono h13.mono)))))))))))))
      idx_eq := by
        rw [h13.idx_eq, h12.len_eq, hsw2.len_eq, h11.len_eq, hsw.len_eq, h10.len_eq, h9.len_eq,
          h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h13.get_eq
      len_eq := by
        rw [h13.len_eq, h12.len_eq, hsw2.len_eq, h11.len_eq, hsw.len_eq, h10.len_eq, h9.len_eq,
          h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def simOrCasesBranches {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {prev : List (AC02Formula n)} (st : SimPKState cnf d maxSz prev)
    (b : AC0FregeBuilder cnf d maxSz) (mono0 : MonoExt st.builder b)
    (ψ : AC02Formula n) (hdψ : ψ.depth ≤ d) (hnxψ : ψ.hasNoXor = true) :
    ∀ (pairs : List (Nat × AC02Formula n)),
      (∀ q ∈ pairs, prev[q.1]? = some (q.2.imp ψ)) →
      (∀ q ∈ pairs, q.2.depth ≤ d ∧ (q.2.imp ψ).depth ≤ d ∧
        q.2.hasNoXor = true ∧ q.2.size + ψ.size + (q.2.imp ψ).size + 6 ≤ maxSz) →
      BrRes b (pairs.map fun q => ⟨[q.2], [ψ]⟩) (8 * pairs.length)
  | [], _, _ =>
    { builder := b
      idxs := []
      mono := fun _ _ h => h
      len_idxs := rfl
      get_all := fun _ h => by cases h
      len_eq := rfl }
  | (k, φ) :: rest, hprev, hmeta => by
      have hk := hprev (k, φ) List.mem_cons_self
      have hm := hmeta (k, φ) List.mem_cons_self
      let lk := simLookup st k (φ.imp ψ) hk
      have hlk_b : ac0FregeGet (ac0FregeRun [] b.steps) lk.1 = some ⟨[], [.orList [.neg φ, ψ]]⟩ :=
        mono0 _ _ lk.2
      have hfirst := simImpElimAux b φ ψ lk.1 hlk_b hm.1 hdψ hm.2.1 hm.2.2.1 hnxψ hm.2.2.2
      have hrest := simOrCasesBranches st hfirst.builder (monoExt_trans mono0 hfirst.mono)
        ψ hdψ hnxψ rest
        (fun q hq => hprev q (List.mem_cons_of_mem _ hq))
        (fun q hq => hmeta q (List.mem_cons_of_mem _ hq))
      refine
        { builder := hrest.builder
          idxs := hfirst.idx :: hrest.idxs
          mono := monoExt_trans hfirst.mono hrest.mono
          len_idxs := by simp [hrest.len_idxs]
          get_all := fun p hp => by
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hp_rest
            · exact hrest.mono _ _ hfirst.get_eq
            · exact hrest.get_all p hp_rest
          len_eq := by
            rw [hrest.len_eq, hfirst.len_eq, List.length_cons, Nat.mul_succ]
            omega }

private def simMapLookups {n : Nat} {cnf : CNF n} {d maxSz : Nat} {prev : List (AC02Formula n)}
    (st : SimPKState cnf d maxSz prev) :
    ∀ (pairs : List (Nat × AC02Formula n)),
      (∀ q ∈ pairs, prev[q.1]? = some q.2) →
      { idxs : List Nat // idxs.length = pairs.length ∧
        ∀ p ∈ idxs.zip (pairs.map Prod.snd),
          ac0FregeGet (ac0FregeRun [] st.builder.steps) p.1 = some ⟨[], [p.2]⟩ }
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | q :: qs, hall =>
      let lk := simLookup st q.1 q.2 (hall q List.mem_cons_self)
      let rec_r := simMapLookups st qs (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      ⟨lk.1 :: rec_r.1,
        by rw [List.length_cons, List.length_cons, rec_r.2.1],
        fun p hp => by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hrest
          · exact lk.2
          · exact rec_r.2.2 p hrest⟩

private theorem simOrCases_mem_zip {n : Nat} (ψ : AC02Formula n) :
    ∀ (ixs : List Nat) (ps : List (Nat × AC02Formula n)) (fs : List (AC02Formula n))
      {p : Nat × AC02Formula n},
      ixs.length = fs.length → ps.map Prod.snd = fs → p ∈ ixs.zip fs →
      (p.1, ⟨[p.2], [ψ]⟩) ∈ ixs.zip (ps.map fun q => (⟨[q.2], [ψ]⟩ : AC0Sequent n))
  | [], _, _, _, _, _, hp => by cases hp
  | _ :: _, [], _, _, _, hmap, hp => by simp at hmap; cases hmap; cases hp
  | _ :: _, _ :: _, [], _, hlen, _, _ => by simp at hlen
  | i :: is, q :: qs, f :: fs, p, hlen, hmap, hp => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨rfl, hmap'⟩ := hmap
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      rcases hp with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (simOrCases_mem_zip ψ is qs fs (by simpa using hlen) hmap' hrest)

private def simOneAC02Step {n : Nat} {cnf : CNF n} {d maxSz S : Nat}
    {prev : List (AC02Formula n)} (st : SimPKState cnf d maxSz prev)
    (s : AC02Step n) (hval : s.isValid cnf prev = true)
    (hprev_ok : ∀ φ ∈ prev, φ.depth ≤ d ∧ φ.hasNoXor = true ∧ φ.size ≤ S)
    (hF_ok : (s.formula prev).depth ≤ d ∧ (s.formula prev).hasNoXor = true ∧
      (s.formula prev).size ≤ S)
    (hmaxSz : 6 * S + 20 ≤ maxSz) :
    { st' : SimPKState cnf d maxSz (prev ++ [s.formula prev]) //
      st'.builder.steps.length ≤ st.builder.steps.length + (8 * S + 26) } := by
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := decide_eq_true_eq.mp hval
      have h1 := pushSt st.builder (.hyp c) (decide_eq_true hc) (sd01 hF_ok.1) (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        have hs : (clauseToAC02 c).size ≤ S := hF_ok.2.2; omega)
      refine ⟨simPushFinal st (clauseToAC02 c) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | axK φ ψ =>
      have hs : (φ.imp (ψ.imp φ)).size ≤ S := hF_ok.2.2
      have h1 := simAxK st.builder φ ψ hF_ok.1 hF_ok.2.1 (by omega)
      refine ⟨simPushFinal st (φ.imp (ψ.imp φ)) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | axS φ ψ χ =>
      have hs : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).size ≤ S := hF_ok.2.2
      have hS12 : 12 ≤ S := by simp only [ac0Sep_size_imp] at hs; omega
      have h1 := simAxS st.builder φ ψ χ hF_ok.1 hF_ok.2.1 (by omega)
      refine ⟨simPushFinal st ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | axDN φ =>
      have hs : (φ.neg.neg.imp φ).size ≤ S := hF_ok.2.2
      have h1 := simAxDN st.builder φ hF_ok.1 hF_ok.2.1 (by omega)
      refine ⟨simPushFinal st (φ.neg.neg.imp φ) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | mp i j =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval ⊢
      rcases hi : prev[i]? with _ | φ
      · simp [hi] at hval
      · simp only [hi] at hval
        rcases hj : prev[j]? with _ | f
        · simp [hj] at hval
        · simp only [hj] at hval
          cases f with
          | orList gs =>
              cases gs with
              | nil => simp at hval
              | cons g0 gs1 =>
                  cases g0 with
                  | neg φ' =>
                      cases gs1 with
                      | nil => simp at hval
                      | cons ψ gs2 =>
                          cases gs2 with
                          | nil =>
                              have hEq := decide_eq_true_eq.mp hval; subst hEq
                              have hφ_m := hprev_ok φ (List.mem_of_getElem? hi)
                              have hj_m := hprev_ok (.orList [.neg φ, ψ]) (List.mem_of_getElem? hj)
                              have hψ_d : ψ.depth ≤ d := by simpa [AC02Step.formula, hi, hj] using hF_ok.1
                              have hψ_nx : ψ.hasNoXor = true := by
                                simpa [AC02Step.formula, hi, hj] using hF_ok.2.1
                              have hsF : ψ.size ≤ S := by simpa [AC02Step.formula, hi, hj] using hF_ok.2.2
                              let lkφ := simLookup st i φ hi
                              let lkj := simLookup st j (.orList [.neg φ, ψ]) hj
                              have himp_sz : (φ.imp ψ).size = (AC02Formula.orList [.neg φ, ψ]).size := rfl
                              have himp_dp : (φ.imp ψ).depth = (AC02Formula.orList [.neg φ, ψ]).depth := rfl
                              have h1 := simMP st.builder φ ψ lkφ.1 lkj.1 lkφ.2 lkj.2
                                hφ_m.1 hψ_d (himp_dp ▸ hj_m.1) hφ_m.2.1 hψ_nx
                                (by rw [himp_sz]; exact Nat.le_trans (by omega) hmaxSz)
                              refine ⟨simPushFinal st ψ h1, ?_⟩
                              dsimp only [simPushFinal]; rw [h1.len_eq]; omega
                          | cons _ _ => simp at hval
                  | var _ | const _ | andList _ | orList _ | xorList _ => simp at hval
          | var _ | const _ | neg _ | andList _ | xorList _ => simp at hval
  | andIntro idxs fs =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hhall : ∀ q ∈ idxs.zip fs, prev[q.1]? = some q.2 := fun q hq =>
        decide_eq_true_eq.mp (hval.2 q hq)
      obtain ⟨outIdxs, hlen_out, hall_out⟩ := simMapLookups st (idxs.zip fs) hhall
      have hzip_map : (idxs.zip fs).map Prod.snd = fs := List.map_snd_zip (Nat.le_of_eq hval.1.symm)
      have hlen_zip : (idxs.zip fs).length = fs.length := by
        rw [List.length_zip, hval.1, Nat.min_self]
      have hall_res : ∀ p ∈ outIdxs.zip fs,
          ac0FregeGet (ac0FregeRun [] st.builder.steps) p.1 = some ⟨[], [p.2]⟩ := by
        rwa [← hzip_map]
      have h1 := pushAndR st.builder outIdxs fs [] []
        (by rw [hlen_out, hlen_zip]) rfl rfl hall_res (sd01 hF_ok.1) (by
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hs : (AC02Formula.andList fs).size ≤ S := hF_ok.2.2; omega)
      refine ⟨simPushFinal st (.andList fs) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | andElim i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval ⊢
      rcases hi : prev[i]? with _ | f
      · simp [hi] at hval
      · simp only [hi] at hval
        cases f with
        | andList fs =>
            have hk : k < fs.length := decide_eq_true_eq.mp hval
            have hi_m := hprev_ok (.andList fs) (List.mem_of_getElem? hi)
            let lk := simLookup st i (.andList fs) hi
            let target := fs.getD k (.const false)
            have hmem : target ∈ fs := by
              dsimp only [target]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
              exact List.getElem_mem hk
            have htar_d : target.depth ≤ d := depth_andList_le_of_all hi_m.1 hmem
            have htar_nx : target.hasNoXor = true :=
              List.all_eq_true.mp (hasNoXor_all_of_and hi_m.2.1) target hmem
            have htar_sz : target.size ≤ S := Nat.le_trans (size_mem_sumSize_sep hmem) (by
              have hsz := hi_m.2.2; dsimp only [AC02Formula.size] at hsz; omega)
            have h1 := pushSt st.builder (.ax target) htar_nx (sd11 htar_d htar_d)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have h2 := pushAndL h1.builder h1.idx k fs [] [target] hk
              (hasNoXor_all_of_and hi_m.2.1) h1.get_eq (sd11 hi_m.1 htar_d)
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have hlk_m : ac0FregeGet (ac0FregeRun [] h2.builder.steps) lk.1 =
                some ⟨[], [.andList fs]⟩ := h2.mono _ _ (h1.mono _ _ lk.2)
            have h3 := pushStruct h2.builder lk.1 [] [.andList fs] [] [.andList fs, target] hlk_m
              (fun _ h => by cases h)
              (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
              rfl (by simp [hi_m.2.1, htar_nx]) (sd02 hi_m.1 htar_d)
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have h2m : ac0FregeGet (ac0FregeRun [] h3.builder.steps) h2.idx =
                some ⟨[.andList fs], [target]⟩ := h3.mono _ _ h2.get_eq
            have h4 := pushCut h3.builder h3.idx h2.idx (.andList fs) [] [target] h3.get_eq h2m
              (sd01 htar_d) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have hres : StRes st.builder ⟨[], [fs.getD k (.const false)]⟩ 4 :=
              { builder := h4.builder, idx := h4.idx,
                mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono h4.mono)),
                idx_eq := by rw [h4.idx_eq, h3.len_eq, h2.len_eq, h1.len_eq]
                get_eq := h4.get_eq,
                len_eq := by rw [h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }
            refine ⟨simPushFinal st (fs.getD k (.const false)) hres, ?_⟩
            dsimp only [simPushFinal]; rw [hres.len_eq]; omega
        | var _ | const _ | neg _ | orList _ | xorList _ => simp at hval
  | orIntro fs i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
      let lk := simLookup st i (fs.getD k (.const false)) hval.2
      have h1 := pushOrR st.builder lk.1 k fs [] [] hval.1 (hasNoXor_all_of_list hF_ok.2.1) lk.2
        (sd01 hF_ok.1) (by
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hs : (AC02Formula.orList fs).size ≤ S := hF_ok.2.2; omega)
      refine ⟨simPushFinal st (.orList fs) h1, ?_⟩
      dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | orCases i idxs ψ =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval ⊢
      rcases hi : prev[i]? with _ | f
      · simp [hi] at hval
      · simp only [hi] at hval
        cases f with
        | orList fs =>
            rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
            have hi_m := hprev_ok (.orList fs) (List.mem_of_getElem? hi)
            have hfs_len : fs.length ≤ S := by
              have hsz := hi_m.2.2
              have hlen_le_sum : fs.length ≤ AC02Formula.size.sumSize fs := by
                clear * -
                induction fs with
                | nil => exact Nat.le_refl 0
                | cons x xs ih =>
                    dsimp only [List.length_cons, AC02Formula.size.sumSize]
                    cases x with
                    | var _ | const _ => dsimp only [AC02Formula.size]; omega
                    | neg _ | andList _ | orList _ | xorList _ =>
                        dsimp only [AC02Formula.size]; omega
              dsimp only [AC02Formula.size] at hsz; omega
            let lk := simLookup st i (.orList fs) hi
            have hmeta : ∀ q ∈ idxs.zip fs,
                q.2.depth ≤ d ∧ (q.2.imp ψ).depth ≤ d ∧
                q.2.hasNoXor = true ∧ q.2.size + ψ.size + (q.2.imp ψ).size + 6 ≤ maxSz := by
              intro q hq
              have hq_mem : prev[q.1]? = some (q.2.imp ψ) := decide_eq_true_eq.mp (hval.2 q hq)
              have hq_ok := hprev_ok (q.2.imp ψ) (List.mem_of_getElem? hq_mem)
              have hq2_mem : q.2 ∈ fs := (List.of_mem_zip hq).2
              have hq2_sz : q.2.size ≤ S :=
                Nat.le_trans (size_mem_sumSize_sep hq2_mem) (by
                  have hsz := hi_m.2.2; dsimp only [AC02Formula.size] at hsz; omega)
              have hψ_sz : ψ.size ≤ S := hF_ok.2.2
              refine ⟨depth_orList_le_of_all hi_m.1 hq2_mem, hq_ok.1,
                List.all_eq_true.mp (hasNoXor_all_of_list hi_m.2.1) q.2 hq2_mem, ?_⟩
              rw [ac0Sep_size_imp]; omega
            have hψ_d : ψ.depth ≤ d := hF_ok.1
            have hψ_nx : ψ.hasNoXor = true := hF_ok.2.1
            have hsψ : ψ.size ≤ S := hF_ok.2.2
            have hbr := simOrCasesBranches st st.builder (fun _ _ h => h) ψ hψ_d hψ_nx
              (idxs.zip fs) (fun q hq => decide_eq_true_eq.mp (hval.2 q hq)) hmeta
            have hbr_len : hbr.idxs.length = fs.length := by
              rw [hbr.len_idxs, List.length_map, List.length_zip, hval.1, Nat.min_self]
            have hbr_map : (idxs.zip fs).map Prod.snd = fs := List.map_snd_zip (Nat.le_of_eq hval.1.symm)
            have hor := pushOrL hbr.builder hbr.idxs fs [] [ψ] hbr_len rfl
              (by simp only [List.all_cons, List.all_nil, Bool.and_true, hψ_nx])
              (fun p hp => hbr.get_all _ (simOrCases_mem_zip ψ hbr.idxs (idxs.zip fs) fs hbr_len hbr_map hp))
              (sd11 hi_m.1 hψ_d) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have hlk_m : ac0FregeGet (ac0FregeRun [] hor.builder.steps) lk.1 =
                some ⟨[], [.orList fs]⟩ := hor.mono _ _ (hbr.mono _ _ lk.2)
            have hw := pushStruct hor.builder lk.1 [] [.orList fs] [] [.orList fs, ψ] hlk_m
              (fun _ h => by cases h)
              (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_self)
              rfl (by simp only [List.all_cons, List.all_nil, Bool.and_true, hi_m.2.1, hψ_nx])
              (sd02 hi_m.1 hψ_d) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have hor_m : ac0FregeGet (ac0FregeRun [] hw.builder.steps) hor.idx =
                some ⟨[.orList fs], [ψ]⟩ := hw.mono _ _ hor.get_eq
            have hcut := pushCut hw.builder hw.idx hor.idx (.orList fs) [] [ψ] hw.get_eq hor_m
              (sd01 hψ_d) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
            have hres : StRes st.builder ⟨[], [ψ]⟩ (8 * (idxs.zip fs).length + 3) :=
              { builder := hcut.builder, idx := hcut.idx,
                mono := monoExt_trans hbr.mono (monoExt_trans hor.mono
                  (monoExt_trans hw.mono hcut.mono)),
                idx_eq := by rw [hcut.idx_eq, hw.len_eq, hor.len_eq, hbr.len_eq]; omega
                get_eq := hcut.get_eq,
                len_eq := by rw [hcut.len_eq, hw.len_eq, hor.len_eq, hbr.len_eq]; omega }
            have hlen : (simPushFinal st ψ hres).builder.steps.length ≤
                st.builder.steps.length + (8 * S + 26) := by
              dsimp only [simPushFinal]; rw [hres.len_eq]
              have h8fs : 8 * (idxs.zip fs).length ≤ 8 * S := by
                rw [List.length_zip, hval.1, Nat.min_self]; exact Nat.mul_le_mul_left 8 hfs_len
              omega
            exact ⟨simPushFinal st ψ hres, hlen⟩
        | var _ | const _ | neg _ | andList _ | xorList _ => simp at hval
  | axOrIntro fs k =>
      dsimp only [AC02Step.formula] at hF_ok ⊢
      by_cases hk : k < fs.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hF_ok ⊢
        let target := fs.getD k (.const false)
        have hnx_or : (AC02Formula.orList fs).hasNoXor = true := hasNoXor_imp_right hF_ok.2.1
        have hnx_tar : target.hasNoXor = true := hasNoXor_imp_left hF_ok.2.1
        have hd_or : (AC02Formula.orList fs).depth ≤ d :=
          Nat.le_trans (depth_imp_right target (.orList fs)) hF_ok.1
        have hd_tar : target.depth ≤ d :=
          Nat.le_trans (depth_imp_left target (.orList fs)) hF_ok.1
        have hs_imp : (target.imp (.orList fs)).size = target.size + (AC02Formula.orList fs).size + 2 :=
          ac0Sep_size_imp target (.orList fs)
        have hs_main : (target.imp (.orList fs)).size ≤ S := hF_ok.2.2
        have h1 := pushSt st.builder (.ax target) hnx_tar (sd11 hd_tar hd_tar)
          (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
        have h2 := pushOrR h1.builder h1.idx k fs [target] [] hk (hasNoXor_all_of_list hnx_or)
          h1.get_eq (sd11 hd_tar hd_or)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
        have h3 := pushImpR h2.builder h2.idx target (.orList fs) [] h2.get_eq
          (fun _ h => by cases h) rfl hF_ok.1 hnx_tar hnx_or
          (by dsimp only [AC02Formula.size.sumSize]; omega)
        have hres : StRes st.builder ⟨[], [target.imp (.orList fs)]⟩ 7 :=
          { builder := h3.builder, idx := h3.idx,
            mono := monoExt_trans h1.mono (monoExt_trans h2.mono h3.mono),
            idx_eq := by rw [h3.idx_eq, h2.len_eq, h1.len_eq]
            get_eq := h3.get_eq,
            len_eq := by rw [h3.len_eq, h2.len_eq, h1.len_eq] }
        refine ⟨simPushFinal st (target.imp (.orList fs)) hres, ?_⟩
        dsimp only [simPushFinal]; rw [hres.len_eq]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hF_ok ⊢
        have h1 := pushSt st.builder .constTrueR rfl (sd01 (Nat.zero_le d))
          (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                AC02Formula.size]; omega)
        refine ⟨simPushFinal st (.const true) h1, ?_⟩
        dsimp only [simPushFinal]; rw [h1.len_eq]; omega
  | axExFalso α β =>
      have hnxA : α.neg.hasNoXor = true := hasNoXor_imp_left hF_ok.2.1
      have hnxα : α.hasNoXor = true := hnxA
      have hnxαβ : (α.imp β).hasNoXor = true := hasNoXor_imp_right hF_ok.2.1
      have hnxβ : β.hasNoXor = true := hasNoXor_imp_right hnxαβ
      have hdαβ : (α.imp β).depth ≤ d := Nat.le_trans (depth_imp_right α.neg (α.imp β)) hF_ok.1
      have hdα : α.depth ≤ d := Nat.le_trans (depth_imp_left α β) hdαβ
      have hdβ : β.depth ≤ d := Nat.le_trans (depth_imp_right α β) hdαβ
      have hsαβ : (α.imp β).size = α.size + β.size + 2 := ac0Sep_size_imp α β
      have hsF : (α.neg.imp (α.imp β)).size = 2 * α.size + β.size + 5 := by
        rw [ac0Sep_size_imp, ac0Sep_size_imp]; dsimp only [AC02Formula.size]; omega
      have hs_main : (α.neg.imp (α.imp β)).size ≤ S := hF_ok.2.2
      have h1 := pushSt st.builder (.ax α) hnxα (sd11 hdα hdα)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have h2 := pushNegL h1.builder h1.idx α [α] [] h1.get_eq (sd20 hdα hdα)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have h3 := pushStruct h2.builder h2.idx [.neg α, α] [] [α, α.neg] [β] h2.get_eq
        (fun _ hu => by
          rcases List.mem_cons.mp hu with rfl | h0
          · exact List.mem_cons_of_mem α List.mem_cons_self
          · rcases List.mem_singleton.mp h0 with rfl; exact List.mem_cons_self)
        (fun _ h => by cases h) (by simp [hnxα, AC02Formula.hasNoXor]) (by simp [hnxβ])
        (sd21 hdα hdα hdβ)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have h4 := pushImpR h3.builder h3.idx α β [α.neg] h3.get_eq
        (fun _ hu => by rcases List.mem_singleton.mp hu with rfl; exact hdα)
        (by simp [hnxα, AC02Formula.hasNoXor]) hdαβ hnxα hnxβ
        (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have h5 := pushImpR h4.builder h4.idx α.neg (α.imp β) [] h4.get_eq
        (fun _ h => by cases h) rfl hF_ok.1 hnxα hnxαβ
        (by dsimp only [AC02Formula.size.sumSize]; omega)
      have hres : StRes st.builder ⟨[], [α.neg.imp (α.imp β)]⟩ 13 :=
        { builder := h5.builder, idx := h5.idx,
          mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
            (monoExt_trans h4.mono h5.mono))),
          idx_eq := by rw [h5.idx_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
          get_eq := h5.get_eq,
          len_eq := by rw [h5.len_eq, h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }
      refine ⟨simPushFinal st (α.neg.imp (α.imp β)) hres, ?_⟩
      dsimp only [simPushFinal]; rw [hres.len_eq]; omega
  | xorNil =>
      have hfalse := hF_ok.2.1
      dsimp only [AC02Step.formula, AC02Formula.hasNoXor] at hfalse
      cases hfalse
  | xorPairIntro α β s₁ s₂ | xorPairElim α β s₁ s₂ | axXorSingleton α s | axXorCombine fs gs r₁ r₂ =>
      have hfalse := hF_ok.2.1
      dsimp only [AC02Step.formula, AC02Formula.imp, AC02Formula.hasNoXor,
        AC02Formula.hasNoXor.allNoXor] at hfalse
      rw [xorEqFormula_hasNoXor_false] at hfalse
      simp at hfalse
  | xorCombine i j =>
      exfalso
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval hF_ok
      rcases hi : prev[i]? with _ | f₁
      · simp [hi] at hval
      · simp only [hi] at hval hF_ok
        rcases hj : prev[j]? with _ | f₂
        · simp [hj] at hval
        · simp only [hj] at hval hF_ok
          rcases hx1 : asXorEq f₁ with _ | ⟨fs, r₁⟩
          · simp [hx1] at hval
          · rcases hx2 : asXorEq f₂ with _ | ⟨gs, r₂⟩
            · simp [hx1, hx2] at hval
            · simp only [hx1, hx2] at hF_ok
              have hbad := hF_ok.2.1
              rw [xorEqFormula_hasNoXor_false] at hbad
              cases hbad
  | xorMod2 i gs =>
      exfalso
      dsimp only [AC02Step.isValid, AC02Step.formula] at hval hF_ok
      rcases hi : prev[i]? with _ | f
      · simp [hi] at hval
      · simp only [hi] at hval hF_ok
        rcases hxf : asXorEq f with _ | ⟨fs, r⟩
        · simp [hxf] at hval
        · simp only [hxf] at hF_ok
          have hbad := hF_ok.2.1
          rw [xorEqFormula_hasNoXor_false] at hbad
          cases hbad

private def simAllAC02StepsAux {n : Nat} {cnf : CNF n} {d maxSz S : Nat}
    (hmaxSz : 6 * S + 20 ≤ maxSz) :
    ∀ (steps : List (AC02Step n)) (prev : List (AC02Formula n))
      (st : SimPKState cnf d maxSz prev),
      st.builder.steps.length ≤ prev.length * (8 * S + 26) →
      ac02StepsValid cnf prev steps = true →
      (∀ φ ∈ ac02Run prev steps, φ.depth ≤ d ∧ φ.hasNoXor = true ∧ φ.size ≤ S) →
      { st' : SimPKState cnf d maxSz (ac02Run prev steps) //
        st'.builder.steps.length ≤ (prev.length + steps.length) * (8 * S + 26) }
  | [], prev, st, hlen, _, _ => ⟨st, by rw [Nat.add_zero]; exact hlen⟩
  | s :: ss, prev, st, hlen, hval, hrun => by
      simp only [ac02StepsValid, Bool.and_eq_true] at hval
      have hprev_ok : ∀ φ ∈ prev, φ.depth ≤ d ∧ φ.hasNoXor = true ∧ φ.size ≤ S := by
        intro φ hφ
        obtain ⟨tail, htail⟩ := ac0Sep_run_prefix (s :: ss) prev
        exact hrun φ (htail ▸ List.mem_append_left _ hφ)
      have hF_ok : (s.formula prev).depth ≤ d ∧ (s.formula prev).hasNoXor = true ∧
          (s.formula prev).size ≤ S := by
        apply hrun (s.formula prev)
        obtain ⟨t2, ht2⟩ := ac0Sep_run_prefix ss (prev ++ [s.formula prev])
        rw [ac02Run, ht2]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have hstep := simOneAC02Step st s hval.1 hprev_ok hF_ok hmaxSz
      have hstep_len := hstep.2
      have hlen1 : hstep.1.builder.steps.length ≤ (prev ++ [s.formula prev]).length * (8 * S + 26) := by
        have hm_eq : (prev ++ [s.formula prev]).length * (8 * S + 26) =
            prev.length * (8 * S + 26) + (8 * S + 26) := by
          rw [List.length_append, List.length_singleton, Nat.succ_mul]
        rw [hm_eq]
        exact Nat.le_trans hstep_len (Nat.add_le_add_right hlen _)
      have hrec := simAllAC02StepsAux hmaxSz ss (prev ++ [s.formula prev]) hstep.1 hlen1
        hval.2 hrun
      have hrec_len := hrec.2
      have hlen_eq : (prev ++ [s.formula prev]).length + ss.length =
          prev.length + (s :: ss).length := by
        rw [List.length_append, List.length_singleton, List.length_cons]; omega
      exact ⟨hrec.1, Nat.le_trans hrec_len (Nat.le_of_eq (by rw [hlen_eq]))⟩

/-- **Polynomial Simulation of Hilbert `AC⁰`-Frege by Sequent `PK` `AC⁰`-Frege (`[propext, Quot.sound]`):**
Every depth-`d` `AC0BoundedProof cnf d` (`ac0FregeSystem d`) translates at the **exact same depth `d`**
into an `AC0FregeDerivation cnf d ⟨[], []⟩` (`ac0PKFregeSystem d`) with symbol size
`≤ 512 * (π.symbolSize + cnfSize cnf + n + 2) ^ 3`. -/
private def ac0BoundedProof_to_pk {n d : Nat} {cnf : CNF n}
    (π : AC0BoundedProof cnf d) :
    { π' : AC0FregeDerivation cnf d ⟨[], []⟩ //
      π'.symbolSize ≤ 512 * (π.proof.proof.symbolSize + 2) ^ 3 } := by
  let S := π.proof.proof.symbolSize
  let maxSz := 6 * S + 20
  let st0 : SimPKState cnf d maxSz [] :=
    { builder := AC0FregeBuilder.empty cnf d maxSz, lineMap := [], len_eq := rfl,
      mapped := fun _ _ hk => by cases hk }
  have hrun_ok : ∀ φ ∈ ac02Run [] π.proof.proof.steps,
      φ.depth ≤ d ∧ φ.hasNoXor = true ∧ φ.size ≤ S := by
    intro φ hφ
    exact ⟨(ac0Sep_foldl_max_depth_le (ac02Run [] π.proof.proof.steps) 0 d π.proof.depth_le).2 φ hφ,
      List.all_eq_true.mp π.no_xor φ hφ,
      Nat.le_trans ((ac0Sep_foldl_sum_size_ge (ac02Run [] π.proof.proof.steps) 0).2 φ hφ)
        (by dsimp only [S, AC02Proof.symbolSize]; exact Nat.le_succ _)⟩
  have hsim := simAllAC02StepsAux (Nat.le_refl maxSz) π.proof.proof.steps [] st0
    (by dsimp only [st0, AC0FregeBuilder.empty, List.length_nil]; exact Nat.zero_le _)
    π.proof.proof.valid hrun_ok
  have hpos : 0 < π.proof.proof.steps.length := List.length_pos_of_ne_nil π.proof.proof.nonempty
  let run := ac02Run [] π.proof.proof.steps
  have hlast_lt : π.proof.proof.steps.length - 1 < run.length := by
    dsimp only [run]; rw [ac02Run_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast_eq : run[π.proof.proof.steps.length - 1]? = some (.orList []) := by
    have h1 := π.proof.proof.last_bot
    change run.getD (π.proof.proof.steps.length - 1) (.const true) = .orList [] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hlast_lt, h1]
  let lkBot := simLookup hsim.1 (π.proof.proof.steps.length - 1) (.orList []) hlast_eq
  have horL := pushOrL hsim.1.builder [] [] [] [] rfl rfl rfl (fun _ h => by cases h)
    (sd10 (hrun_ok (.orList []) (List.mem_of_getElem? hlast_eq)).1)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hbot_m : ac0FregeGet (ac0FregeRun [] horL.builder.steps) lkBot.1 = some ⟨[], [.orList []]⟩ :=
    horL.mono _ _ lkBot.2
  have hcut := pushCut horL.builder lkBot.1 horL.idx (.orList []) [] [] hbot_m horL.get_eq (sd0 d)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hne : hcut.builder.steps ≠ [] := List.ne_nil_of_length_pos (by rw [hcut.len_eq]; omega)
  have hlast_seq : ac0FregeGet (ac0FregeRun [] hcut.builder.steps)
      (hcut.builder.steps.length - 1) = some ⟨[], []⟩ := by
    have hidx : hcut.builder.steps.length - 1 = hcut.idx := by rw [hcut.len_eq, hcut.idx_eq]
    rw [hidx]; exact hcut.get_eq
  refine ⟨hcut.builder.toDerivation hne hlast_seq, ?_⟩
  have hsym := hcut.builder.toDerivation_symbolSize_le hne hlast_seq
  have hsteps_le : hcut.builder.steps.length ≤ S * (8 * S + 26) + 2 := by
    have hlen_steps : π.proof.proof.steps.length ≤ S := by
      have hc : run.length ≤ S := by
        have hpos_all : ∀ (l : List (AC02Formula n)) (init : Nat),
            init + l.length ≤ l.foldl (fun acc φ => acc + φ.size) init := by
          intro l; induction l with
          | nil => intro init; exact Nat.le_refl init
          | cons φ fs ih =>
              intro init
              have hφ : 1 ≤ φ.size := by
                cases φ with
                | var _ | const _ => exact Nat.le_refl 1
                | neg _ | andList _ | orList _ | xorList _ => dsimp only [AC02Formula.size]; omega
              have hrec := ih (init + φ.size); dsimp only [List.foldl, List.length_cons]; omega
        have h0 := hpos_all run 0; dsimp only [S, AC02Proof.symbolSize, run] at h0 ⊢; omega
      dsimp only [run] at hc; rw [ac02Run_length, List.length_nil, Nat.zero_add] at hc; exact hc
    rw [hcut.len_eq, horL.len_eq]
    have hmul : π.proof.proof.steps.length * (8 * S + 26) ≤ S * (8 * S + 26) :=
      Nat.mul_le_mul_right _ hlen_steps
    have hsim2 := hsim.2
    simp only [List.length_nil, Nat.zero_add] at hsim2
    omega
  let T := S + 2
  have hS_le : S ≤ T := by dsimp only [T]; omega
  have h2 : 2 ≤ T := by dsimp only [T]; omega
  have hT2 : 4 ≤ T ^ 2 := by rw [Nat.pow_two]; nlinarith
  have h2S : 2 * S ≤ T ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hsteps_T : hcut.builder.steps.length ≤ 22 * T ^ 2 := by
    have hsq : S * S ≤ T ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hS_le hS_le
    have hmul : S * (8 * S + 26) = 8 * (S * S) + 26 * S := by ring
    omega
  have hmax_T : maxSz ≤ 16 * T := by dsimp only [maxSz, T]; omega
  have hprod : hcut.builder.steps.length * maxSz ≤ 352 * T ^ 3 := by
    have hmul := Nat.mul_le_mul hsteps_T hmax_T
    have hrew : 22 * T ^ 2 * (16 * T) = 352 * T ^ 3 := by ring
    omega
  have hT3 : 1 ≤ T ^ 3 := Nat.pow_pos (by omega)
  change (hcut.builder.toDerivation hne hlast_seq).symbolSize ≤ 512 * T ^ 3
  omega

/-- **Polynomial Simulation of Hilbert `AC⁰`-Frege by Sequent `PK` `AC⁰`-Frege (`[propext, Quot.sound]`):**
Every depth-`d` `AC0BoundedProof cnf d` (`ac0FregeSystem d`) translates at the **exact same depth `d`**
into an `AC0FregeDerivation cnf d ⟨[], []⟩` (`ac0PKFregeSystem d`) with symbol size
`≤ 512 * (π.symbolSize + cnfSize cnf + n + 2) ^ 3`. -/
theorem ac0PKFrege_p_simulates_ac0Frege (d : Nat) :
    PSimulates (ac0PKFregeSystem d) (ac0FregeSystem d) := by
  refine ⟨512, 3, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := ac0BoundedProof_to_pk π
  refine ⟨π', Nat.le_trans hπ' (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left ?_ 3))⟩
  dsimp only [ac0FregeSystem]
  omega

/-- **Hilbert `AC⁰`-Frege Exponential Lower Bound on `benSassonTseitin n` (`[propext, Quot.sound]`):**
Every depth-`d` `AC0BoundedProof (benSassonTseitin n) d` (`ac0FregeSystem d`) requires exponential size
`2 ^ (natRoot (5 ^ (d + 5)) n) ≤ 512 * (π.proof.proof.symbolSize + 2) ^ 3`. -/
theorem ac0Frege_tseitin_hilbert_lower_bound (d : Nat) :
    ∀ (n : Nat), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
      ∀ (π : AC0BoundedProof (benSassonTseitin n) d),
        4 ≤ natRoot (5 ^ (d + 5)) n ∧
        2 ^ (natRoot (5 ^ (d + 5)) n) ≤ 512 * (π.proof.proof.symbolSize + 2) ^ 3 := by
  intro n hn π
  obtain ⟨π', hπ'⟩ := ac0BoundedProof_to_pk π
  obtain ⟨h2n, hlb⟩ := ac0Frege_tseitin_exponential_lower_bound d n hn π'
  exact ⟨h2n, Nat.le_trans hlb hπ'⟩

private theorem benSassonTseitin_maxClauseLen_le_3 (n : Nat) :
    maxCNFClauseLen (benSassonTseitin n) ≤ 3 := by
  dsimp only [maxCNFClauseLen]
  suffices hgen : ∀ (cs : List (Clause (bsNumE n))) (init : Nat),
      init ≤ 3 → (∀ c ∈ cs, c.length ≤ 3) →
      cs.foldl (fun m d => max m d.length) init ≤ 3 from
    hgen (benSassonTseitin n) 0 (Nat.zero_le 3) (benSassonTseitin_width_le n)
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons c cs ih =>
      intro init hi hc
      exact ih (max init c.length)
        (Nat.max_le.mpr ⟨hi, hc c List.mem_cons_self⟩)
        (fun x hx => hc x (List.mem_cons_of_mem c hx))

/-- **Polynomial Depth-`6` `AC⁰[2]`-Frege Refutation of `benSassonTseitin n` (`[propext, Quot.sound]`):**
For every `n ≥ 1`, summing vertex parity axioms in `Res(⊕)` (`tseitin_parity_refutation_linear`)
and simulating in depth-`6` `AC⁰[2]`-Frege (`ac02_p_simulates_resXor`) gives an explicit
polynomial-size refutation of size `≤ 2 ^ 25 * (n + 2) ^ 6`. -/
theorem benSassonTseitin_ac02_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ π : AC02BoundedProof (benSassonTseitin n) 6,
      π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4 ∧
      π.proof.symbolSize ≤ 2 ^ 25 * (n + 2) ^ 6 := by
  obtain ⟨pi0, hpi0_sz⟩ :=
    tseitin_parity_refutation_linear (benSassonGraph n) (benSassonCharge n)
      (benSassonCharge_total_true hn)
  obtain ⟨π, hsz, hsym⟩ := ac02_p_simulates_resXor pi0
  have hw3 : maxCNFClauseLen (benSassonTseitin n) ≤ 3 :=
    benSassonTseitin_maxClauseLen_le_3 n
  have hV : (benSassonGraph n).numV ≤ 2 * (n + 2) ^ 2 := by
    dsimp only [benSassonGraph, bsNumV]; rw [Nat.pow_two]; nlinarith
  have hE : (benSassonGraph n).numE ≤ 3 * (n + 2) ^ 2 := by
    have hm1 : n - 1 ≤ n := Nat.sub_le n 1
    have hmul1 : (n + 1) * (n - 1) ≤ (n + 1) * n := Nat.mul_le_mul_left (n + 1) hm1
    dsimp only [benSassonGraph, bsNumE]; rw [Nat.pow_two]; nlinarith
  have hpow2 : 2 ^ maxCNFClauseLen (benSassonTseitin n) ≤ 8 :=
    Nat.pow_le_pow_right Nat.two_pos hw3
  have hw_poly :
      8 * maxCNFClauseLen (benSassonTseitin n) ^ 2 +
        46 * maxCNFClauseLen (benSassonTseitin n) + 20 ≤ 230 := by
    have hsq : maxCNFClauseLen (benSassonTseitin n) ^ 2 ≤ 9 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hw3 hw3
    omega
  have hper :
      2 ^ maxCNFClauseLen (benSassonTseitin n) *
          (8 * maxCNFClauseLen (benSassonTseitin n) ^ 2 +
            46 * maxCNFClauseLen (benSassonTseitin n) + 20) +
        20 * (benSassonGraph n).numE +
        maxCNFClauseLen (benSassonTseitin n) + 8 ≤
      2000 * (n + 2) ^ 2 := by
    have hmul := Nat.mul_le_mul hpow2 hw_poly
    have h1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    nlinarith
  have hpi0 : pi0.size ≤ 5 * (n + 2) ^ 2 := by
    have h1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hsteps :
      pi0.size *
          (2 ^ maxCNFClauseLen (benSassonTseitin n) *
              (8 * maxCNFClauseLen (benSassonTseitin n) ^ 2 +
                46 * maxCNFClauseLen (benSassonTseitin n) + 20) +
            20 * (benSassonGraph n).numE +
            maxCNFClauseLen (benSassonTseitin n) + 8) + 6 ≤
      2 ^ 14 * (n + 2) ^ 4 := by
    have hpow4 : (n + 2) ^ 4 = (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
    have h1 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
    have hm := Nat.mul_le_mul hpi0 hper
    rw [hpow4]
    nlinarith
  have hW_le :
      32 * max (maxCNFClauseLen (benSassonTseitin n)) (2 * (benSassonGraph n).numE) + 280 ≤
      512 * (n + 2) ^ 2 := by
    have h1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    have hmax : max (maxCNFClauseLen (benSassonTseitin n)) (2 * (benSassonGraph n).numE) ≤
        6 * (n + 2) ^ 2 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  refine ⟨π, Nat.le_trans hsz hsteps, ?_⟩
  have hpow6 : (n + 2) ^ 6 = (n + 2) ^ 4 * (n + 2) ^ 2 := by ring
  have hm := Nat.mul_le_mul hsteps hW_le
  have hm2 : (2 ^ 14 * (n + 2) ^ 4) * (512 * (n + 2) ^ 2) = 2 ^ 23 * (n + 2) ^ 6 := by
    rw [hpow6]; ring
  rw [hm2] at hm
  have h1 : 1 ≤ (n + 2) ^ 6 := Nat.pow_pos (by omega)
  have hlt : 2 ^ 23 * (n + 2) ^ 6 + 1 ≤ 2 ^ 25 * (n + 2) ^ 6 := by omega
  exact Nat.le_trans hsym (Nat.le_trans (Nat.succ_le_succ hm) hlt)

private theorem exists_two_pow_gt_mul_pow_ge (M C K : Nat) :
    ∃ m : Nat, M ≤ m ∧ 10 ≤ m ∧ C * (m + 2) ^ K < 2 ^ m := by
  let t := max M (max 10 (max C (K + 1))) + 1
  let m := t * (K + 1)
  have ht10 : 10 ≤ t := by dsimp only [t]; omega
  have htK : K + 1 ≤ t := by dsimp only [t]; omega
  have htm : t ≤ m := by
    have h1 : t * 1 ≤ t * (K + 1) := Nat.mul_le_mul_left t (by omega)
    dsimp only [m]; omega
  have hm_sq : m + 2 ≤ 2 ^ t := by
    have hm1 : m ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left t htK
    have ht2 : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
    exact Nat.le_trans (by omega : m + 2 ≤ 8 * t ^ 2) (eight_sq_le_two_pow t ht10)
  have hC_lt : C < 2 ^ t := by
    have ht2 : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left t (by omega)
    have hCt : C < t := by dsimp only [t]; omega
    exact Nat.lt_of_lt_of_le (by omega : C < 8 * t ^ 2) (eight_sq_le_two_pow t ht10)
  have hmul : C * (m + 2) ^ K < 2 ^ t * (2 ^ t) ^ K :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega)))
      (Nat.mul_le_mul_left (2 ^ t) (Nat.pow_le_pow_left hm_sq K))
  have hpow_m : 2 ^ t * (2 ^ t) ^ K = 2 ^ m := by
    dsimp only [m]; rw [← Nat.pow_mul, ← Nat.pow_add]; ring_nf
  exact ⟨m, by dsimp only [t] at *; omega, by omega, hpow_m ▸ hmul⟩

/-- Strict polynomial domination `S ⊊_p T`: `S` `p`-simulates `T`, while `T` does not `p`-simulate `S`. -/
def StrictPSimulates (S T : CNFProofSystem) : Prop :=
  PSimulates S T ∧ ¬ PSimulates T S

private theorem parityClausesAux_length_le_pow2 {m : Nat} :
    ∀ (vs : List (Fin m)) (target : Bool), (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | _ :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ]
      have h1 := parityClausesAux_length_le_pow2 vs (!target)
      have h2 := parityClausesAux_length_le_pow2 vs target
      omega

private theorem benSassonTseitin_cnfSize_le (n : Nat) :
    cnfSize (benSassonTseitin n) ≤ 64 * (n + 2) ^ 2 := by
  have hlen : (benSassonTseitin n).length ≤ 8 * bsNumV n := by
    dsimp only [benSassonTseitin, tseitinCNF]
    have hflat : ∀ (vs : List (Fin (benSassonGraph n).numV)),
        (vs.flatMap fun v => parityClausesAux (incEdges (benSassonGraph n) v)
          (benSassonCharge n v)).length ≤ vs.length * 8 := by
      intro vs
      induction vs with
      | nil => exact Nat.zero_le 0
      | cons v rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hv : (parityClausesAux (incEdges (benSassonGraph n) v)
              (benSassonCharge n v)).length ≤ 8 := by
            have hl := parityClausesAux_length_le_pow2 (incEdges (benSassonGraph n) v)
              (benSassonCharge n v)
            have hd := benSassonGraph_degree_le_three n v
            exact Nat.le_trans hl (Nat.pow_le_pow_right Nat.two_pos hd)
          omega
    have h1 := hflat (List.finRange (benSassonGraph n).numV)
    rw [List.length_finRange] at h1
    change (List.flatMap (fun v => parityClausesAux (incEdges (benSassonGraph n) v)
      (benSassonCharge n v)) (List.finRange (benSassonGraph n).numV)).length ≤ 8 * bsNumV n
    have hVeq : (benSassonGraph n).numV = bsNumV n := rfl
    omega
  have hsz : cnfSize (benSassonTseitin n) ≤ (benSassonTseitin n).length * 4 := by
    apply cnfSize_le 4
    intro c hc
    have hw := benSassonTseitin_width_le n c hc
    omega
  have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
    dsimp only [bsNumV]; rw [Nat.pow_two]; nlinarith
  have h1 : cnfSize (benSassonTseitin n) ≤ 32 * bsNumV n := by omega
  omega

private theorem benSassonTseitin_rhs_le (n : Nat) (hn : 1 ≤ n) :
    ∃ pi2 : (ac02FregeSystem 6).Proof (benSassonTseitin n),
      (ac02FregeSystem 6).size pi2 + cnfSize (benSassonTseitin n) + bsNumE n + 2 ≤
        2 ^ 26 * (n + 2) ^ 6 := by
  obtain ⟨pi2, _, hsym⟩ := benSassonTseitin_ac02_poly_refutation n hn
  refine ⟨pi2, ?_⟩
  have hc := benSassonTseitin_cnfSize_le n
  have hE : bsNumE n ≤ 3 * (n + 2) ^ 2 := by
    have hm1 : n - 1 ≤ n := Nat.sub_le n 1
    have hmul1 : (n + 1) * (n - 1) ≤ (n + 1) * n := Nat.mul_le_mul_left (n + 1) hm1
    dsimp only [bsNumE]; rw [Nat.pow_two]; nlinarith
  have h2_6 : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 1 ≤ (n + 2) ^ 6 := Nat.pow_pos (by omega)
  dsimp only [ac02FregeSystem]
  omega

/-- **Non-Simulation of Depth-`6` `AC⁰[2]`-Frege by Sequent `AC⁰`-Frege (`[propext, Quot.sound]`):**
For every depth bound `d : Nat`, `ac0PKFregeSystem d` does not `p`-simulate `ac02FregeSystem 6`. -/
theorem ac0PKFrege_cannot_p_simulate_ac02 (d : Nat) :
    ¬ PSimulates (ac0PKFregeSystem d) (ac02FregeSystem 6) := by
  rintro ⟨c, k, hsim⟩
  let E0 := 5 ^ (d + 4)
  let E := 5 ^ (d + 5)
  have hEpos : 1 ≤ E := Nat.pow_pos (by decide)
  let C := c * (2 ^ (26 * k) + 1) + 1
  let K := 6 * E * k
  obtain ⟨m, hmM, _, hbeat⟩ := exists_two_pow_gt_mul_pow_ge (200 * E0 ^ 2) C K
  let n := m ^ E
  have hn_ge : (200 * E0 ^ 2) ^ E ≤ n := Nat.pow_le_pow_left hmM E
  have hn1 : 1 ≤ n := Nat.pow_pos (by omega)
  have hm_root : m ≤ natRoot E n := natRoot_ge_of_pow_le hEpos (Nat.le_refl n)
  obtain ⟨pi2, hpi2⟩ := benSassonTseitin_rhs_le n hn1
  obtain ⟨π, hπ⟩ := hsim (n := bsNumE n) (cnf := benSassonTseitin n) pi2
  have hlb := (ac0Frege_tseitin_exponential_lower_bound d n hn_ge π).2
  have hrhs : (ac02FregeSystem 6).size pi2 + cnfSize (benSassonTseitin n) + bsNumE n + 2 ≤
      2 ^ 26 * (n + 2) ^ 6 := hpi2
  have hpow_rhs :
      ((ac02FregeSystem 6).size pi2 + cnfSize (benSassonTseitin n) + bsNumE n + 2) ^ k ≤
        (2 ^ 26 * (n + 2) ^ 6) ^ k :=
    Nat.pow_le_pow_left hrhs k
  have hn2_le : n + 2 ≤ (m + 2) ^ E := by
    have hpos : ∀ a b t : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ t → a ^ t + b ^ t ≤ (a + b) ^ t := by
      intro a b t ha hb ht
      induction t with
      | zero => omega
      | succ e ih =>
          by_cases he : e = 0
          · subst he; simp
          · have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
            have hdist : (a + b) ^ e * (a + b) = (a + b) ^ e * a + (a + b) ^ e * b := by ring
            have hmul1 : a ^ e * a ≤ (a + b) ^ e * a :=
              Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega) e)
            have hmul2 : b ^ e * b ≤ (a + b) ^ e * b :=
              Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega) e)
            omega
    have hbi2 := hpos m 2 E (by omega) (by decide) hEpos
    have h2E : 2 ≤ 2 ^ E := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ E := Nat.pow_le_pow_right Nat.two_pos hEpos
    dsimp only [n]
    omega
  have hpoly : c * (2 ^ 26 * (n + 2) ^ 6) ^ k ≤ C * (m + 2) ^ K := by
    have h1 : (2 ^ 26 * (n + 2) ^ 6) ^ k = (2 ^ 26) ^ k * ((n + 2) ^ 6) ^ k :=
      Nat.mul_pow _ _ _
    have h2 : (2 ^ 26) ^ k = 2 ^ (26 * k) := (Nat.pow_mul 2 26 k).symm
    have h3 : ((n + 2) ^ 6) ^ k ≤ (((m + 2) ^ E) ^ 6) ^ k :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hn2_le 6) k
    have h4 : (((m + 2) ^ E) ^ 6) ^ k = (m + 2) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      dsimp only [K]
      ring_nf
    have hc_le : c * 2 ^ (26 * k) ≤ C := by
      dsimp only [C]
      have h1' : 2 ^ (26 * k) ≤ 2 ^ (26 * k) + 1 := Nat.le_succ _
      have h2' := Nat.mul_le_mul_left c h1'
      omega
    calc c * (2 ^ 26 * (n + 2) ^ 6) ^ k
        = c * (2 ^ (26 * k) * ((n + 2) ^ 6) ^ k) := by rw [h1, h2]
      _ ≤ (c * 2 ^ (26 * k)) * (m + 2) ^ K := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (h4 ▸ h3)
      _ ≤ C * (m + 2) ^ K := Nat.mul_le_mul_right _ hc_le
  have hup : 2 ^ natRoot E n ≤ C * (m + 2) ^ K :=
    Nat.le_trans hlb (Nat.le_trans hπ (Nat.le_trans (Nat.mul_le_mul_left c hpow_rhs) hpoly))
  have hlow : 2 ^ m ≤ 2 ^ natRoot E n := Nat.pow_le_pow_right Nat.two_pos hm_root
  omega

/-- **Non-Simulation of Depth-`6` `AC⁰[2]`-Frege by Hilbert `AC⁰`-Frege (`[propext, Quot.sound]`):**
For every depth bound `d : Nat`, `ac0FregeSystem d` does not `p`-simulate `ac02FregeSystem 6`. -/
theorem ac0Frege_cannot_p_simulate_ac02 (d : Nat) :
    ¬ PSimulates (ac0FregeSystem d) (ac02FregeSystem 6) := by
  intro hsim
  have hcomp : PSimulates (ac0PKFregeSystem d) (ac02FregeSystem 6) := by
    obtain ⟨c1, k1, hs1⟩ := ac0PKFrege_p_simulates_ac0Frege d
    obtain ⟨c2, k2, hs2⟩ := hsim
    refine ⟨c1 * (c2 + 1) ^ k1, k1 * (max k2 1) + k1, fun {n cnf} π => ?_⟩
    obtain ⟨pi1, hpi1⟩ := hs2 π
    obtain ⟨pi0, hpi0⟩ := hs1 pi1
    refine ⟨pi0, ?_⟩
    let U := (ac02FregeSystem 6).size π + cnfSize cnf + n + 2
    have hU1 : 1 ≤ U := by dsimp only [U]; omega
    let K2 := max k2 1
    have hK2pos : 1 ≤ K2 := Nat.le_max_right k2 1
    have hUk2 : U ^ k2 ≤ U ^ K2 := Nat.pow_le_pow_right hU1 (Nat.le_max_left k2 1)
    have hU1K2 : U ≤ U ^ K2 := Nat.le_self_pow (by omega) U
    have hcU : c2 * U ^ k2 ≤ c2 * U ^ K2 := Nat.mul_le_mul_left c2 hUk2
    have hpi1_U : (ac0FregeSystem d).size pi1 ≤ c2 * U ^ k2 := hpi1
    have hcnf_U : cnfSize cnf + n + 2 ≤ U := by dsimp only [U]; omega
    have hinner : (ac0FregeSystem d).size pi1 + cnfSize cnf + n + 2 ≤ (c2 + 1) * U ^ K2 := by
      have hadd := Nat.add_mul c2 1 (U ^ K2); omega
    have hpow := Nat.pow_le_pow_left hinner k1
    have hmul := Nat.mul_le_mul_left c1 hpow
    have hrew : c1 * ((c2 + 1) * U ^ K2) ^ k1 = c1 * (c2 + 1) ^ k1 * U ^ (K2 * k1) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    have hUk1 : U ^ (K2 * k1) ≤ U ^ (k1 * K2 + k1) := by
      apply Nat.pow_le_pow_right hU1; rw [Nat.mul_comm]; omega
    exact Nat.le_trans hpi0 (Nat.le_trans hmul (by rw [hrew]; exact Nat.mul_le_mul_left _ hUk1))
  exact ac0PKFrege_cannot_p_simulate_ac02 d hcomp

/-- **Unconditional Separation `AC⁰`-Frege `⊊_p` `AC⁰[2]`-Frege (`[propext, Quot.sound]`):**
1. For every `d ≥ 6`, `StrictPSimulates (ac02FregeSystem d) (ac0FregeSystem d)`.
2. For every `d : Nat`, `ac02FregeSystem (max d 6)` strictly `p`-dominates `ac0FregeSystem d`,
   while neither `ac0FregeSystem d` nor `ac0PKFregeSystem d` `p`-simulates `ac02FregeSystem 6`. -/
theorem ac02Frege_strictly_p_dominates_ac0Frege :
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac02FregeSystem d) (ac0FregeSystem d)) ∧
    (∀ d : Nat,
      StrictPSimulates (ac02FregeSystem (max d 6)) (ac0FregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (ac02FregeSystem 6)) := by
  refine ⟨fun d hd => ⟨ac02_p_simulates_ac0Frege d, fun hback => ?_⟩,
    fun d => ⟨⟨ac02_p_simulates_ac0Frege_mono (Nat.le_max_left d 6), fun hback => ?_⟩,
      ac0PKFrege_cannot_p_simulate_ac02 d⟩⟩
  · have h6 : PSimulates (ac0FregeSystem d) (ac02FregeSystem 6) := by
      obtain ⟨c, k, hs⟩ := hback
      refine ⟨c, k, fun {n cnf} π => hs ⟨π.proof, Nat.le_trans π.depth_le hd⟩⟩
    exact ac0Frege_cannot_p_simulate_ac02 d h6
  · have h6 : PSimulates (ac0FregeSystem d) (ac02FregeSystem 6) := by
      obtain ⟨c, k, hs⟩ := hback
      refine ⟨c, k, fun {n cnf} π => hs ⟨π.proof, Nat.le_trans π.depth_le (Nat.le_max_right d 6)⟩⟩
    exact ac0Frege_cannot_p_simulate_ac02 d h6

/-- **Master `AC⁰` vs. `AC⁰[2]`-Frege Tseitin Separation Synthesis (`[propext, Quot.sound]`):**
Packages the exponential `AC⁰`-Frege `Tseitin` lower bound (both sequent `PK` and Hilbert),
polynomial depth-`6` `AC⁰[2]`-Frege refutations of `benSassonTseitin n`, and strict `p`-domination
`AC⁰`-Frege `⊊_p` `AC⁰[2]`-Frege. -/
theorem ac02_vs_ac0_tseitin_separation :
    (∀ (d n : Nat), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
      ∀ (π : AC0FregeDerivation (benSassonTseitin n) d ⟨[], []⟩),
        4 ≤ natRoot (5 ^ (d + 5)) n ∧ 2 ^ (natRoot (5 ^ (d + 5)) n) ≤ π.symbolSize) ∧
    (∀ (d n : Nat), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
      ∀ (π : AC0BoundedProof (benSassonTseitin n) d),
        4 ≤ natRoot (5 ^ (d + 5)) n ∧
        2 ^ (natRoot (5 ^ (d + 5)) n) ≤ 512 * (π.proof.proof.symbolSize + 2) ^ 3) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∃ π : AC02BoundedProof (benSassonTseitin n) 6,
        π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4 ∧
        π.proof.symbolSize ≤ 2 ^ 25 * (n + 2) ^ 6) ∧
    ((∀ d : Nat, 6 ≤ d → StrictPSimulates (ac02FregeSystem d) (ac0FregeSystem d)) ∧
     (∀ d : Nat,
       StrictPSimulates (ac02FregeSystem (max d 6)) (ac0FregeSystem d) ∧
       ¬ PSimulates (ac0PKFregeSystem d) (ac02FregeSystem 6))) :=
  ⟨ac0Frege_tseitin_exponential_lower_bound,
   ac0Frege_tseitin_hilbert_lower_bound,
   benSassonTseitin_ac02_poly_refutation,
   ac02Frege_strictly_p_dominates_ac0Frege⟩

end PNP.AC0FregeTseitinSeparations
