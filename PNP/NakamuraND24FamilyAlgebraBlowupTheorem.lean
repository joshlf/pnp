/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.NakamuraND24ZDDCore
import PNP.NakamuraND24PermChebyshevLB

/-!
# Nakamura–Nishino–Denzumi (`2024`) Order-Independent Family-Algebra Blowup Theorems (`7–12`)

This module proves that every single one of the **15 non-trivial ZDD family-algebra operations**
in Nakamura, Nishino, and Denzumi (ISAAC 2024) causes **exponential blow-up independent of variable
ordering**:

- For each of the 15 operations (`Theorems 7–12`), explicit polynomial-size ZDDs (and OBDDs)
  under a shared variable ordering `π₀` are constructed via `LinearNetwork` (`Lemma 15`) and
  `compileListZDD`, whose operation output has exponential ZDD and OBDD size under **every**
  variable ordering `πN` (`2 ^ Ω(...)`), transferred via conditioning (`condZDD` / `projZDD`) and
  BDD restriction (`bddRestrict` / `projOBDD`) to `H_m` (`Theorem 4`), `evalPair m`, and `P_m`
  (`Theorem 6`).
- Includes the repaired **`Theorem 12` (`F_m^♯ ∩ C_m = P_m`)** for `famMinHit`, the explicit
  `m = 3` refutation witness `{'y1', 'y2', 'y6', 'y9'}` (rows `[1,1,0], [0,0,1], [0,0,1]`)
  showing why unguarded `F_m^♯ = P_m` fails, `F_2^♯` verification, the `n = 1` `Lemma 2` negative
  control `zddSize ({∅}) = 1 < 3 = obddSize ({∅})`, and small `m = 2` `decide` witnesses.
-/

namespace PNP.NakamuraND24FamilyAlgebraBlowupTheorem

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.NakamuraND24ZDDCore
open PNP.NakamuraND24PermChebyshevLB

/-! ## Section 2: Explicit-List ZDD Compiler (`compileListZDD`) & Linear-Network Gadgets -/

/-- Agreement of set `S` with assignment `x` on all variables of `π`-rank `≥ r`. -/
abbrev agreeAbove {n : Nat} (π : Equiv.Perm (Fin n)) (r : Nat) (S : Finset (Fin n))
    (x : Fin n → Bool) : Prop :=
  ∀ j : Fin n, r ≤ (π.symm j).val → (j ∈ S ↔ x j = true)

/-- Equivalence between `agreeAbove π 0 S x` and `S = supportSet x`. -/
theorem agreeAbove_zero_iff {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : Fin n → Bool) : agreeAbove π 0 S x ↔ S = supportSet x := by
  unfold agreeAbove
  simp only [Nat.zero_le, forall_true_left, supportSet, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Recursive trie compiler inserting a finite list of subsets into an append-only ZDD table. -/
def compileListAux {n : Nat} (π : Equiv.Perm (Fin n)) :
    (r : Nat) → (_hr : r ≤ n) → List (Finset (Fin n)) → List (BDDNode n) →
      (List (BDDNode n) × Nat)
  | r, hr, L, tbl =>
    if hL : L = [] then (tbl, 0)
    else if hrn : r = n then (tbl, 1)
    else
      have hlt : r < n := Nat.lt_of_le_of_ne hr hrn
      let v := π ⟨r, hlt⟩
      let L_lo := L.filter (fun S => decide (v ∉ S))
      let L_hi := L.filter (fun S => decide (v ∈ S))
      let res1 := compileListAux π (r + 1) hlt L_lo tbl
      let res2 := compileListAux π (r + 1) hlt L_hi res1.1
      (res2.1 ++ [.branch v res1.2 res2.2], res2.1.length)
termination_by r => n - r

/-- Explicit ZDD representing `supportSet x ∈ L` for any `L : List (Finset (Fin n))` under any
variable ordering `π : Equiv.Perm (Fin n)`, with size `≤ 2 + L.length * n`. -/
def compileListZDD {n : Nat} (π : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) : ZDD n :=
  let res := compileListAux π 0 (Nat.zero_le n) L [.sink false, .sink true]
  ⟨res.1, res.2⟩

private theorem list_filter_partition_len {α : Type*} (p : α → Bool) :
    ∀ (L : List α), (L.filter (fun x => !p x)).length + (L.filter p).length = L.length
  | [] => rfl
  | x :: xs => by
    have ih := list_filter_partition_len p xs
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem compileListAux_spec {n : Nat} (π : Equiv.Perm (Fin n)) :
    ∀ (d r : Nat) (hr : r ≤ n) (_hd : n - r ≤ d)
      (L : List (Finset (Fin n))) (tbl : List (BDDNode n)),
      2 ≤ tbl.length → tbl[0]? = some (.sink false) → tbl[1]? = some (.sink true) →
      WellOrderedNodes π tbl →
      let res := compileListAux π r hr L tbl
      (∃ extra, res.1 = tbl ++ extra) ∧
      res.1.length ≤ tbl.length + L.length * (n - r) ∧
      WellOrderedNodes π res.1 ∧
      res.2 < res.1.length ∧
      r ≤ idxRank π res.1 res.2 ∧
      (∀ x : Fin n → Bool,
        evalZDDNodeAt π res.1 r res.2 x = decide (∃ S ∈ L, agreeAbove π r S x))
  | 0, r, hr, hd, L, tbl, hlen, h0, h1, hwo => by
    have hrn : r = n := by omega
    have hres : compileListAux π r hr L tbl = (tbl, if L = [] then 0 else 1) := by
      unfold compileListAux
      by_cases hL : L = [] <;> simp [hL, hrn]
    rw [hres]; dsimp only
    by_cases hL : L = []
    · simp only [hL, ↓reduceIte]
      refine ⟨⟨[], by simp⟩, by omega, hwo, by omega, ?_, fun x => ?_⟩
      · rw [idxRank, h0]; exact hr
      · rw [evalZDDNodeAt_sink π tbl h0 x, Bool.and_false]; simp
    · simp only [hL, ↓reduceIte]
      refine ⟨⟨[], by simp⟩, by omega, hwo, by omega, ?_, fun x => ?_⟩
      · rw [idxRank, h1]; exact hr
      · rw [evalZDDNodeAt_sink π tbl h1 x, hrn, zerosInRange_of_le π (le_rfl) x, Bool.true_and]
        symm; rw [decide_eq_true_eq]
        cases L with
        | nil => contradiction
        | cons S _ =>
          refine ⟨S, by simp, fun j _ => ?_⟩
          have := (π.symm j).isLt; omega
  | d + 1, r, hr, hd, L, tbl, hlen, h0, h1, hwo => by
    by_cases hL : L = []
    · have hres : compileListAux π r hr L tbl = (tbl, 0) := by unfold compileListAux; simp [hL]
      rw [hres]; dsimp only
      refine ⟨⟨[], by simp⟩, by omega, hwo, by omega, ?_, fun x => ?_⟩
      · rw [idxRank, h0]; exact hr
      · rw [evalZDDNodeAt_sink π tbl h0 x, Bool.and_false]; rw [hL]; simp
    · by_cases hrn : r = n
      · have hres : compileListAux π r hr L tbl = (tbl, 1) := by
          unfold compileListAux; simp [hL, hrn]
        rw [hres]; dsimp only
        refine ⟨⟨[], by simp⟩, by omega, hwo, by omega, ?_, fun x => ?_⟩
        · rw [idxRank, h1]; exact hr
        · rw [evalZDDNodeAt_sink π tbl h1 x, hrn, zerosInRange_of_le π (le_rfl) x, Bool.true_and]
          symm; rw [decide_eq_true_eq]
          cases L with
          | nil => contradiction
          | cons S _ =>
            refine ⟨S, by simp, fun j _ => ?_⟩
            have := (π.symm j).isLt; omega
      · have hlt : r < n := Nat.lt_of_le_of_ne hr hrn
        let v := π ⟨r, hlt⟩
        let L_lo := L.filter (fun S => decide (v ∉ S))
        let L_hi := L.filter (fun S => decide (v ∈ S))
        have hres : compileListAux π r hr L tbl =
            let res1 := compileListAux π (r + 1) hlt L_lo tbl
            let res2 := compileListAux π (r + 1) hlt L_hi res1.1
            (res2.1 ++ [.branch v res1.2 res2.2], res2.1.length) := by
          conv_lhs => unfold compileListAux; simp only [hL, ↓reduceDIte, hrn]; rfl
        rw [hres]; dsimp only
        obtain ⟨⟨e1, he1⟩, hlen1, hwo1, hrt1, hrk1, hev1⟩ :=
          compileListAux_spec π d (r + 1) hlt (by omega) L_lo tbl hlen h0 h1 hwo
        set res1 := compileListAux π (r + 1) hlt L_lo tbl
        have hlen1' : 2 ≤ res1.1.length := by rw [he1, List.length_append]; omega
        have h01 : res1.1[0]? = some (.sink false) := by
          rw [he1, List.getElem?_append_left (by omega)]; exact h0
        have h11 : res1.1[1]? = some (.sink true) := by
          rw [he1, List.getElem?_append_left (by omega)]; exact h1
        obtain ⟨⟨e2, he2⟩, hlen2, hwo2, hrt2, hrk2, hev2⟩ :=
          compileListAux_spec π d (r + 1) hlt (by omega) L_hi res1.1 hlen1' h01 h11 hwo1
        set res2 := compileListAux π (r + 1) hlt L_hi res1.1
        set tbl' := res2.1 ++ [.branch v res1.2 res2.2]
        have hlen_split : L_lo.length + L_hi.length = L.length := by
          simpa [L_lo, L_hi] using list_filter_partition_len (fun S => decide (v ∈ S)) L
        have hL_pos : 1 ≤ L.length := by
          cases L with | nil => contradiction | cons _ _ => simp
        have hlen_eq : res1.1.length ≤ tbl.length + L_lo.length * (n - (r + 1)) := hlen1
        have hlen_eq2 : res2.1.length ≤ res1.1.length + L_hi.length * (n - (r + 1)) := hlen2
        have hlen' : tbl'.length ≤ tbl.length + L.length * (n - r) := by
          have hsub : n - r = (n - (r + 1)) + 1 := by omega
          have hmul : 1 + (L_lo.length * (n - (r + 1)) + L_hi.length * (n - (r + 1))) ≤
              L.length * (n - r) := by
            rw [← Nat.add_mul, hlen_split, hsub, Nat.mul_add, Nat.mul_one]; omega
          simp only [tbl', List.length_append, List.length_singleton]
          omega
        have hrt1_2 : res1.2 < res2.1.length := by
          rw [he2, List.length_append]; omega
        have hrk1_2 : r + 1 ≤ idxRank π res2.1 res1.2 := by
          rw [he2, idxRank_append_of_lt π res1.1 e2 hrt1]; exact hrk1
        have hwo' : WellOrderedNodes π tbl' := fun u hu w l r' hnd => by
          by_cases hu2 : u < res2.1.length
          · rw [List.getElem_append_left hu2] at hnd
            have hc := hwo2 u hu2 w l r' hnd
            rw [idxRank_append_of_lt π res2.1 _ hc.1, idxRank_append_of_lt π res2.1 _ hc.2.1]
            exact ⟨by simp [tbl']; omega, by simp [tbl']; omega, hc.2.2.1, hc.2.2.2⟩
          · have hu_eq : u = res2.1.length := by
              simp only [tbl', List.length_append, List.length_singleton] at hu; omega
            subst hu_eq
            rw [List.getElem_append_right (le_rfl)] at hnd
            simp only [List.getElem_singleton, BDDNode.branch.injEq] at hnd
            rcases hnd with ⟨rfl, rfl, rfl⟩
            rw [idxRank_append_of_lt π res2.1 _ hrt1_2, idxRank_append_of_lt π res2.1 _ hrt2]
            have hrkv : (π.symm v).val = r := by dsimp [v]; simp
            exact ⟨by simp [tbl']; omega, by simp [tbl']; omega, by omega, by omega⟩
        have hrt' : res2.1.length < tbl'.length := by simp [tbl']
        have hrk' : r ≤ idxRank π tbl' res2.1.length := by
          rw [idxRank_getElem π tbl' res2.1.length hrt']
          have hget : tbl'[res2.1.length] = .branch v res1.2 res2.2 := by
            dsimp [tbl']; rw [List.getElem_append_right (le_rfl)]; simp
          rw [hget]; simp [nodeRank, v]
        have hev' : ∀ x : Fin n → Bool,
            evalZDDNodeAt π tbl' r res2.1.length x = decide (∃ S ∈ L, agreeAbove π r S x) := by
          intro x
          have hget : tbl'[res2.1.length]? = some (.branch v res1.2 res2.2) := by
            dsimp [tbl']; rw [List.getElem?_append_right (le_rfl)]; simp
          have hrk_eq : idxRank π tbl' res2.1.length = r := by
            rw [idxRank_getElem π tbl' res2.1.length hrt']
            have hg : tbl'[res2.1.length] = .branch v res1.2 res2.2 := by
              dsimp [tbl']; rw [List.getElem_append_right (le_rfl)]; simp
            rw [hg]; simp [nodeRank, v]
          unfold evalZDDNodeAt
          rw [hrk_eq, zerosInRange_of_le π (le_rfl) x, Bool.true_and, evalZDDLocal_branch hwo' hget x]
          have hv_rk : (π.symm v).val = r := by dsimp [v]; simp
          rw [hv_rk]
          cases hx : x v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have happ : tbl' = res1.1 ++ (e2 ++ [.branch v res1.2 res2.2]) := by
              dsimp [tbl']; rw [he2, List.append_assoc]
            rw [happ, evalZDDNodeAt_append _ hwo1 hrt1 x, hev1 x]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨S, hS, hag⟩
              simp only [L_lo, List.mem_filter, decide_eq_true_eq] at hS
              refine ⟨S, hS.1, fun j hj => ?_⟩
              by_cases hjr : (π.symm j).val = r
              · have hjv : j = v := by
                  apply π.symm.injective; apply Fin.ext; rw [hv_rk]; exact hjr
                subst hjv; simp [hx, hS.2]
              · exact hag j (by omega)
            · rintro ⟨S, hS, hag⟩
              have hvS : v ∉ S := by
                have := (hag v (by omega)).mp
                intro hmem; have := this hmem; rw [hx] at this; cases this
              refine ⟨S, ?_, fun j hj => hag j (by omega)⟩
              simp only [L_lo, List.mem_filter, decide_eq_true_eq]; exact ⟨hS, hvS⟩
          · simp only [↓reduceIte]
            dsimp [tbl']
            rw [evalZDDNodeAt_append [.branch v res1.2 res2.2] hwo2 hrt2 x, hev2 x]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨S, hS, hag⟩
              simp only [L_hi, List.mem_filter, decide_eq_true_eq] at hS
              refine ⟨S, hS.1, fun j hj => ?_⟩
              by_cases hjr : (π.symm j).val = r
              · have hjv : j = v := by
                  apply π.symm.injective; apply Fin.ext; rw [hv_rk]; exact hjr
                subst hjv; simp [hx, hS.2]
              · exact hag j (by omega)
            · rintro ⟨S, hS, hag⟩
              have hvS : v ∈ S := (hag v (by omega)).mpr hx
              refine ⟨S, ?_, fun j hj => hag j (by omega)⟩
              simp only [L_hi, List.mem_filter, decide_eq_true_eq]; exact ⟨hS, hvS⟩
        refine ⟨⟨e1 ++ e2 ++ [.branch v res1.2 res2.2], by
            dsimp [tbl']; rw [he2, he1]; simp only [List.append_assoc]⟩,
          hlen', hwo', hrt', hrk', hev'⟩

/-- `L` sets yield a well-ordered `ZDD n` under EVERY ordering `π` with size `≤ 2 + L.length * n`. -/
theorem compileListZDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) :
    WellOrderedZDD π (compileListZDD π L) ∧
    (∀ x : Fin n → Bool, evalZDD π (compileListZDD π L) x = decide (supportSet x ∈ L)) ∧
    (compileListZDD π L).size ≤ 2 + L.length * n := by
  have hbase_wo : WellOrderedNodes π [.sink false, .sink true] := by
    intro u hu _ _ _ hnd
    have hu2 : u < 2 := by simpa using hu
    match u with | 0 | 1 => simp at hnd | _ + 2 => omega
  have hs := compileListAux_spec π n 0 (Nat.zero_le n) (le_rfl) L [.sink false, .sink true]
    (by simp) rfl rfl hbase_wo
  rcases hs with ⟨_, hlen, hwo, hrt, _, hev⟩
  refine ⟨⟨hrt, hwo⟩, fun x => ?_, ?_⟩
  · unfold evalZDD evalZDDNode compileListZDD
    rw [hev x]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨S, hS, hag⟩
      rw [agreeAbove_zero_iff] at hag
      subst hag; exact hS
    · intro hx
      exact ⟨supportSet x, hx, (agreeAbove_zero_iff π (supportSet x) x).mpr rfl⟩
  · simpa [compileListZDD, ZDD.size] using hlen

/-! ### Parameterized Selector (`selectorNet`) and Complement-Pair (`pairNet`) Linear Networks -/

-- Packed state encoding for `selectorNet`: `(sel : Fin (m + 2), wt : Fin (m + 1), bit : Bool)`.
private def encSel (m : Nat) (sel wt : Nat) (bit : Bool) : Fin ((m + 2) * (m + 1) * 2) :=
  ⟨min (sel * (m + 1) + wt) ((m + 2) * (m + 1) - 1) * 2 + (if bit then 1 else 0), by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hm2 : 1 ≤ m + 2 := Nat.succ_pos (m + 1)
    have hmul : 1 ≤ (m + 2) * (m + 1) := Nat.mul_pos hm2 hm1
    have hmin : min (sel * (m + 1) + wt) ((m + 2) * (m + 1) - 1) ≤ (m + 2) * (m + 1) - 1 :=
      Nat.min_le_right _ _
    cases bit <;> dsimp <;> omega⟩

private def decSelSel (m : Nat) (s : Fin ((m + 2) * (m + 1) * 2)) : Nat :=
  (s.val / 2) / (m + 1)

private def decSelWt (m : Nat) (s : Fin ((m + 2) * (m + 1) * 2)) : Nat :=
  (s.val / 2) % (m + 1)

private def decSelBit {m : Nat} (s : Fin ((m + 2) * (m + 1) * 2)) : Bool := (s.val % 2 == 1)

private theorem encSel_bounds {m sel wt : Nat} (hs : sel < m + 2) (hw : wt < m + 1) :
    sel * (m + 1) + wt ≤ (m + 2) * (m + 1) - 1 := by
  have h1 : sel * (m + 1) + wt < (sel + 1) * (m + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (sel + 1) * (m + 1) ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_right (m + 1) hs
  omega

private theorem encSel_val {m sel wt : Nat} {bit : Bool} (hs : sel < m + 2) (hw : wt < m + 1) :
    (encSel m sel wt bit).val = (sel * (m + 1) + wt) * 2 + (if bit then 1 else 0) := by
  dsimp [encSel]; rw [Nat.min_eq_left (encSel_bounds hs hw)]

private theorem decSel_encSel {m sel wt : Nat} {bit : Bool} (hs : sel < m + 2) (hw : wt < m + 1) :
    decSelSel m (encSel m sel wt bit) = sel ∧
    decSelWt m (encSel m sel wt bit) = wt ∧
    decSelBit (encSel m sel wt bit) = bit := by
  have hval := encSel_val (bit := bit) hs hw
  dsimp only [decSelSel, decSelWt, decSelBit]
  rw [hval]
  set q := sel * (m + 1) + wt
  have hdiv2 : (q * 2 + (if bit then 1 else 0)) / 2 = q := by
    cases bit <;> dsimp <;> omega
  have hmod2 : ((q * 2 + (if bit then 1 else 0)) % 2 == 1) = bit := by
    cases bit <;> simp
  rw [hdiv2, hmod2]
  have hq_div : q / (m + 1) = sel := by
    dsimp [q]; rw [Nat.mul_comm sel (m + 1), Nat.mul_add_div (Nat.succ_pos m),
      Nat.div_eq_of_lt hw, Nat.add_zero]
  have hq_mod : q % (m + 1) = wt := by
    dsimp [q]; rw [Nat.mul_comm sel (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  exact ⟨hq_div, hq_mod, rfl⟩

-- State transition on a selector `Y` variable at position `r : Nat` (`yCo` negates bit).
private def stepYState (m : Nat) (yCo : Bool) (r sel : Nat) (b : Bool) : Nat :=
  let hit := if yCo then !b else b
  if sel = m + 1 then m + 1
  else if hit then (if sel = m then r else m + 1)
  else sel

/-- Parameterized `2 * m` LinearNetwork (`Y` at `0..m-1`, `X` at `m..2*m-1`) covering
`E_m` (`yCo=false, op=0`), `F_meet` (`yCo=true, op=0`), `F_quot` (`yCo=false, op=1`),
and `F_rem` (`yCo=false, op=2`). -/
def selectorNet (m : Nat) (yCo : Bool) (op : Fin 3) :
    LinearNetwork (2 * m) (Equiv.refl (Fin (2 * m))) where
  cap _ := (m + 2) * (m + 1) * 2
  cap_pos _ := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by decide)
  init := encSel m m 0 false
  step k s b :=
    let sel := decSelSel m s
    let wt := decSelWt m s
    let bit := decSelBit s
    if k.val < m then
      encSel m (stepYState m yCo k.val sel b) 0 false
    else
      let i := k.val - m
      let wt' := if b then min (wt + 1) m else wt
      let bit' := if b && i = sel then true else bit
      encSel m sel wt' bit'
  accept s :=
    let sel := decSelSel m s
    let wt := decSelWt m s
    let bit := decSelBit s
    if sel = m + 1 then false
    else match op with
    | 0 => decide (sel < m ∧ wt = sel + 1 ∧ bit = true)
    | 1 => decide (sel < m ∧ 0 < wt ∧ (wt = sel + 1 → bit = true))
    | 2 => decide (sel = m ∨ (sel < m ∧ (wt = 0 ∨ (wt = sel + 1 → bit = false))))

/-- Evaluates the exact Boolean predicate of `selectorNet m yCo op` without network overhead. -/
def evalSelectorSpec (m : Nat) (yCo : Bool) (op : Fin 3) (z : Fin (2 * m) → Bool) : Bool :=
  let Yset := Finset.univ.filter fun k : Fin m =>
    if yCo then z ⟨k.val, by omega⟩ = false else z ⟨k.val, by omega⟩ = true
  let Xset := Finset.univ.filter fun i : Fin m => z ⟨m + i.val, by omega⟩ = true
  let wt := Xset.card
  match op with
  | 0 => decide (∃ k : Fin m, Yset = {k} ∧ wt = k.val + 1 ∧ k ∈ Xset)
  | 1 => decide (∃ k : Fin m, Yset = {k} ∧ 0 < wt ∧ (wt = k.val + 1 → k ∈ Xset))
  | 2 => decide (Yset = ∅ ∨ ∃ k : Fin m, Yset = {k} ∧ (wt = 0 ∨ (wt = k.val + 1 → k ∉ Xset)))

/-- Simple `cap = 4` LinearNetwork on `m + 2 * m` variables testing `Y = Y_all` (`allY=true`)
or `Y = ∅` (`allY=false`) and `∀ i, x_i = !x'_i`. -/
def pairBaseNet (m : Nat) (allY : Bool) :
    LinearNetwork (m + 2 * m) (Equiv.refl (Fin (m + 2 * m))) where
  cap _ := 4
  cap_pos _ := by decide
  init := ⟨0, by decide⟩
  step k s b :=
    if k.val < m then
      if s.val < 2 && b == allY then s else ⟨2, by decide⟩
    else if s.val = 2 then ⟨2, by decide⟩
    else if (k.val - m) % 2 = 0 then
      if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    else
      if b == (s.val == 0) then ⟨0, by decide⟩ else ⟨2, by decide⟩
  accept s := decide (s.val = 0)

/-- Evaluates the exact Boolean predicate of `pairBaseNet m allY`. -/
def evalPairBaseSpec (m : Nat) (allY : Bool) (z : Fin (m + 2 * m) → Bool) : Bool :=
  decide ((∀ k : Fin m, z ⟨k.val, by omega⟩ = allY) ∧
    (∀ i : Fin m, z ⟨m + 2 * i.val, by omega⟩ = !(z ⟨m + 2 * i.val + 1, by omega⟩)))

/-- Parameterized `m + 2 * m` LinearNetwork (`Y` at `0..m-1`, pairs `(x_i, x'_i)` at `m..3m-1`).
- `yMode = 0`: `Y = {y_k}`; `yMode = 1`: `Y = ∅ ∨ Y = {y_k}`; `yMode = 2`: `Y = Y_all ∨ Y = Y_all \ {y_k}`.
- `op = 0`: `sel < m ∧ wt = sel + 1 ∧ bit = true`;
  `op = 1`: `sel = m ∨ (sel < m ∧ (wt = 0 ∨ (wt = sel + 1 ∧ !bit)))`.
- `flipCount = false` counts/tests `x_i`; `flipCount = true` counts/tests `x'_i`. -/
def pairNet (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool) :
    LinearNetwork (m + 2 * m) (Equiv.refl (Fin (m + 2 * m))) where
  cap _ := (m + 2) * (m + 1) * 2 * 2
  cap_pos _ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by decide))
    (by decide)
  init := ⟨(encSel m m 0 false).val * 2, by
    have := (encSel m m 0 false).isLt; omega⟩
  step k s b :=
    let base : Fin ((m + 2) * (m + 1) * 2) := ⟨s.val / 2, by have := s.isLt; omega⟩
    let prevX := (s.val % 2 == 1)
    let sel := decSelSel m base
    let wt := decSelWt m base
    let bit := decSelBit base
    if k.val < m then
      let yCo := (yMode == 2)
      ⟨(encSel m (stepYState m yCo k.val sel b) 0 false).val * 2, by
        have := (encSel m (stepYState m yCo k.val sel b) 0 false).isLt; omega⟩
    else
      let d := k.val - m
      let i := d / 2
      if d % 2 = 0 then
        let wt' := if !flipCount && b then min (wt + 1) m else wt
        let bit' := if !flipCount && b && i = sel then true else bit
        ⟨(encSel m sel wt' bit').val * 2 + (if b then 1 else 0), by
          have := (encSel m sel wt' bit').isLt; cases b <;> dsimp <;> omega⟩
      else
        let okPair := (b != prevX)
        let sel' := if okPair then sel else m + 1
        let wt' := if flipCount && b then min (wt + 1) m else wt
        let bit' := if flipCount && b && i = sel' then true else bit
        ⟨(encSel m sel' wt' bit').val * 2, by
          have := (encSel m sel' wt' bit').isLt; omega⟩
  accept s :=
    let base : Fin ((m + 2) * (m + 1) * 2) := ⟨s.val / 2, by have := s.isLt; omega⟩
    let sel := decSelSel m base
    let wt := decSelWt m base
    let bit := decSelBit base
    if sel = m + 1 then false
    else match op with
    | 0 => decide (yMode = 0) && decide (sel < m ∧ wt = sel + 1 ∧ bit = true)
    | 1 => decide (sel = m ∧ yMode ≠ 0) ||
        decide (sel < m ∧ (wt = 0 ∨ (wt = sel + 1 ∧ bit = false)))

/-- Evaluates the exact Boolean predicate of `pairNet m yMode op flipCount`. -/
def evalPairNetSpec (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool)
    (z : Fin (m + 2 * m) → Bool) : Bool :=
  let yCo := (yMode == 2)
  let Yset := Finset.univ.filter fun k : Fin m =>
    if yCo then z ⟨k.val, by omega⟩ = false else z ⟨k.val, by omega⟩ = true
  let pairsOk := ∀ i : Fin m, z ⟨m + 2 * i.val, by omega⟩ = !(z ⟨m + 2 * i.val + 1, by omega⟩)
  let Xset := Finset.univ.filter fun i : Fin m =>
    (if flipCount then z ⟨m + 2 * i.val + 1, by omega⟩ else z ⟨m + 2 * i.val, by omega⟩) = true
  let wt := Xset.card
  decide pairsOk && match op with
  | 0 => decide (yMode = 0) && decide (∃ k : Fin m, Yset = {k} ∧ wt = k.val + 1 ∧ k ∈ Xset)
  | 1 => decide ((yMode ≠ 0 ∧ Yset = ∅) ∨
      ∃ k : Fin m, Yset = {k} ∧ (wt = 0 ∨ (wt = k.val + 1 ∧ k ∉ Xset)))

/-! ### Exact Evaluation Proofs for `selectorNet`, `pairBaseNet`, and `pairNet` -/

private theorem runFrom_step_cast {N : Nat} {π : Equiv.Perm (Fin N)}
    (net : LinearNetwork N π) {k : Nat} (hk : k ≤ N) (hlt : k < N)
    (s : Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩)) (z : Fin N → Bool) :
    net.runFrom k hk s z =
      net.runFrom (k + 1) hlt (net.step ⟨k, hlt⟩ s (z (π ⟨k, hlt⟩))) z := by
  conv_lhs => unfold LinearNetwork.runFrom; simp only [Nat.ne_of_lt hlt, ↓reduceDIte]

private theorem runFrom_step_refl {N : Nat} (net : LinearNetwork N (Equiv.refl (Fin N)))
    {k : Nat} (hk : k ≤ N) (hlt : k < N)
    (s : Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩)) (z : Fin N → Bool) :
    net.runFrom k hk s z =
      net.runFrom (k + 1) hlt (net.step ⟨k, hlt⟩ s (z ⟨k, hlt⟩)) z :=
  runFrom_step_cast net hk hlt s z

private theorem runFrom_base_cast {N : Nat} {π : Equiv.Perm (Fin N)}
    (net : LinearNetwork N π) {k : Nat} (hk : k ≤ N) (hkn : k = N)
    (s : Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩)) (z : Fin N → Bool) :
    net.runFrom k hk s z = net.accept (hkn ▸ s) := by
  subst k; conv_lhs => unfold LinearNetwork.runFrom; simp only [↓reduceDIte]

private def yPrefixHits (m : Nat) (yCo : Bool) (z : Fin m → Bool) (r : Nat) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m =>
    j.val < r ∧ (if yCo then z j = false else z j = true)

private def yFold (m : Nat) (yCo : Bool) (z : Fin m → Bool) : Nat → Nat
  | 0 => m
  | r + 1 =>
    if h : r < m then stepYState m yCo r (yFold m yCo z r) (z ⟨r, h⟩) else m + 1

private theorem yFold_spec (m : Nat) (yCo : Bool) (z : Fin m → Bool) :
    ∀ r ≤ m, yFold m yCo z r < m + 2 ∧
      (yFold m yCo z r = m ↔ yPrefixHits m yCo z r = ∅) ∧
      (∀ k : Fin m, yFold m yCo z r = k.val ↔ yPrefixHits m yCo z r = {k})
  | 0, _ => by
    have hem : yPrefixHits m yCo z 0 = ∅ := by ext j; simp [yPrefixHits]
    dsimp [yFold]
    refine ⟨by omega, by simp [hem], fun k => ?_⟩
    have hne : m ≠ k.val := Nat.ne_of_gt k.isLt
    simp only [hem, hne, false_iff]; intro h
    exact Finset.singleton_ne_empty k h.symm
  | r + 1, hr => by
    have hrm : r < m := by omega
    obtain ⟨ih_lt, ih_em, ih_sing⟩ := yFold_spec m yCo z r (by omega)
    dsimp [yFold]; simp only [hrm, ↓reduceDIte]
    unfold stepYState; dsimp only
    let hit := if yCo then !(z ⟨r, hrm⟩) else z ⟨r, hrm⟩
    have hhit_iff : hit = true ↔ (if yCo then z ⟨r, hrm⟩ = false else z ⟨r, hrm⟩ = true) := by
      dsimp [hit]; cases yCo <;> cases z ⟨r, hrm⟩ <;> simp
    by_cases hhit : hit = true
    · have hcond := hhit_iff.mp hhit
      have hset : yPrefixHits m yCo z (r + 1) =
          insert ⟨r, hrm⟩ (yPrefixHits m yCo z r) := by
        ext j; simp only [yPrefixHits, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨hjlt, hjc⟩; by_cases hjr : j.val = r
          · left; exact Fin.ext hjr
          · right; exact ⟨by omega, hjc⟩
        · rintro (rfl | hj); · exact ⟨by dsimp; omega, hcond⟩
          · exact ⟨by omega, hj.2⟩
      by_cases hdead : yFold m yCo z r = m + 1
      · simp only [hdead, ↓reduceIte]
        have hne_em : yPrefixHits m yCo z (r + 1) ≠ ∅ := by
          rw [hset]; exact Finset.insert_ne_empty _ _
        refine ⟨by omega, by simp [hne_em], fun k => ⟨fun h => absurd h (by omega), fun hk => ?_⟩⟩
        have hk' := congrArg Finset.card hk
        rw [hset, Finset.card_insert_of_notMem (by simp [yPrefixHits]), Finset.card_singleton] at hk'
        have hem : yPrefixHits m yCo z r = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [← ih_em] at hem; omega
      · have hhit' : (if yCo then !(z ⟨r, hrm⟩) else z ⟨r, hrm⟩) = true := hhit
        by_cases hem : yFold m yCo z r = m
        · simp only [↓reduceIte, hhit', hem, show m ≠ m + 1 by omega]
          have hrem : yPrefixHits m yCo z r = ∅ := ih_em.mp hem
          have hsing : yPrefixHits m yCo z (r + 1) = {⟨r, hrm⟩} := by
            rw [hset, hrem]; ext j; simp
          refine ⟨by omega, by rw [hsing]; simp [Nat.ne_of_lt hrm, Finset.singleton_ne_empty],
            fun k => ?_⟩
          rw [hsing]; constructor
          · intro h; congr 1; exact Fin.ext h
          · intro h; have hm := h ▸ Finset.mem_singleton_self k; simp at hm
            exact (congrArg Fin.val hm).symm
        · simp only [hdead, ↓reduceIte, hhit', hem]
          have hne_em : yPrefixHits m yCo z (r + 1) ≠ ∅ := by
            rw [hset]; exact Finset.insert_ne_empty _ _
          have hne_sing : ∀ k : Fin m, yPrefixHits m yCo z (r + 1) ≠ {k} := fun k hk => by
            have hk' := congrArg Finset.card hk
            rw [hset, Finset.card_insert_of_notMem (by simp [yPrefixHits]),
              Finset.card_singleton] at hk'
            have hem' : yPrefixHits m yCo z r = ∅ := Finset.card_eq_zero.mp (by omega)
            exact hem (ih_em.mpr hem')
          refine ⟨by omega, by simp [hne_em], fun k => ⟨fun h => absurd h (by omega),
            fun hk => absurd hk (hne_sing k)⟩⟩
    · have hh_f : hit = false := Bool.eq_false_iff.mpr hhit
      have hcond : ¬ (if yCo then z ⟨r, hrm⟩ = false else z ⟨r, hrm⟩ = true) := by
        intro h; exact hhit (hhit_iff.mpr h)
      have hset : yPrefixHits m yCo z (r + 1) = yPrefixHits m yCo z r := by
        ext j; simp only [yPrefixHits, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hjlt, hjc⟩; refine ⟨?_, hjc⟩
          by_contra hge; have hjeq : j = ⟨r, hrm⟩ := Fin.ext (by dsimp; omega)
          subst hjeq; exact hcond hjc
        · intro ⟨hjlt, hjc⟩; exact ⟨by omega, hjc⟩
      have hstep_eq : (if yFold m yCo z r = m + 1 then m + 1
          else if (if yCo then !(z ⟨r, hrm⟩) else z ⟨r, hrm⟩) then
            (if yFold m yCo z r = m then r else m + 1)
          else yFold m yCo z r) = yFold m yCo z r := by
        have hh' : (if yCo then !(z ⟨r, hrm⟩) else z ⟨r, hrm⟩) = false := hh_f
        split_ifs with h1 <;> simp_all
      rw [hstep_eq, hset]
      exact ⟨ih_lt, ih_em, ih_sing⟩

private def xSuffHits (m r : Nat) (x : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => r ≤ i.val ∧ x i = true

private theorem xSuffHits_step {m r : Nat} (hr : r < m) (x : Fin m → Bool) :
    xSuffHits m r x = if x ⟨r, hr⟩ = true then insert ⟨r, hr⟩ (xSuffHits m (r + 1) x)
      else xSuffHits m (r + 1) x := by
  split_ifs with hx
  · ext i; simp only [xSuffHits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi; by_cases hir : i.val = r
      · left; exact Fin.ext hir
      · right; exact ⟨by omega, hi.2⟩
    · rintro (rfl | hi); · exact ⟨le_rfl, hx⟩
      · exact ⟨by omega, hi.2⟩
  · ext i; simp only [xSuffHits, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi; refine ⟨?_, hi.2⟩
      by_contra hlt; have hieq : i = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
      subst hieq; exact hx hi.2
    · intro hi; exact ⟨by omega, hi.2⟩

private theorem runFrom_cast {N : Nat} {π : Equiv.Perm (Fin N)} (net : LinearNetwork N π)
    {k k' : Nat} (hk : k ≤ N) (hk' : k' ≤ N) (heq : k = k')
    {s : Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩)}
    {s' : Fin (net.cap ⟨k', Nat.lt_succ_of_le hk'⟩)}
    (hs : s.val = s'.val) (z : Fin N → Bool) :
    net.runFrom k hk s z = net.runFrom k' hk' s' z := by
  subst heq; exact congrArg (fun u => net.runFrom _ hk u z) (Fin.ext hs)

private theorem selectorNet_yRun (m : Nat) (yCo : Bool) (op : Fin 3) :
    ∀ (k : Nat) (hk : k ≤ m) (z : Fin (2 * m) → Bool),
      (selectorNet m yCo op).runFrom 0 (Nat.zero_le _) (selectorNet m yCo op).init z =
        (selectorNet m yCo op).runFrom k (by omega)
          (encSel m (yFold m yCo (fun j => z ⟨j.val, by omega⟩) k) 0 false) z
  | 0, _, _ => rfl
  | r + 1, hk, z => by
    rw [selectorNet_yRun m yCo op r (by omega) z]
    have hk_lt : r < 2 * m := by omega
    let sr : Fin ((selectorNet m yCo op).cap ⟨r, by omega⟩) :=
      encSel m (yFold m yCo (fun j => z ⟨j.val, by omega⟩) r) 0 false
    rw [runFrom_step_refl (selectorNet m yCo op) (by omega) hk_lt sr z]
    have hdec := decSel_encSel (m := m) (bit := false)
      (yFold_spec m yCo (fun j => z ⟨j.val, by omega⟩) r (by omega)).1 (Nat.succ_pos m)
    have hst : ((selectorNet m yCo op).step ⟨r, hk_lt⟩ sr (z ⟨r, hk_lt⟩)).val =
        (encSel m (yFold m yCo (fun j => z ⟨j.val, by omega⟩) (r + 1)) 0 false).val := by
      apply Fin.val_eq_of_eq
      dsimp [selectorNet, sr]
      have hrlt : r < m := by omega
      simp only [hrlt, ↓reduceIte, hdec.1]
      congr 1; simp only [yFold, hrlt, ↓reduceDIte]
    exact runFrom_cast (selectorNet m yCo op) (by omega) (by omega) rfl hst z

private def selAcceptAt (m : Nat) (op : Fin 3) (sel wt : Nat) (bit : Bool) : Bool :=
  if sel = m + 1 then false
  else match op with
  | 0 => decide (sel < m ∧ wt = sel + 1 ∧ bit = true)
  | 1 => decide (sel < m ∧ 0 < wt ∧ (wt = sel + 1 → bit = true))
  | 2 => decide (sel = m ∨ (sel < m ∧ (wt = 0 ∨ (wt = sel + 1 → bit = false))))

private theorem selectorNet_xRun_base (m : Nat) (yCo : Bool) (op : Fin 3) (r : Nat) (hrm : r = m)
    (s : Fin ((selectorNet m yCo op).cap ⟨m + r, by omega⟩)) (z : Fin (2 * m) → Bool)
    (hw : decSelWt m s < m + 1) :
    (selectorNet m yCo op).runFrom (m + r) (by omega) s z =
      let sx := xSuffHits m r (fun i => z ⟨m + i.val, by omega⟩)
      selAcceptAt m op (decSelSel m s) (min (decSelWt m s + sx.card) m)
        (decSelBit s || decide (∃ i ∈ sx, i.val = decSelSel m s)) := by
  have hhem : xSuffHits m r (fun i => z ⟨m + i.val, by omega⟩) = ∅ := by
    ext i; simp [xSuffHits]; omega
  let s' : Fin ((selectorNet m yCo op).cap ⟨2 * m, Nat.lt_succ_of_le le_rfl⟩) := ⟨s.val, s.isLt⟩
  rw [runFrom_cast (selectorNet m yCo op) (k := m + r) (k' := 2 * m) (by omega) le_rfl
    (by omega) (s := s) (s' := s') rfl z]
  rw [runFrom_base_cast (selectorNet m yCo op) le_rfl rfl s' z]
  have hw_min : min (decSelWt m s + 0) m = decSelWt m s := by
    rw [Nat.add_zero]; exact Nat.min_eq_left (by omega)
  dsimp only; rw [hhem, Finset.card_empty, hw_min]
  have hfalse : decide (∃ i ∈ (∅ : Finset (Fin m)), i.val = decSelSel m s) = false := by
    simp only [Finset.notMem_empty, false_and, exists_false, decide_false]
  rw [hfalse, Bool.or_false]; rfl

private theorem selectorNet_xRun (m : Nat) (yCo : Bool) (op : Fin 3) :
    ∀ (d r : Nat) (hr : r ≤ m) (_hd : m - r ≤ d)
      (s : Fin ((selectorNet m yCo op).cap ⟨m + r, by omega⟩)) (z : Fin (2 * m) → Bool),
      decSelSel m s < m + 2 → decSelWt m s < m + 1 →
      (selectorNet m yCo op).runFrom (m + r) (by omega) s z =
        let sx := xSuffHits m r (fun i => z ⟨m + i.val, by omega⟩)
        selAcceptAt m op (decSelSel m s) (min (decSelWt m s + sx.card) m)
          (decSelBit s || decide (∃ i ∈ sx, i.val = decSelSel m s))
  | 0, r, hr, hd, s, z, _, hw => selectorNet_xRun_base m yCo op r (by omega) s z hw
  | d + 1, r, hr, hd, s, z, hs, hw => by
    by_cases hrm : r = m
    · exact selectorNet_xRun_base m yCo op r hrm s z hw
    · have hrm_lt : r < m := Nat.lt_of_le_of_ne hr hrm
      have hlt2 : m + r < 2 * m := by omega
      let wt' := if z ⟨m + r, hlt2⟩ then min (decSelWt m s + 1) m else decSelWt m s
      let bit' := if z ⟨m + r, hlt2⟩ && r = decSelSel m s then true else decSelBit s
      have hw'_lt : wt' < m + 1 := by dsimp [wt']; split_ifs <;> omega
      have hdec := decSel_encSel (m := m) (bit := bit') hs hw'_lt
      let sr1 : Fin ((selectorNet m yCo op).cap ⟨m + (r + 1), by omega⟩) :=
        encSel m (decSelSel m s) wt' bit'
      have hst : ((selectorNet m yCo op).step ⟨m + r, hlt2⟩ s (z ⟨m + r, hlt2⟩)).val = sr1.val := by
        apply Fin.val_eq_of_eq; dsimp [selectorNet, sr1]
        have hnot : ¬ m + r < m := by omega
        simp only [hnot, ↓reduceIte, show m + r - m = r from by omega]; rfl
      have hih := selectorNet_xRun m yCo op d (r + 1) (by omega) (by omega) sr1 z
        (by dsimp [sr1]; rw [hdec.1]; exact hs) (by dsimp [sr1]; rw [hdec.2.1]; exact hw'_lt)
      rw [runFrom_step_refl (selectorNet m yCo op) (by omega) hlt2 s z]
      rw [runFrom_cast (selectorNet m yCo op) (k := m + r + 1) (k' := m + (r + 1)) (by omega)
        (by omega) (by omega) (s' := sr1) hst z, hih]
      dsimp only [sr1]; rw [hdec.1, hdec.2.1, hdec.2.2, xSuffHits_step hrm_lt]
      cases hz : z ⟨m + r, hlt2⟩
      · dsimp [wt', bit']; simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have hnin : ⟨r, hrm_lt⟩ ∉ xSuffHits m (r + 1) (fun i => z ⟨m + i.val, by omega⟩) := by
          simp [xSuffHits]
        rw [Finset.card_insert_of_notMem hnin]
        have hwt_eq : min (wt' + (xSuffHits m (r + 1) fun i => z ⟨m + i.val, by omega⟩).card) m =
            min (decSelWt m s + ((xSuffHits m (r + 1) fun i => z ⟨m + i.val, by omega⟩).card + 1)) m := by
          dsimp [wt']; rw [hz]; simp only [↓reduceIte]; omega
        have hbit_eq : (bit' || decide (∃ i ∈ xSuffHits m (r + 1) fun i => z ⟨m + i.val, by omega⟩,
              i.val = decSelSel m s)) =
            (decSelBit s || decide (∃ i ∈ insert ⟨r, hrm_lt⟩
                (xSuffHits m (r + 1) fun i => z ⟨m + i.val, by omega⟩),
              i.val = decSelSel m s)) := by
          dsimp [bit']; rw [hz, Bool.true_and]
          by_cases heqr : r = decSelSel m s <;> simp [heqr]
        rw [hwt_eq, hbit_eq]

/-- Exact correctness and `O(m^3)` ZDD size bound for `selectorNet m yCo op`. -/
theorem selectorNet_eval (m : Nat) (yCo : Bool) (op : Fin 3) :
    (selectorNet m yCo op).eval = evalSelectorSpec m yCo op ∧
    zddSize (Equiv.refl (Fin (2 * m))) (evalSelectorSpec m yCo op) ≤
      2 + 4 * m * (m + 2) * (m + 1) := by
  have hev : ∀ z, (selectorNet m yCo op).eval z = evalSelectorSpec m yCo op z := fun z => by
    unfold LinearNetwork.eval
    rw [selectorNet_yRun m yCo op m le_rfl z]
    have hys := yFold_spec m yCo (fun j => z ⟨j.val, by omega⟩) m le_rfl
    have hdec := decSel_encSel (m := m) (bit := false) hys.1 (Nat.succ_pos m)
    let s0 : Fin ((selectorNet m yCo op).cap ⟨m + 0, by omega⟩) :=
      encSel m (yFold m yCo (fun j => z ⟨j.val, by omega⟩) m) 0 false
    have hrun := selectorNet_xRun m yCo op m 0 (Nat.zero_le m) le_rfl s0 z
      (by dsimp [s0]; rw [hdec.1]; exact hys.1) (by dsimp [s0]; rw [hdec.2.1]; exact Nat.succ_pos m)
    rw [runFrom_cast (selectorNet m yCo op) (k := m) (k' := m + 0) (by omega) (by omega)
      (by omega) (s' := s0) rfl z, hrun]
    dsimp only [s0]; rw [hdec.1, hdec.2.1, hdec.2.2, Nat.zero_add, Bool.false_or]
    have hx_le : (xSuffHits m 0 (fun i => z ⟨m + i.val, by omega⟩)).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (xSuffHits m 0 _)
    rw [Nat.min_eq_left hx_le]
    let Yset := Finset.univ.filter fun k : Fin m =>
      if yCo then z ⟨k.val, by omega⟩ = false else z ⟨k.val, by omega⟩ = true
    let Xset := Finset.univ.filter fun i : Fin m => z ⟨m + i.val, by omega⟩ = true
    have hY_eq : yPrefixHits m yCo (fun j => z ⟨j.val, by omega⟩) m = Yset := by
      ext j; simp [yPrefixHits, Yset]
    have hX_eq : xSuffHits m 0 (fun i => z ⟨m + i.val, by omega⟩) = Xset := by
      ext i; simp [xSuffHits, Xset]
    rw [hX_eq]
    have hY_em : yFold m yCo (fun j => z ⟨j.val, by omega⟩) m = m ↔ Yset = ∅ := by
      rw [← hY_eq]; exact hys.2.1
    have hY_sing : ∀ k : Fin m, yFold m yCo (fun j => z ⟨j.val, by omega⟩) m = k.val ↔
        Yset = {k} := by rw [← hY_eq]; exact hys.2.2
    have hop_cases : op = 0 ∨ op = 1 ∨ op = 2 := by
      rcases op with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | _ + 3 => omega
    unfold selAcceptAt evalSelectorSpec
    by_cases hdead : yFold m yCo (fun j => z ⟨j.val, by omega⟩) m = m + 1
    · simp only [hdead, ↓reduceIte]
      have hnot_em : Yset ≠ ∅ := fun h => by have := hY_em.mpr h; omega
      have hnot_sing : ¬ ∃ k : Fin m, Yset = {k} := fun ⟨k, hk⟩ => by
        have := (hY_sing k).mpr hk; omega
      rcases hop_cases with rfl | rfl | rfl
      · exact (decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)).symm
      · exact (decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)).symm
      · exact (decide_eq_false (by rintro (h | ⟨k, hk, _⟩); exact hnot_em h; exact hnot_sing ⟨k, hk⟩)).symm
    · by_cases hem : yFold m yCo (fun j => z ⟨j.val, by omega⟩) m = m
      · simp only [hem, show ¬ (m = m + 1) by omega, ↓reduceIte, Nat.lt_irrefl, false_and]
        have hyem : Yset = ∅ := hY_em.mp hem
        have hnot_sing : ¬ ∃ k : Fin m, Yset = {k} := fun ⟨k, hk⟩ => by
          rw [hyem] at hk; exact Finset.singleton_ne_empty k hk.symm
        rcases hop_cases with rfl | rfl | rfl
        · exact (decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)).symm
        · exact (decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)).symm
        · exact (decide_eq_true (Or.inl hyem)).symm
      · have hlt : yFold m yCo (fun j => z ⟨j.val, by omega⟩) m < m := by have := hys.1; omega
        let sel := yFold m yCo (fun j => z ⟨j.val, by omega⟩) m
        let k₀ : Fin m := ⟨sel, hlt⟩
        have hk₀_sing : Yset = {k₀} := (hY_sing k₀).mp rfl
        have hne_em : Yset ≠ ∅ := by rw [hk₀_sing]; exact Finset.singleton_ne_empty _
        have hmem_iff : decide (∃ i ∈ Xset, i.val = yFold m yCo (fun j => z ⟨j.val, by omega⟩) m) =
            decide (k₀ ∈ Xset) := by
          congr 1; exact propext ⟨fun ⟨i, hi, hiv⟩ => by
            have : i = k₀ := (Fin.ext hiv : i = k₀); subst this; exact hi,
            fun hk => ⟨k₀, hk, rfl⟩⟩
        have hne1 : yFold m yCo (fun j => z ⟨j.val, by omega⟩) m ≠ m + 1 := by omega
        simp only [hne1, ↓reduceIte, show yFold m yCo (fun j => z ⟨j.val, by omega⟩) m < m from hlt,
          true_and, hmem_iff]
        have hk_uniq : ∀ k : Fin m, Yset = {k} → k = k₀ := fun k hk => by
          have hm := hk ▸ Finset.mem_singleton_self k
          rw [hk₀_sing, Finset.mem_singleton] at hm; exact hm
        rcases hop_cases with rfl | rfl | rfl
        · dsimp only; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun ⟨hw, hb⟩ => ⟨k₀, hk₀_sing, hw, hb⟩, fun ⟨k, hk, hrest⟩ => by
            obtain rfl := hk_uniq k hk; dsimp only [Xset, k₀] at hrest ⊢; exact hrest⟩
        · dsimp only; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun ⟨hw, hb⟩ => ⟨k₀, hk₀_sing, hw, hb⟩, fun ⟨k, hk, hrest⟩ => by
            obtain rfl := hk_uniq k hk; dsimp only [Xset, k₀] at hrest ⊢; exact hrest⟩
        · dsimp only
          simp only [show yFold m yCo (fun j => z ⟨j.val, by omega⟩) m ≠ m by omega, false_or]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          constructor
          · rintro (h0 | himp)
            · exact Or.inr ⟨k₀, hk₀_sing, Or.inl h0⟩
            · exact Or.inr ⟨k₀, hk₀_sing, Or.inr fun hw hk => by
                have := himp hw; exact absurd (decide_eq_true (show k₀ ∈ Xset from hk)) (by simp [this])⟩
          · rintro (h | ⟨k, hk, h0 | himp⟩)
            · exact absurd h hne_em
            · exact Or.inl h0
            · obtain rfl := hk_uniq k hk; dsimp only [Xset, k₀] at himp ⊢
              exact Or.inr fun hw => decide_eq_false (himp hw)
  have hlem := nakamura24_lemma15 (Equiv.refl (Fin (2 * m))) (selectorNet m yCo op)
  rw [funext hev] at hlem
  have hcap : ∀ k, (selectorNet m yCo op).cap k = (m + 2) * (m + 1) * 2 := fun _ => rfl
  have hsum : 2 + ∑ k : Fin (2 * m), (selectorNet m yCo op).cap k.castSucc =
      2 + 4 * m * (m + 2) * (m + 1) := by
    simp only [hcap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  exact ⟨funext hev, hsum ▸ hlem.2.2.2⟩

private theorem pairBaseNet_yRun (m : Nat) (allY : Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (z : Fin (m + 2 * m) → Bool),
      (pairBaseNet m allY).runFrom 0 (Nat.zero_le _) (pairBaseNet m allY).init z =
        (pairBaseNet m allY).runFrom k (by omega)
          (if ∀ j : Fin m, j.val < k → z ⟨j.val, by omega⟩ = allY
           then ⟨0, show 0 < 4 by decide⟩ else ⟨2, show 2 < 4 by decide⟩) z
  | 0, _, _ => by simp [pairBaseNet]
  | k + 1, hk, z => by
    rw [pairBaseNet_yRun m allY k (by omega) z]
    have hkt : k < m + 2 * m := by omega
    let sk : Fin ((pairBaseNet m allY).cap ⟨k, by omega⟩) :=
      if ∀ j : Fin m, j.val < k → z ⟨j.val, by omega⟩ = allY
      then ⟨0, show 0 < 4 by decide⟩ else ⟨2, show 2 < 4 by decide⟩
    rw [runFrom_step_refl (pairBaseNet m allY) (by omega) hkt sk z]
    have hk_m : k < m := by omega
    have hst : ((pairBaseNet m allY).step ⟨k, hkt⟩ sk (z ⟨k, hkt⟩)).val =
        (if ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY then (0 : Nat) else 2) := by
      by_cases hprev : ∀ j : Fin m, j.val < k → z ⟨j.val, by omega⟩ = allY
      · have hsk0 : sk.val = 0 := by dsimp [sk]; split_ifs; rfl
        by_cases hcur : z ⟨k, hkt⟩ = allY
        · have hall : ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY := fun j hj => by
            by_cases hjk : j.val < k; exact hprev j hjk
            have hjeq : (⟨j.val, by omega⟩ : Fin (m + 2 * m)) = ⟨k, hkt⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]; exact hcur
          have hall_if : (if ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY then (0 : Nat) else 2) =
              0 := by split_ifs; rfl
          dsimp [pairBaseNet]
          simp only [hk_m, ↓reduceIte, hsk0, show (0 : Nat) < 2 by decide, hcur, beq_self_eq_true,
            decide_true, Bool.and_self]
          rw [hall_if]
        · have hnot : ¬ ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY := fun h =>
            hcur (h ⟨k, hk_m⟩ (Nat.lt_succ_self k))
          have hnot_if : (if ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY then (0 : Nat) else 2) =
              2 := by split_ifs; rfl
          have hbeq : (z ⟨k, hkt⟩ == allY) = false := beq_false_of_ne hcur
          dsimp [pairBaseNet]; simp only [hk_m, ↓reduceIte, hsk0, show (0 : Nat) < 2 by decide,
            hbeq, Bool.and_false, Bool.false_eq_true]
          rw [hnot_if]; rfl
      · have hsk2 : sk.val = 2 := by dsimp [sk]; split_ifs; rfl
        have hnot : ¬ ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY := fun h =>
          hprev fun j hj => h j (by omega)
        have hnot_if : (if ∀ j : Fin m, j.val < k + 1 → z ⟨j.val, by omega⟩ = allY then (0 : Nat) else 2) =
            2 := by split_ifs; rfl
        dsimp [pairBaseNet]; simp only [hk_m, ↓reduceIte, hsk2, show ¬ (2 : Nat) < 2 by decide]
        rw [hnot_if]; rfl
    exact runFrom_cast (pairBaseNet m allY) (by omega) (by omega) rfl (by
      rw [hst]; split_ifs <;> rfl) z

private theorem pairBaseNet_pairRun_base (m : Nat) (allY : Bool) (i : Nat) (him : i = m)
    (s : Fin ((pairBaseNet m allY).cap ⟨m + 2 * i, by omega⟩)) (z : Fin (m + 2 * m) → Bool) :
    (pairBaseNet m allY).runFrom (m + 2 * i) (by omega) s z =
      decide (s.val = 0 ∧ ∀ r : Fin m, i ≤ r.val →
        z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) := by
  let s' : Fin ((pairBaseNet m allY).cap ⟨m + 2 * m, Nat.lt_succ_of_le le_rfl⟩) := ⟨s.val, s.isLt⟩
  rw [runFrom_cast (pairBaseNet m allY) (k := m + 2 * i) (k' := m + 2 * m) (by omega) le_rfl
    (by omega) (s := s) (s' := s') rfl z]
  rw [runFrom_base_cast (pairBaseNet m allY) le_rfl rfl s' z]
  have hacc : (pairBaseNet m allY).accept s' = decide (s.val = 0) := rfl
  rw [hacc]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨h, fun r hr => by have := r.isLt; omega⟩, fun h => h.1⟩

private theorem pairBaseNet_pairRun (m : Nat) (allY : Bool) :
    ∀ (d i : Nat) (hi : i ≤ m) (_hd : m - i ≤ d)
      (s : Fin ((pairBaseNet m allY).cap ⟨m + 2 * i, by omega⟩)) (z : Fin (m + 2 * m) → Bool),
      s.val = 0 ∨ s.val = 2 →
      (pairBaseNet m allY).runFrom (m + 2 * i) (by omega) s z =
        decide (s.val = 0 ∧ ∀ r : Fin m, i ≤ r.val →
          z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩))
  | 0, i, hi, hd, s, z, _ => pairBaseNet_pairRun_base m allY i (by omega) s z
  | d + 1, i, hi, hd, s, z, hs => by
    by_cases him : i = m
    · exact pairBaseNet_pairRun_base m allY i him s z
    · have hi_lt : i < m := Nat.lt_of_le_of_ne hi him
      have hlt0 : m + 2 * i < m + 2 * m := by omega
      have hlt1 : m + 2 * i + 1 < m + 2 * m := by omega
      let s1 := (pairBaseNet m allY).step ⟨m + 2 * i, hlt0⟩ s (z ⟨m + 2 * i, hlt0⟩)
      let s2 : Fin ((pairBaseNet m allY).cap ⟨m + 2 * (i + 1), by omega⟩) :=
        ⟨((pairBaseNet m allY).step ⟨m + 2 * i + 1, hlt1⟩ s1 (z ⟨m + 2 * i + 1, hlt1⟩)).val,
          ((pairBaseNet m allY).step ⟨m + 2 * i + 1, hlt1⟩ s1 (z ⟨m + 2 * i + 1, hlt1⟩)).isLt⟩
      have hs2_val : s2.val = (if s.val = 0 ∧ z ⟨m + 2 * i, hlt0⟩ = !(z ⟨m + 2 * i + 1, hlt1⟩)
          then (⟨0, by decide⟩ : Fin 4) else ⟨2, by decide⟩).val := by
        dsimp [s2, s1, pairBaseNet]
        rcases hs with hs0 | hs2
        · simp only [hs0, show ¬ m + 2 * i < m by omega, show ¬ m + 2 * i + 1 < m by omega,
            show (m + 2 * i - m) % 2 = 0 by omega, show (m + 2 * i + 1 - m) % 2 ≠ 0 by omega,
            ↓reduceIte]
          cases hx : z ⟨m + 2 * i, hlt0⟩ <;> cases hy : z ⟨m + 2 * i + 1, hlt1⟩ <;> simp
        · simp only [hs2, show ¬ m + 2 * i < m by omega, show ¬ m + 2 * i + 1 < m by omega,
            ↓reduceIte]; rfl
      have hih := pairBaseNet_pairRun m allY d (i + 1) (by omega) (by omega) s2 z (by
        by_cases hcond : s.val = 0 ∧ z ⟨m + 2 * i, hlt0⟩ = !(z ⟨m + 2 * i + 1, hlt1⟩)
        · left; simp [hs2_val, hcond]
        · right; simp [hs2_val, hcond])
      rw [runFrom_step_refl (pairBaseNet m allY) (by omega) hlt0 s z]
      rw [runFrom_step_refl (pairBaseNet m allY) hlt0 hlt1 s1 z]
      have hs2_eq : ((pairBaseNet m allY).step ⟨(m + 2 * i).succ, hlt1⟩ s1
          (z ⟨(m + 2 * i).succ, hlt1⟩)).val = s2.val := by
        simp only [Nat.succ_eq_add_one]; rfl
      rw [runFrom_cast (pairBaseNet m allY) (k := _) (k' := m + 2 * (i + 1))
        (by omega) (by omega) (by omega) (s' := s2) hs2_eq z, hih]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      by_cases hok : s.val = 0 ∧ z ⟨m + 2 * i, hlt0⟩ = !(z ⟨m + 2 * i + 1, hlt1⟩)
      · have hs20 : s2.val = 0 := by simp [hs2_val, hok]
        simp only [hs20, true_and]
        constructor
        · intro hrest; refine ⟨hok.1, fun r hr => ?_⟩
          by_cases hir : r.val = i
          · exact (Fin.ext hir : r = ⟨i, hi_lt⟩) ▸ hok.2
          · exact hrest r (by omega)
        · rintro ⟨_, hall⟩; exact fun r hr => hall r (by omega)
      · have hs22 : s2.val = 2 := by simp [hs2_val, hok]
        simp only [hs22, show (2 : Nat) ≠ 0 by decide, false_and, false_iff]
        rintro ⟨hs0, hall⟩; exact absurd (hall ⟨i, hi_lt⟩ le_rfl) (fun h => hok ⟨hs0, h⟩)

/-- Exact correctness and `O(m)` ZDD size bound for `pairBaseNet m allY`. -/
theorem pairBaseNet_eval (m : Nat) (allY : Bool) :
    (pairBaseNet m allY).eval = evalPairBaseSpec m allY ∧
    zddSize (Equiv.refl (Fin (m + 2 * m))) (evalPairBaseSpec m allY) ≤ 2 + 12 * m := by
  have hev : ∀ z, (pairBaseNet m allY).eval z = evalPairBaseSpec m allY z := fun z => by
    unfold LinearNetwork.eval
    rw [pairBaseNet_yRun m allY m le_rfl z]
    let s0 : Fin ((pairBaseNet m allY).cap ⟨m + 2 * 0, by omega⟩) :=
      if ∀ j : Fin m, j.val < m → z ⟨j.val, by omega⟩ = allY
      then ⟨0, show 0 < 4 by decide⟩ else ⟨2, show 2 < 4 by decide⟩
    have hrun := pairBaseNet_pairRun m allY m 0 (Nat.zero_le m) le_rfl s0 z
      (by dsimp [s0]; split_ifs <;> [left; right] <;> rfl)
    rw [runFrom_cast (pairBaseNet m allY) (k := m) (k' := m + 2 * 0) (by omega) (by omega)
      (by omega) (s' := s0) rfl z, hrun]
    unfold evalPairBaseSpec
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    dsimp [s0]; split_ifs with hy
    · simp [hy, fun k : Fin m => k.isLt]
    · simp only [false_and, false_iff, not_and]
      intro h; exfalso; exact hy (fun k _ => h k)
  have hlem := nakamura24_lemma15 (Equiv.refl (Fin (m + 2 * m))) (pairBaseNet m allY)
  rw [funext hev] at hlem
  have hsum : 2 + ∑ k : Fin (m + 2 * m), (pairBaseNet m allY).cap k.castSucc = 2 + 12 * m := by
    calc 2 + ∑ k : Fin (m + 2 * m), (pairBaseNet m allY).cap k.castSucc
        = 2 + ∑ _k : Fin (m + 2 * m), 4 := rfl
      _ = 2 + (m + 2 * m) * 4 := by simp [Finset.sum_const, Fintype.card_fin]
      _ = 2 + 12 * m := by ring
  exact ⟨funext hev, hsum ▸ hlem.2.2.2⟩

private theorem pairCap_mul2_lt {m a : Nat} (ha : a < (m + 2) * (m + 1) * 2) :
    a * 2 < (m + 2) * (m + 1) * 2 * 2 := by omega

private theorem pairCap_mul2_add_lt {m a b : Nat} (ha : a < (m + 2) * (m + 1) * 2) (hb : b < 2) :
    a * 2 + b < (m + 2) * (m + 1) * 2 * 2 := by omega

private theorem pairCap_div2_lt {m s : Nat} (hs : s < (m + 2) * (m + 1) * 2 * 2) :
    s / 2 < (m + 2) * (m + 1) * 2 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hs

private theorem pairNet_cap_eq (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool)
    (k : Fin (m + 2 * m + 1)) :
    (pairNet m yMode op flipCount).cap k = (m + 2) * (m + 1) * 2 * 2 := rfl

private theorem pairNet_yRun (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (z : Fin (m + 2 * m) → Bool),
      (pairNet m yMode op flipCount).runFrom 0 (Nat.zero_le _) (pairNet m yMode op flipCount).init z =
        (pairNet m yMode op flipCount).runFrom k (by omega)
          ⟨(encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) k) 0 false).val * 2,
            pairCap_mul2_lt (encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) k) 0 false).isLt⟩ z
  | 0, _, _ => rfl
  | r + 1, hk, z => by
    rw [pairNet_yRun m yMode op flipCount r (by omega) z]
    have hkt : r < m + 2 * m := by omega
    let sr : Fin ((pairNet m yMode op flipCount).cap ⟨r, by omega⟩) :=
      ⟨(encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) r) 0 false).val * 2,
        pairCap_mul2_lt (encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) r) 0 false).isLt⟩
    rw [runFrom_step_refl (pairNet m yMode op flipCount) (by omega) hkt sr z]
    have hys := yFold_spec m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) r (by omega)
    have hdec := decSel_encSel (m := m) (bit := false) hys.1 (Nat.succ_pos m)
    have hbase : (⟨sr.val / 2, pairCap_div2_lt (m := m) sr.isLt⟩ : Fin ((m + 2) * (m + 1) * 2)) =
        encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) r) 0 false := by
      apply Fin.ext; dsimp [sr]; omega
    have hst : ((pairNet m yMode op flipCount).step ⟨r, hkt⟩ sr (z ⟨r, hkt⟩)).val =
        (encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) (r + 1)) 0 false).val * 2 := by
      dsimp [pairNet]
      have hrm : r < m := by omega
      simp only [hrm, ↓reduceIte, hbase, hdec.1]
      congr 2; simp only [yFold, hrm, ↓reduceDIte]
    exact runFrom_cast (pairNet m yMode op flipCount) (by omega) (by omega) rfl hst z

private def pairAcceptAt (m : Nat) (yMode : Fin 3) (op : Fin 2) (sel wt : Nat) (bit : Bool) : Bool :=
  if sel = m + 1 then false
  else match op with
  | 0 => decide (yMode = 0) && decide (sel < m ∧ wt = sel + 1 ∧ bit = true)
  | 1 => decide (sel = m ∧ yMode ≠ 0) ||
      decide (sel < m ∧ (wt = 0 ∨ (wt = sel + 1 ∧ bit = false)))

private theorem pairNet_pairRun_base (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool)
    (i : Nat) (him : i = m)
    (s : Fin ((pairNet m yMode op flipCount).cap ⟨m + 2 * i, by omega⟩))
    (z : Fin (m + 2 * m) → Bool)
    (hw : decSelWt m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ < m + 1) :
    (pairNet m yMode op flipCount).runFrom (m + 2 * i) (by omega) s z =
      let pairsOk := ∀ r : Fin m, i ≤ r.val →
        z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)
      let sx := xSuffHits m i fun r =>
        if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩
      decide pairsOk && pairAcceptAt m yMode op
        (decSelSel m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩)
        (min (decSelWt m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ + sx.card) m)
        (decSelBit ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ ||
          decide (∃ r ∈ sx, r.val = decSelSel m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩)) := by
  have hhem : xSuffHits m i (fun r =>
      if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩) = ∅ := by
    ext r; simp [xSuffHits]; omega
  let s' : Fin ((pairNet m yMode op flipCount).cap ⟨m + 2 * m, Nat.lt_succ_of_le le_rfl⟩) :=
    ⟨s.val, s.isLt⟩
  rw [runFrom_cast (pairNet m yMode op flipCount) (k := m + 2 * i) (k' := m + 2 * m)
    (by omega) le_rfl (by omega) (s := s) (s' := s') rfl z]
  rw [runFrom_base_cast (pairNet m yMode op flipCount) le_rfl rfl s' z]
  have hw_min : min (decSelWt m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ + 0) m =
      decSelWt m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ := by
    rw [Nat.add_zero]; exact Nat.min_eq_left (by omega)
  dsimp only; rw [hhem, Finset.card_empty, hw_min]
  have hpok : decide (∀ r : Fin m, i ≤ r.val →
      z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) = true :=
    decide_eq_true (fun r hr => by have := r.isLt; omega)
  have hfalse : decide (∃ r ∈ (∅ : Finset (Fin m)),
      r.val = decSelSel m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩) = false := by
    simp only [Finset.notMem_empty, false_and, exists_false, decide_false]
  rw [hpok, Bool.true_and, hfalse, Bool.or_false]; rfl

private theorem pairNet_pairRun (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool) :
    ∀ (d i : Nat) (hi : i ≤ m) (_hd : m - i ≤ d)
      (s : Fin ((pairNet m yMode op flipCount).cap ⟨m + 2 * i, by omega⟩))
      (z : Fin (m + 2 * m) → Bool),
      let base : Fin ((m + 2) * (m + 1) * 2) := ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩
      decSelSel m base < m + 2 → decSelWt m base < m + 1 →
      (pairNet m yMode op flipCount).runFrom (m + 2 * i) (by omega) s z =
        let pairsOk := ∀ r : Fin m, i ≤ r.val →
          z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)
        let sx := xSuffHits m i fun r =>
          if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩
        decide pairsOk && pairAcceptAt m yMode op (decSelSel m base)
          (min (decSelWt m base + sx.card) m)
          (decSelBit base || decide (∃ r ∈ sx, r.val = decSelSel m base))
  | 0, i, hi, hd, s, z, _, hw => pairNet_pairRun_base m yMode op flipCount i (by omega) s z hw
  | d + 1, i, hi, hd, s, z, hs, hw => by
    by_cases him : i = m
    · exact pairNet_pairRun_base m yMode op flipCount i him s z hw
    · have hi_lt : i < m := Nat.lt_of_le_of_ne hi him
      have hk0 : m + 2 * i ≠ m + 2 * m := by omega
      have hk1 : m + 2 * i + 1 ≠ m + 2 * m := by omega
      have hlt0 : m + 2 * i < m + 2 * m := by omega
      have hlt1 : m + 2 * i + 1 < m + 2 * m := by omega
      let base : Fin ((m + 2) * (m + 1) * 2) := ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩
      let sel := decSelSel m base
      let wt := decSelWt m base
      let bit := decSelBit base
      let bx := z ⟨m + 2 * i, hlt0⟩
      let by_ := z ⟨m + 2 * i + 1, hlt1⟩
      let cntBit := if flipCount then by_ else bx
      let okPair := (by_ != bx)
      let sel' := if okPair then sel else m + 1
      let wt' := if cntBit then min (wt + 1) m else wt
      let bit' := if cntBit && (if flipCount then i = sel' else i = sel) then true else bit
      have hsel'_lt : sel' < m + 2 := by dsimp [sel']; split_ifs <;> omega
      have hwt'_lt : wt' < m + 1 := by dsimp [wt']; split_ifs <;> omega
      let e1 := encSel m sel (if !flipCount && bx then min (wt + 1) m else wt)
        (if !flipCount && bx && i = sel then true else bit)
      have hs1_eq : (pairNet m yMode op flipCount).step ⟨m + 2 * i, hlt0⟩ s bx =
          ⟨e1.val * 2 + (if bx then 1 else 0),
            pairCap_mul2_add_lt e1.isLt (by cases bx <;> decide)⟩ := by
        apply Fin.ext; dsimp [pairNet, e1]
        simp only [show ¬ m + 2 * i < m by omega, ↓reduceIte, show m + 2 * i - m = 2 * i by omega,
          show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]
        rfl
      have hwt1_lt : (if !flipCount && bx then min (wt + 1) m else wt) < m + 1 := by
        split_ifs <;> omega
      have hdec1 := decSel_encSel (m := m) (bit := if !flipCount && bx && i = sel then true else bit)
        hs hwt1_lt
      have hs2_eq : (pairNet m yMode op flipCount).step ⟨m + 2 * i + 1, hlt1⟩
          ((pairNet m yMode op flipCount).step ⟨m + 2 * i, hlt0⟩ s bx) by_ =
          ⟨(encSel m sel' wt' bit').val * 2,
            pairCap_mul2_lt (encSel m sel' wt' bit').isLt⟩ := by
        rw [hs1_eq]
        apply Fin.ext; dsimp [pairNet]
        have hbase1 : (⟨(e1.val * 2 + (if bx then 1 else 0)) / 2,
            pairCap_div2_lt (pairCap_mul2_add_lt e1.isLt (by cases bx <;> decide))⟩ :
            Fin ((m + 2) * (m + 1) * 2)) = e1 := by
          apply Fin.ext; dsimp only; cases bx <;> dsimp <;> omega
        have hprev : ((e1.val * 2 + (if bx then 1 else 0)) % 2 == 1) = bx := by
          cases bx <;> simp
        simp only [show ¬ m + 2 * i + 1 < m by omega, ↓reduceIte,
          show m + 2 * i + 1 - m = 2 * i + 1 by omega, show (2 * i + 1) % 2 ≠ 0 by omega,
          show (2 * i + 1) / 2 = i by omega, hbase1, hprev]
        dsimp only [e1]
        rw [hdec1.1, hdec1.2.1, hdec1.2.2]
        dsimp only [sel, wt, bit, base]
        by_cases hfc : flipCount = true <;> by_cases hx : bx = true <;>
          by_cases hy : by_ = true <;>
          by_cases hi_s : i = decSelSel m ⟨s.val / 2, pairCap_div2_lt (m := m) s.isLt⟩ <;>
          simp [hfc, hx, hy, hi_s, cntBit, okPair, sel', wt', bit', sel, wt, bit, base,
            show i ≠ m + 1 by omega]
      have hdec2 := decSel_encSel (m := m) (bit := bit') hsel'_lt hwt'_lt
      let s2 : Fin ((pairNet m yMode op flipCount).cap ⟨m + 2 * (i + 1), by omega⟩) :=
        ⟨(encSel m sel' wt' bit').val * 2,
          pairCap_mul2_lt (encSel m sel' wt' bit').isLt⟩
      have hbase2 : (⟨s2.val / 2, pairCap_div2_lt (m := m) s2.isLt⟩ : Fin ((m + 2) * (m + 1) * 2)) =
          encSel m sel' wt' bit' := Fin.ext (by dsimp [s2]; omega)
      have hih := pairNet_pairRun m yMode op flipCount d (i + 1) (by omega) (by omega) s2 z
        (by rw [hbase2, hdec2.1]; exact hsel'_lt) (by rw [hbase2, hdec2.2.1]; exact hwt'_lt)
      rw [runFrom_step_refl (pairNet m yMode op flipCount) (by omega) hlt0 s z]
      rw [runFrom_step_refl (pairNet m yMode op flipCount) hlt0 hlt1
        ((pairNet m yMode op flipCount).step ⟨m + 2 * i, hlt0⟩ s (z ⟨m + 2 * i, hlt0⟩)) z]
      have hs2_val : ((pairNet m yMode op flipCount).step ⟨(m + 2 * i).succ, hlt1⟩
          ((pairNet m yMode op flipCount).step ⟨m + 2 * i, hlt0⟩ s (z ⟨m + 2 * i, hlt0⟩))
          (z ⟨(m + 2 * i).succ, hlt1⟩)).val = s2.val := by
        simp only [Nat.succ_eq_add_one]; exact congrArg Fin.val hs2_eq
      rw [runFrom_cast (pairNet m yMode op flipCount) (k := _) (k' := m + 2 * (i + 1))
        (by omega) (by omega) (by omega) (s' := s2) hs2_val z,
        hih, hbase2, hdec2.1, hdec2.2.1, hdec2.2.2]
      dsimp only
      by_cases hpair : bx = !by_
      · have hok : okPair = true := by
          dsimp [okPair]; cases hbx : bx <;> cases hby : by_ <;> simp [hbx, hby] at hpair ⊢
        have hsel'_eq : sel' = sel := by simp [sel', hok]
        rw [hsel'_eq]
        have hpok_iff : (∀ r : Fin m, i ≤ r.val →
            z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) ↔
            (∀ r : Fin m, i + 1 ≤ r.val →
              z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) :=
          ⟨fun h r hr => h r (by omega), fun h r hr => by
            by_cases hir : r.val = i
            · exact (Fin.ext hir : r = ⟨i, hi_lt⟩) ▸ hpair
            · exact h r (by omega)⟩
        have hdec_pok : decide (∀ r : Fin m, i ≤ r.val →
            z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) =
            decide (∀ r : Fin m, i + 1 ≤ r.val →
              z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) :=
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hpok_iff)
        rw [hdec_pok, xSuffHits_step hi_lt]
        cases hcb : cntBit
        · have hf : (if flipCount then z ⟨m + 2 * i + 1, by omega⟩ else z ⟨m + 2 * i, by omega⟩) = false := hcb
          dsimp only [wt', bit']; rw [hf, hcb]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have ht : (if flipCount then z ⟨m + 2 * i + 1, by omega⟩ else z ⟨m + 2 * i, by omega⟩) = true := hcb
          dsimp only; rw [ht]; simp only [↓reduceIte]
          have hnin : ⟨i, hi_lt⟩ ∉ xSuffHits m (i + 1) fun r =>
              if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩ := by
            simp [xSuffHits]
          rw [Finset.card_insert_of_notMem hnin]
          have hwt_eq : min (wt' + (xSuffHits m (i + 1) fun r =>
                if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩).card) m =
              min (wt + ((xSuffHits m (i + 1) fun r =>
                if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩).card + 1)) m := by
            dsimp [wt']; rw [hcb]; simp only [↓reduceIte]; omega
          have hbit_eq : (bit' || decide (∃ r ∈ xSuffHits m (i + 1) fun r =>
                if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩, r.val = sel)) =
              (bit || decide (∃ r ∈ insert ⟨i, hi_lt⟩ (xSuffHits m (i + 1) fun r =>
                if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩), r.val = sel)) := by
            dsimp [bit']; rw [hcb, Bool.true_and, hsel'_eq]
            by_cases his : i = sel <;> simp [his]
          rw [hwt_eq, hbit_eq]
      · have hnotok : okPair = false := by
          dsimp [okPair]; cases hbx : bx <;> cases hby : by_ <;> simp [hbx, hby] at hpair ⊢
        have hsel'_eq : sel' = m + 1 := by simp [sel', hnotok]
        have hpok_f : decide (∀ r : Fin m, i ≤ r.val →
            z ⟨m + 2 * r.val, by omega⟩ = !(z ⟨m + 2 * r.val + 1, by omega⟩)) = false :=
          decide_eq_false fun hall => hpair (hall ⟨i, hi_lt⟩ le_rfl)
        simp only [hsel'_eq, pairAcceptAt, ↓reduceIte, Bool.and_false, hpok_f, Bool.false_and]

private theorem pairNet_accept_eq (m : Nat) (yMode : Fin 3) (op : Fin 2)
    (Yset Xset : Finset (Fin m)) (sel : Nat) (hsel : sel < m + 2)
    (hY_em : sel = m ↔ Yset = ∅) (hY_sing : ∀ k : Fin m, sel = k.val ↔ Yset = {k}) :
    pairAcceptAt m yMode op sel Xset.card (decide (∃ r ∈ Xset, r.val = sel)) =
      match op with
      | 0 => decide (yMode = 0) && decide (∃ k : Fin m, Yset = {k} ∧ Xset.card = k.val + 1 ∧ k ∈ Xset)
      | 1 => decide ((yMode ≠ 0 ∧ Yset = ∅) ∨
          ∃ k : Fin m, Yset = {k} ∧ (Xset.card = 0 ∨ (Xset.card = k.val + 1 ∧ k ∉ Xset))) := by
  have hop_cases : op = 0 ∨ op = 1 := by
    rcases op with ⟨v, hv⟩
    match v with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | _ + 2 => omega
  unfold pairAcceptAt
  by_cases hdead : sel = m + 1
  · simp only [hdead, ↓reduceIte]
    have hnot_em : Yset ≠ ∅ := fun h => by have := hY_em.mpr h; omega
    have hnot_sing : ¬ ∃ k : Fin m, Yset = {k} := fun ⟨k, hk⟩ => by
      have := (hY_sing k).mpr hk; omega
    rcases hop_cases with rfl | rfl
    · dsimp only; symm; rw [Bool.and_eq_false_iff]; right
      exact decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)
    · dsimp only
      exact (decide_eq_false (by rintro (⟨_, h⟩ | ⟨k, hk, _⟩); exact hnot_em h; exact hnot_sing ⟨k, hk⟩)).symm
  · by_cases hem : sel = m
    · simp only [hem, show ¬ (m = m + 1) by omega, ↓reduceIte, Nat.lt_irrefl, false_and]
      have hyem : Yset = ∅ := hY_em.mp hem
      have hnot_sing : ¬ ∃ k : Fin m, Yset = {k} := fun ⟨k, hk⟩ => by
        rw [hyem] at hk; exact Finset.singleton_ne_empty k hk.symm
      rcases hop_cases with rfl | rfl
      · dsimp only; congr 1
        exact (decide_eq_false (fun ⟨k, hk, _⟩ => hnot_sing ⟨k, hk⟩)).symm
      · dsimp only
        by_cases hym : yMode = 0
        · have hrhs : decide ((yMode ≠ 0 ∧ Yset = ∅) ∨
              ∃ k : Fin m, Yset = {k} ∧ (Xset.card = 0 ∨ (Xset.card = k.val + 1 ∧ k ∉ Xset))) = false :=
            decide_eq_false (by rintro (⟨h0, _⟩ | ⟨k, hk, _⟩); exact h0 hym; exact hnot_sing ⟨k, hk⟩)
          rw [hrhs]; simp [hym]
        · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨fun _ => Or.inl ⟨hym, hyem⟩, fun _ => Or.inl ⟨trivial, hym⟩⟩
    · have hlt : sel < m := by omega
      let k₀ : Fin m := ⟨sel, hlt⟩
      have hk₀_sing : Yset = {k₀} := (hY_sing k₀).mp rfl
      have hne_em : Yset ≠ ∅ := by rw [hk₀_sing]; exact Finset.singleton_ne_empty _
      have hmem_iff : decide (∃ r ∈ Xset, r.val = sel) = decide (k₀ ∈ Xset) := by
        congr 1; exact propext ⟨fun ⟨r, hr, hrv⟩ => (Fin.ext hrv : r = k₀) ▸ hr, fun hk => ⟨k₀, hk, rfl⟩⟩
      simp only [hdead, ↓reduceIte, hlt, true_and, hmem_iff]
      have hk_uniq : ∀ k : Fin m, Yset = {k} → k = k₀ := fun k hk => by
        have hm := hk ▸ Finset.mem_singleton_self k
        rw [hk₀_sing, Finset.mem_singleton] at hm; exact hm
      rcases hop_cases with rfl | rfl
      · dsimp only; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨hy0, hw, hb⟩ => ⟨hy0, k₀, hk₀_sing, hw, hb⟩,
          fun ⟨hy0, k, hk, hrest⟩ => by rw [hk_uniq k hk] at hrest; exact ⟨hy0, hrest⟩⟩
      · dsimp only
        simp only [hem, false_and, decide_false, Bool.false_or]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        constructor
        · rintro (h0 | ⟨hw, hnf⟩)
          · exact Or.inr ⟨k₀, hk₀_sing, Or.inl h0⟩
          · exact Or.inr ⟨k₀, hk₀_sing, Or.inr ⟨hw, fun hk => by
              rw [decide_eq_true hk] at hnf; exact Bool.noConfusion hnf⟩⟩
        · rintro (⟨_, hem'⟩ | ⟨k, hk, h0 | ⟨hw, hk'⟩⟩)
          · exact absurd hem' hne_em
          · exact Or.inl h0
          · rw [hk_uniq k hk] at hw hk'; exact Or.inr ⟨hw, decide_eq_false hk'⟩

/-- Exact correctness and `O(m^3)` ZDD size bound for `pairNet m yMode op flipCount`. -/
theorem pairNet_eval (m : Nat) (yMode : Fin 3) (op : Fin 2) (flipCount : Bool) :
    (pairNet m yMode op flipCount).eval = evalPairNetSpec m yMode op flipCount ∧
    zddSize (Equiv.refl (Fin (m + 2 * m))) (evalPairNetSpec m yMode op flipCount) ≤
      2 + 12 * m * (m + 2) * (m + 1) := by
  have hev : ∀ z, (pairNet m yMode op flipCount).eval z =
      evalPairNetSpec m yMode op flipCount z := fun z => by
    unfold LinearNetwork.eval
    rw [pairNet_yRun m yMode op flipCount m le_rfl z]
    have hys := yFold_spec m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m le_rfl
    have hdec := decSel_encSel (m := m) (bit := false) hys.1 (Nat.succ_pos m)
    let s0 : Fin ((pairNet m yMode op flipCount).cap ⟨m + 2 * 0, by omega⟩) :=
      ⟨(encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m) 0 false).val * 2,
        pairCap_mul2_lt
          (encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m) 0 false).isLt⟩
    have hbase : (⟨s0.val / 2, pairCap_div2_lt (m := m) s0.isLt⟩ : Fin ((m + 2) * (m + 1) * 2)) =
        encSel m (yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m) 0 false :=
      Fin.ext (by dsimp [s0]; omega)
    have hrun := pairNet_pairRun m yMode op flipCount m 0 (Nat.zero_le m) le_rfl s0 z
      (by rw [hbase, hdec.1]; exact hys.1) (by rw [hbase, hdec.2.1]; exact Nat.succ_pos m)
    rw [runFrom_cast (pairNet m yMode op flipCount) (k := m) (k' := m + 2 * 0) (by omega)
      (by omega) (by omega) (s' := s0) rfl z, hrun, hbase, hdec.1, hdec.2.1, hdec.2.2]
    dsimp only; rw [Nat.zero_add, Bool.false_or]
    have hx_le : (xSuffHits m 0 fun r =>
        if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (xSuffHits m 0 fun r =>
        if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩)
    rw [Nat.min_eq_left hx_le]
    let Yset := Finset.univ.filter fun k : Fin m =>
      if yMode == 2 then z ⟨k.val, by omega⟩ = false else z ⟨k.val, by omega⟩ = true
    let Xset := Finset.univ.filter fun i : Fin m =>
      (if flipCount then z ⟨m + 2 * i.val + 1, by omega⟩ else z ⟨m + 2 * i.val, by omega⟩) = true
    have hY_eq : yPrefixHits m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m = Yset := by
      ext j; simp [yPrefixHits, Yset]
    have hX_eq : xSuffHits m 0 (fun r =>
        if flipCount then z ⟨m + 2 * r.val + 1, by omega⟩ else z ⟨m + 2 * r.val, by omega⟩) = Xset := by
      ext i; simp [xSuffHits, Xset]
    rw [hX_eq]
    have hY_em : yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m = m ↔ Yset = ∅ := by
      rw [← hY_eq]; exact hys.2.1
    have hY_sing : ∀ k : Fin m, yFold m (yMode == 2) (fun j => z ⟨j.val, by omega⟩) m = k.val ↔
        Yset = {k} := by rw [← hY_eq]; exact hys.2.2
    unfold evalPairNetSpec; dsimp only
    congr 1
    · congr 1; simp
    · exact pairNet_accept_eq m yMode op Yset Xset _ hys.1 hY_em hY_sing
  have hlem := nakamura24_lemma15 (Equiv.refl (Fin (m + 2 * m))) (pairNet m yMode op flipCount)
  rw [funext hev] at hlem
  have hcap : ∀ k, (pairNet m yMode op flipCount).cap k = (m + 2) * (m + 1) * 2 * 2 := fun _ => rfl
  have hsum : 2 + ∑ k : Fin (m + 2 * m), (pairNet m yMode op flipCount).cap k.castSucc =
      2 + 12 * m * (m + 2) * (m + 1) := by
    simp only [hcap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  exact ⟨funext hev, hsum ▸ hlem.2.2.2⟩

/-! ### Explicit `compileListZDD` Polynomial Gadgets and Order-Independent Blowup Transfer -/

/-- Canonical embedding `i ↦ m + i` from `Fin m` to `Fin (2 * m)`. -/
def embX (m : Nat) : Fin m → Fin (2 * m) := fun i => ⟨m + i.val, by omega⟩

/-- Injectivity of `embX`. -/
theorem embX_inj (m : Nat) : Function.Injective (embX m) := fun a b h => by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [embX] at this; omega

/-- Canonical embedding `i ↦ m + i` (`Fin.natAdd m`) from `Fin (2 * m)` to `Fin (m + 2 * m)`. -/
def embPairs (m : Nat) : Fin (2 * m) → Fin (m + 2 * m) := Fin.natAdd m

/-- Injectivity of `embPairs`. -/
theorem embPairs_inj (m : Nat) : Function.Injective (embPairs m) := Fin.natAdd_injective _ _

/-- Polynomial-size family `{Y_all}` on `2 * m` variables. -/
def yAllSingleFamily (m : Nat) : SetFamily (2 * m) :=
  {Finset.univ.filter fun j : Fin (2 * m) => j.val < m}

/-- Polynomial-size family `{Y_all \ {y_k} | k < m}` on `2 * m` variables. -/
def yAllMinusSingFamily (m : Nat) : SetFamily (2 * m) :=
  ((List.finRange m).map fun k : Fin m =>
    Finset.univ.filter fun j : Fin (2 * m) => j.val < m ∧ j.val ≠ k.val).toFinset

/-- Polynomial-size family `{{y_k} | k < m}` on `2 * m` variables. -/
def ySingFamily (m : Nat) : SetFamily (2 * m) :=
  ((List.finRange m).map fun k : Fin m => ({⟨k.val, by omega⟩} : Finset (Fin (2 * m)))).toFinset

/-- Polynomial-size family `{∅} ∪ {{y_k} | k < m}` on `2 * m` variables. -/
def yEmptySingFamily (m : Nat) : SetFamily (2 * m) :=
  insert ∅ (ySingFamily m)

/-- Polynomial-size family `{(Y_all \ {y_k}) ∪ X_all | k < m}` on `2 * m` variables. -/
def yAllMinusSingPlusXFamily (m : Nat) : SetFamily (2 * m) :=
  ((List.finRange m).map fun k : Fin m =>
    Finset.univ.filter fun j : Fin (2 * m) => j.val ≠ k.val).toFinset

/-- Helper proving `zddSize π (familyToBool L.toFinset) ≤ 2 + L.length * N` for every `π`. -/
theorem compileListZDD_family_size {N : Nat} (π : Equiv.Perm (Fin N))
    (L : List (Finset (Fin N))) :
    zddSize π (familyToBool L.toFinset) ≤ 2 + L.length * N := by
  have hcs := compileListZDD_spec π L
  refine zddSize_le_of_wellOrdered hcs.1 (fun x => ?_) |>.trans hcs.2.2
  rw [hcs.2.1]; simp [familyToBool]

/-- Conditioning blowup transfer for `H_m` (`Theorem 4`): any output family whose `(Y, Y')`
conditioning equals `evalHW m` has exponential OBDD (`≥ 2^(m/6)`) and ZDD (`≥ 2^(m/12)` for
`84 ≤ m`) size under EVERY ordering `π`. -/
theorem transfer_hwb_blowup {m N : Nat} (hm : 0 < m) (emb : Fin m → Fin N)
    (hemb : Function.Injective emb) (Y Y' : Finset (Fin N)) (hdisj : Disjoint Y Y')
    (hrest : ∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin m, emb i ≠ j)
    (Out : SetFamily N)
    (heq : ∀ x : Fin m → Bool, (supportSet x).image emb ∪ Y ∈ Out ↔ evalHW m x = true) :
    ∀ π : Equiv.Perm (Fin N),
      (∀ G : OBDD N, WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
        2 ^ (m / 6) ≤ G.size) ∧
      (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out)) := by
  intro π
  have hcond : ∀ x : Fin m → Bool,
      condFun Y Y' (familyToBool Out) (padZero emb x) = evalHW m x := fun x => by
    rw [Bool.eq_iff_iff, condFun_familyToBool_padZero hemb Y Y' Out hrest x]; exact heq x
  refine ⟨fun G hwo heval => ?_, fun hm84 => ?_⟩
  · obtain ⟨Gp, hwo_p, hev_p, hsz_p⟩ := condFun_transfer_obdd hm emb hemb Y Y' hdisj hrest π Out G hwo heval
    have hev_hw : ∀ x, evalOBDD Gp x = evalHW m x := fun x => (hev_p x).trans (hcond x)
    exact (nakamura24_theorem4_obdd m (restrictOrder emb hemb π) Gp hwo_p hev_hw).1.trans hsz_p
  · have htr := condZDD_transfer_zddSize hm emb hemb Y Y' hrest π (familyToBool Out)
    have hfn : (fun x => condFun Y Y' (familyToBool Out) (padZero emb x)) = evalHW m := funext hcond
    rw [hfn] at htr
    have h4 := (nakamura24_theorem4_zdd m (restrictOrder emb hemb π)).1
    set a := m / 12
    have ha7 : 7 ≤ a := by omega
    have hm_ub : m + 2 ≤ 12 * a + 13 := by omega
    have hpow : m + 2 ≤ 2 ^ a := by
      have h7 : ∀ k : Nat, 12 * (7 + k) + 13 ≤ 2 ^ (7 + k) := fun k => by
        induction k with
        | zero => decide
        | succ k ih =>
          have h1 : 12 * (7 + (k + 1)) + 13 = (12 * (7 + k) + 13) + 12 := by omega
          have h2 : 2 ^ (7 + (k + 1)) = 2 * 2 ^ (7 + k) := by rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
          omega
      have hk := h7 (a - 7); rw [Nat.add_sub_of_le ha7] at hk; exact hm_ub.trans hk
    by_contra hlt
    have hlt' : zddSize π (familyToBool Out) + 1 ≤ 2 ^ a := by omega
    have h1 : 1 + (m + 1) * zddSize (restrictOrder emb hemb π) (evalHW m) ≤
        1 + (m + 1) * 2 ^ a := by
      have := Nat.mul_le_mul_left (m + 1) (htr.trans hlt')
      omega
    have h2 : 2 ≤ 2 ^ a := Nat.le_trans (by omega) hpow
    have h3 : 1 + (m + 1) * 2 ^ a < 2 ^ a * 2 ^ a := by nlinarith
    have h5 : 2 ^ a * 2 ^ a ≤ 2 ^ (m / 6) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Conditioning blowup transfer for `evalPairPartial`: handles both exact `evalPair` reductions
and intersection-closed reductions (`famClosure`). -/
theorem transfer_pair_blowup {m N : Nat} (hm : 0 < m) (emb : Fin (2 * m) → Fin N)
    (hemb : Function.Injective emb) (Y Y' : Finset (Fin N)) (hdisj : Disjoint Y Y')
    (hrest : ∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin (2 * m), emb i ≠ j)
    (Out : SetFamily N)
    (hpair : ∀ z : Fin (2 * m) → Bool, (∀ i : Fin m, z (pairX i) = !(z (pairY i))) →
      ((supportSet z).image emb ∪ Y ∈ Out ↔ evalPair m z = true))
    (hbad : ∀ z : Fin (2 * m) → Bool, (∃ j, z j = false) →
      (∃ i : Fin m, z (pairX i) = true ∧ z (pairY i) = true) →
      (supportSet z).image emb ∪ Y ∉ Out) :
    ∀ π : Equiv.Perm (Fin N),
      (∀ G : OBDD N, WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
        2 ^ (m / 72) ≤ G.size) ∧
      (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out)) := by
  intro π
  let f : (Fin (2 * m) → Bool) → Bool := fun z => condFun Y Y' (familyToBool Out) (padZero emb z)
  have hf_pair : ∀ z, (∀ i : Fin m, z (pairX i) = !(z (pairY i))) → f z = evalPair m z := fun z hc => by
    dsimp [f]; rw [Bool.eq_iff_iff, condFun_familyToBool_padZero hemb Y Y' Out hrest z]; exact hpair z hc
  have hf_bad : ∀ z, (∃ j, z j = false) → (∃ i : Fin m, z (pairX i) = true ∧ z (pairY i) = true) →
      f z = false := fun z hj hi => by
    dsimp [f]; apply Bool.eq_false_iff.mpr; intro h
    rw [condFun_familyToBool_padZero hemb Y Y' Out hrest z] at h; exact hbad z hj hi h
  refine ⟨fun G hwo heval => ?_, fun hm1872 => ?_⟩
  · obtain ⟨Gp, hwo_p, hev_p, hsz_p⟩ := condFun_transfer_obdd (by omega : 0 < 2 * m) emb hemb Y Y'
      hdisj hrest π Out G hwo heval
    exact (evalPairPartial_obdd_lb m f hf_pair hf_bad (restrictOrder emb hemb π) Gp hwo_p hev_p).trans
      hsz_p
  · have htr := condZDD_transfer_zddSize (by omega : 0 < 2 * m) emb hemb Y Y' hrest π
      (familyToBool Out)
    change zddSize (restrictOrder emb hemb π) f ≤ zddSize π (familyToBool Out) + 1 at htr
    have h4 := (evalPairPartial_zdd_lb m f hf_pair hf_bad (restrictOrder emb hemb π)).1
    set a := m / 144
    have ha13 : 13 ≤ a := by omega
    have hm_ub : 2 * m + 2 ≤ 288 * a + 289 := by omega
    have hpow : 2 * m + 2 ≤ 2 ^ a := by
      have h13 : ∀ k : Nat, 288 * (13 + k) + 289 ≤ 2 ^ (13 + k) := fun k => by
        induction k with
        | zero => decide
        | succ k ih =>
          have h1 : 288 * (13 + (k + 1)) + 289 = (288 * (13 + k) + 289) + 288 := by omega
          have h2 : 2 ^ (13 + (k + 1)) = 2 * 2 ^ (13 + k) := by rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
          omega
      have hk := h13 (a - 13); rw [Nat.add_sub_of_le ha13] at hk; exact hm_ub.trans hk
    by_contra hlt
    have hlt' : zddSize π (familyToBool Out) + 1 ≤ 2 ^ a := by omega
    have h1 : 1 + (2 * m + 1) * zddSize (restrictOrder emb hemb π) f ≤
        1 + (2 * m + 1) * 2 ^ a := by
      have := Nat.mul_le_mul_left (2 * m + 1) (htr.trans hlt')
      omega
    have h2 : 2 ≤ 2 ^ a := Nat.le_trans (by omega) hpow
    have h3 : 1 + (2 * m + 1) * 2 ^ a < 2 ^ a * 2 ^ a := by nlinarith
    have h5 : 2 ^ a * 2 ^ a ≤ 2 ^ (m / 72) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ## Section 4: Polynomial Input Constructions & Order-Independent Blowup (`Theorems 7–12`, `Sec 3.5`) -/

-- Converts a ZDD bound `≤ B` into an OBDD bound `≤ 1 + (N + 1) * B` (`Lemma 2` / `Sec 3.5`).
private theorem obdd_poly_of_zdd {N : Nat} (π : Equiv.Perm (Fin N)) (F : SetFamily N)
    {B : Nat} (hB : zddSize π (familyToBool F) ≤ B) :
    obddSize π (familyToBool F) ≤ 1 + (N + 1) * B :=
  (nakamura24_lemma2_obdd_le_zdd π (familyToBool F)).1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (N + 1) hB) 1)

-- Product OBDD bound for intersection under any variable ordering `π`.
private theorem obddSize_inter_le {N : Nat} (π : Equiv.Perm (Fin N))
    (f g : (Fin N → Bool) → Bool) :
    obddSize π (fun x => f x && g x) ≤ obddSize π f * obddSize π g := by
  have hf := canonicalOBDD_spec π f; have hg := canonicalOBDD_spec π g
  have hred := bddApply_isReduced (· && ·) π (canonicalOBDD π f) (canonicalOBDD π g)
    hf.1.wellOrdered hg.1.wellOrdered
  have hev := bddApply_eval (· && ·) π (canonicalOBDD π f) (canonicalOBDD π g)
    hf.1.wellOrdered hg.1.wellOrdered
  have hsz := (bryant86_apply_poly_size (· && ·) π (canonicalOBDD π f) (canonicalOBDD π g)
    hf.1.wellOrdered hg.1.wellOrdered).1
  refine (obddSize_le_of_wellOrdered hred.wellOrdered fun x => ?_).trans hsz
  rw [hev x, hf.2 x, hg.2 x]

private def yPref2m (m : Nat) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) => j.val < m

private def ySing2m (m : Nat) (k : Fin m) : Finset (Fin (2 * m)) := {⟨k.val, by omega⟩}

private theorem yPref2m_rest (m : Nat) (useY : Bool) (j : Fin (2 * m)) :
    (j ∈ (if useY then yPref2m m else ∅) ∨ j ∈ (if useY then ∅ else yPref2m m)) ↔
      ∀ i : Fin m, embX m i ≠ j := by
  have hdisj : j ∈ yPref2m m ↔ ∀ i : Fin m, embX m i ≠ j := by
    simp only [yPref2m, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hlt i heq => by have := congrArg Fin.val heq; dsimp [embX] at this; omega, fun h => ?_⟩
    by_contra hge; exact h ⟨j.val - m, by omega⟩ (Fin.ext (by dsimp [embX]; omega))
  cases useY <;> simp [hdisj]

private theorem embX_prefix_part {m : Nat} (x : Fin m → Bool) (useY : Bool) :
    Finset.univ.filter (fun i : Fin m =>
      embX m i ∈ (supportSet x).image (embX m) ∪ (if useY then yPref2m m else ∅)) = supportSet x := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
    mem_supportSet]
  refine ⟨fun h => ?_, fun hx => Or.inl ⟨i, hx, rfl⟩⟩
  rcases h with ⟨a, ha, hai⟩ | hy
  · rwa [embX_inj m hai] at ha
  · exfalso; cases useY <;> simp [yPref2m] at hy; dsimp [embX] at hy; omega

private theorem filter_embX_union_ySing {m : Nat} (S : Finset (Fin m)) (k : Fin m) :
    (Finset.univ.filter fun i : Fin m => embX m i ∈ S.image (embX m) ∪ ySing2m m k) = S := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
    ySing2m, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun hi => Or.inl ⟨i, hi, rfl⟩⟩
  rcases h with ⟨a, ha, hai⟩ | h0
  · rwa [embX_inj m hai] at ha
  · exfalso; have := congrArg Fin.val h0; dsimp [embX] at this; omega

private theorem filter_y_union_embX {m : Nat} (S : Finset (Fin m)) (k : Fin m) :
    (Finset.univ.filter fun j : Fin m =>
      (⟨j.val, by omega⟩ : Fin (2 * m)) ∈ S.image (embX m) ∪ ySing2m m k) = {k} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
    ySing2m, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun hj => Or.inr (Fin.ext (@congrArg (Fin m) Nat _ _ Fin.val hj))⟩
  rcases h with ⟨i, _, hi⟩ | hj
  · exfalso; have := congrArg Fin.val hi; dsimp [embX] at this; omega
  · exact Fin.ext (@congrArg (Fin (2 * m)) Nat _ _ Fin.val hj)

private theorem hwb2m_transfer {m : Nat} (hm : 0 < m) (useY : Bool) (Out : SetFamily (2 * m))
    (heq : ∀ x : Fin m → Bool,
      (supportSet x).image (embX m) ∪ (if useY then yPref2m m else ∅) ∈ Out ↔ evalHW m x = true) :
    ∀ π : Equiv.Perm (Fin (2 * m)),
      (∀ G : OBDD (2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
        2 ^ (m / 6) ≤ G.size) ∧
      (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out)) :=
  transfer_hwb_blowup hm (embX m) (embX_inj m)
    (if useY then yPref2m m else ∅) (if useY then ∅ else yPref2m m)
    (by cases useY <;> simp [Finset.disjoint_left]) (yPref2m_rest m useY) Out heq

private theorem blowup_m0_triv {m N d₁ d₂ : Nat} (hm0 : m = 0) (Out : SetFamily N)
    (hmc : d₂ ≤ 0 → False) :
    ∀ π : Equiv.Perm (Fin N),
      (∀ G : OBDD N, WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
        2 ^ (m / d₁) ≤ G.size) ∧
      (d₂ ≤ m → 2 ^ (m / (2 * d₁)) ≤ zddSize π (familyToBool Out)) := by
  subst hm0; intro π
  exact ⟨fun G hwo _ => by rw [Nat.zero_div, Nat.pow_zero]; exact hwo.size_pos,
    fun h => absurd h hmc⟩

private theorem yset_famAssign_false {m : Nat} (T : Finset (Fin (2 * m))) :
    (Finset.univ.filter fun k : Fin m =>
      if false then famAssign T ⟨k.val, by omega⟩ = false else famAssign T ⟨k.val, by omega⟩ = true) =
    Finset.univ.filter fun k : Fin m => (⟨k.val, by omega⟩ : Fin (2 * m)) ∈ T := by
  ext k; simp [famAssign]

private theorem xset_famAssign_2m {m : Nat} (T : Finset (Fin (2 * m))) :
    (Finset.univ.filter fun i : Fin m => famAssign T ⟨m + i.val, by omega⟩ = true) =
    Finset.univ.filter fun i : Fin m => embX m i ∈ T := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, famAssign_apply, decide_eq_true_eq]; rfl

private theorem evalHW_eq_exists_card {m : Nat} (x : Fin m → Bool) :
    evalHW m x = true ↔ ∃ k : Fin m, (supportSet x).card = k.val + 1 ∧ k ∈ supportSet x := by
  unfold evalHW hwb; constructor
  · intro h; by_cases hp : 0 < hammingWeight x
    · simp only [hp, ↓reduceDIte] at h
      have hle := hammingWeight_le x; have hcard : (supportSet x).card = hammingWeight x := rfl
      refine ⟨⟨hammingWeight x - 1, by omega⟩, by dsimp; omega, ?_⟩
      simpa [mem_supportSet] using h
    · simp only [hp, ↓reduceDIte] at h; cases h
  · rintro ⟨k, hcard, hk⟩
    have hp : 0 < hammingWeight x := by change 0 < (supportSet x).card; omega
    simp only [hp, ↓reduceDIte]
    have hhw : hammingWeight x = (supportSet x).card := rfl
    have hidx : (⟨hammingWeight x - 1, by have := hammingWeight_le x; omega⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [hhw]; omega)
    rw [hidx]; exact (mem_supportSet x k).mp hk

private theorem selectorSpec_mem_iff {m : Nat} (op : Fin 3) (A : Finset (Fin (2 * m))) :
    A ∈ boolToFamily (evalSelectorSpec m false op) ↔
      let Y := Finset.univ.filter fun j : Fin m => (⟨j.val, by omega⟩ : Fin (2 * m)) ∈ A
      let X := Finset.univ.filter fun i : Fin m => embX m i ∈ A
      match op with
      | 0 => ∃ k : Fin m, Y = {k} ∧ X.card = k.val + 1 ∧ k ∈ X
      | 1 => ∃ k : Fin m, Y = {k} ∧ 0 < X.card ∧ (X.card = k.val + 1 → k ∈ X)
      | 2 => Y = ∅ ∨ ∃ k : Fin m, Y = {k} ∧ (X.card = 0 ∨ (X.card = k.val + 1 → k ∉ X)) := by
  rw [mem_boolToFamily]; unfold evalSelectorSpec
  simp only [yset_famAssign_false, xset_famAssign_2m]
  rcases op with ⟨v, hv⟩; match v with
  | 0 | 1 | 2 => simp [decide_eq_true_eq]
  | _ + 3 => omega

private theorem yAllMinusSing_mem_iff {m : Nat} (B : Finset (Fin (2 * m))) :
    B ∈ yAllMinusSingFamily m ↔
      ∃ k : Fin m, B = Finset.univ.filter fun j : Fin (2 * m) => j.val < m ∧ j.val ≠ k.val := by
  simp [yAllMinusSingFamily, List.mem_finRange, eq_comm]

private theorem ySing_mem_iff {m : Nat} (B : Finset (Fin (2 * m))) :
    B ∈ ySingFamily m ↔ ∃ k : Fin m, B = ySing2m m k := by
  simp [ySingFamily, ySing2m, List.mem_finRange, eq_comm]

private theorem split2m_eq {m : Nat} {A C : Finset (Fin (2 * m))}
    (hy : ∀ j : Fin m, (⟨j.val, by omega⟩ : Fin (2 * m)) ∈ A ↔
      (⟨j.val, by omega⟩ : Fin (2 * m)) ∈ C)
    (hx : ∀ i : Fin m, embX m i ∈ A ↔ embX m i ∈ C) : A = C := by
  ext u; by_cases hu : u.val < m
  · exact hy ⟨u.val, hu⟩
  · have := hx ⟨u.val - m, by omega⟩
    have heq : embX m ⟨u.val - m, by omega⟩ = u := Fin.ext (by dsimp [embX]; omega)
    rwa [heq] at this

/-- **Theorem 7 (Nakamura et al. 2024 — `Join`, `DisjointJoin`, `JointJoin`, `Meet`, `Delta`):**
All five polynomial-ZDD (and polynomial-OBDD via `Lemma 2`) set-family inputs blow up to
exponential ZDD (`≥ 2^(m/12)` for `m ≥ 84`) and OBDD (`≥ 2^(m/6)`) size under every `π`. -/
theorem nakamura24_theorem7_algebra_blowup (m : Nat) :
    let E := boolToFamily (evalSelectorSpec m false 0)
    (zddSize (Equiv.refl _) (familyToBool E) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
     zddSize (Equiv.refl _) (familyToBool (yAllMinusSingFamily m)) ≤ 2 + m * (2 * m) ∧
     zddSize (Equiv.refl _) (familyToBool (yAllSingleFamily m)) ≤ 2 + 1 * (2 * m) ∧
     zddSize (Equiv.refl _) (familyToBool (yAllMinusSingPlusXFamily m)) ≤ 2 + m * (2 * m) ∧
     zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) ∧
     obddSize (Equiv.refl _) (familyToBool E) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
     obddSize (Equiv.refl _) (familyToBool (yAllMinusSingFamily m)) ≤
       1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
     obddSize (Equiv.refl _) (familyToBool (yAllSingleFamily m)) ≤ 1 + (2 * m + 1) * (2 + 2 * m) ∧
     obddSize (Equiv.refl _) (familyToBool (yAllMinusSingPlusXFamily m)) ≤
       1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
     obddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 1 + (2 * m + 1) * (2 + m * (2 * m))) ∧
    ∀ Out ∈ [famJoin E (yAllMinusSingFamily m), famDisjointJoin E (yAllMinusSingFamily m),
        famJointJoin E (yAllSingleFamily m), famMeet E (yAllMinusSingPlusXFamily m),
        famDelta E (ySingFamily m)],
      ∀ π : Equiv.Perm (Fin (2 * m)),
        (∀ G : OBDD (2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
          2 ^ (m / 6) ≤ G.size) ∧
        (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out)) := by
  intro E
  have hE : zddSize (Equiv.refl _) (familyToBool E) ≤ 2 + 4 * m * (m + 2) * (m + 1) := by
    dsimp [E]; rw [familyToBool_boolToFamily]; exact (selectorNet_eval m false 0).2
  have hM := compileListZDD_family_size (Equiv.refl (Fin (2 * m)))
    ((List.finRange m).map fun k : Fin m => Finset.univ.filter fun j : Fin (2 * m) => j.val < m ∧ j.val ≠ k.val)
  have hS := compileListZDD_family_size (Equiv.refl (Fin (2 * m)))
    [Finset.univ.filter fun j : Fin (2 * m) => j.val < m]
  have hP := compileListZDD_family_size (Equiv.refl (Fin (2 * m)))
    ((List.finRange m).map fun k : Fin m => Finset.univ.filter fun j : Fin (2 * m) => j.val ≠ k.val)
  have hG := compileListZDD_family_size (Equiv.refl (Fin (2 * m)))
    ((List.finRange m).map fun k : Fin m => ySing2m m k)
  have hS_eq : ([Finset.univ.filter fun j : Fin (2 * m) => j.val < m] : List _).toFinset =
      yAllSingleFamily m := by ext; simp [yAllSingleFamily]
  rw [hS_eq] at hS
  simp only [List.length_map, List.length_finRange, List.length_singleton] at hM hS hP hG
  change zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) at hG
  refine ⟨⟨hE, hM, hS, hP, hG, obdd_poly_of_zdd _ _ hE, obdd_poly_of_zdd _ _ hM,
    by simpa using obdd_poly_of_zdd _ _ hS, obdd_poly_of_zdd _ _ hP, obdd_poly_of_zdd _ _ hG⟩, ?_⟩
  by_cases hm0 : m = 0
  · intro Out _ π; exact blowup_m0_triv hm0 Out (by omega) π
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hWit : ∀ x : Fin m → Bool, evalHW m x = true → ∃ k : Fin m,
        (supportSet x).image (embX m) ∪ ySing2m m k ∈ E := fun x hx => by
      obtain ⟨k, hck, hkx⟩ := (evalHW_eq_exists_card x).mp hx
      refine ⟨k, (selectorSpec_mem_iff 0 _).mpr ⟨k, filter_y_union_embX _ k, ?_, ?_⟩⟩
      · rw [filter_embX_union_ySing]; exact hck
      · rw [filter_embX_union_ySing]; exact hkx
    have hBack : ∀ {x : Fin m → Bool} {A B : Finset (Fin (2 * m))} (useY : Bool), A ∈ E →
        (∀ i : Fin m, embX m i ∈ B ↔ embX m i ∈ A) →
        B = ((supportSet x).image (embX m) ∪ (if useY then yPref2m m else ∅)) →
        evalHW m x = true := by
      intro x A B useY hAE hX hBT
      obtain ⟨k, _, hcard, hmem⟩ := (selectorSpec_mem_iff 0 A).mp hAE
      have hX_eq : (Finset.univ.filter fun i : Fin m => embX m i ∈ A) = supportSet x := by
        rw [← embX_prefix_part x useY]; ext i; simp [← hBT, hX i]
      exact (evalHW_eq_exists_card x).mpr ⟨k, by rw [← hX_eq]; exact hcard, by simpa [← hX_eq] using hmem⟩
    intro Out hOut
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOut
    rcases hOut with rfl | rfl | rfl | rfl | rfl
    · refine hwb2m_transfer hm true _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hx
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
        obtain ⟨k, hBk⟩ := (yAllMinusSing_mem_iff p.2).mp hB
        exact hBack true hA (fun i => by
          simp [hBk, show ¬ (embX m i).val < m by dsimp [embX]; omega]) hpeq
      · obtain ⟨k, hA⟩ := hWit x hx
        let B := Finset.univ.filter fun j : Fin (2 * m) => j.val < m ∧ j.val ≠ k.val
        refine Finset.mem_image.mpr ⟨(_, B), Finset.mem_product.mpr ⟨hA, (yAllMinusSing_mem_iff B).mpr ⟨k, rfl⟩⟩,
          split2m_eq (fun j => by simp [yPref2m, ySing2m, B, j.isLt]; by_cases hjk : j.val = k.val <;>
            simp [hjk, Fin.ext_iff]) (fun i => by
            simp only [Finset.mem_union, Finset.mem_image, ySing2m, Finset.mem_singleton, B,
              yPref2m, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, mem_supportSet]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h with (⟨a, ha, hai⟩ | ha) | ⟨hlt, _⟩
              · exact Or.inl ⟨a, ha, hai⟩
              · exfalso; have := congrArg Fin.val ha; dsimp [embX] at this; omega
              · exfalso; dsimp [embX] at hlt; omega
            · rcases h with ⟨a, ha, hai⟩ | hlt
              · exact Or.inl (Or.inl ⟨a, ha, hai⟩)
              · exfalso; dsimp [embX] at hlt; omega)⟩
    · refine hwb2m_transfer hm true _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hx
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        obtain ⟨k, hBk⟩ := (yAllMinusSing_mem_iff p.2).mp hB
        exact hBack true hA (fun i => by
          simp [hBk, show ¬ (embX m i).val < m by dsimp [embX]; omega]) hpeq
      · obtain ⟨k, hA⟩ := hWit x hx
        let B := Finset.univ.filter fun j : Fin (2 * m) => j.val < m ∧ j.val ≠ k.val
        refine Finset.mem_image.mpr ⟨(_, B), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hA, (yAllMinusSing_mem_iff B).mpr ⟨k, rfl⟩⟩,
            Finset.disjoint_left.mpr fun u hu1 hu2 => by
              simp only [Finset.mem_union, Finset.mem_image, ySing2m, Finset.mem_singleton,
                B, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
              rcases hu1 with ⟨i, _, rfl⟩ | rfl
              · dsimp [embX] at hu2; omega
              · exact hu2.2 rfl⟩,
          split2m_eq (fun j => by simp [yPref2m, ySing2m, B, j.isLt]; by_cases hjk : j.val = k.val <;>
            simp [hjk, Fin.ext_iff]) (fun i => by
            simp only [Finset.mem_union, Finset.mem_image, ySing2m, Finset.mem_singleton, B,
              yPref2m, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, mem_supportSet]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h with (⟨a, ha, hai⟩ | ha) | ⟨hlt, _⟩
              · exact Or.inl ⟨a, ha, hai⟩
              · exfalso; have := congrArg Fin.val ha; dsimp [embX] at this; omega
              · exfalso; dsimp [embX] at hlt; omega
            · rcases h with ⟨a, ha, hai⟩ | hlt
              · exact Or.inl (Or.inl ⟨a, ha, hai⟩)
              · exfalso; dsimp [embX] at hlt; omega)⟩
    · refine hwb2m_transfer hm true _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hx
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hBy : p.2 = yPref2m m := by simpa [yAllSingleFamily, yPref2m] using hB
        exact hBack true hA (fun i => by
          simp [hBy, yPref2m, show ¬ (embX m i).val < m by dsimp [embX]; omega]) hpeq
      · obtain ⟨k, hA⟩ := hWit x hx
        refine Finset.mem_image.mpr ⟨(_, yPref2m m), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hA, by simp [yAllSingleFamily, yPref2m]⟩, fun hd =>
            Finset.disjoint_left.mp hd (Finset.mem_union_right _ (Finset.mem_singleton_self _))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)⟩,
          split2m_eq (fun j => by simp [yPref2m, j.isLt]) (fun i => by
            simp only [Finset.mem_union, Finset.mem_image, ySing2m, Finset.mem_singleton,
              yPref2m, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, mem_supportSet]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h with (⟨a, ha, hai⟩ | ha) | hlt
              · exact Or.inl ⟨a, ha, hai⟩
              · exfalso; have := congrArg Fin.val ha; dsimp [embX] at this; omega
              · exfalso; dsimp [embX] at hlt; omega
            · rcases h with ⟨a, ha, hai⟩ | hlt
              · exact Or.inl (Or.inl ⟨a, ha, hai⟩)
              · exfalso; dsimp [embX] at hlt; omega)⟩
    · refine hwb2m_transfer hm false _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hx
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
        simp only [yAllMinusSingPlusXFamily, List.mem_toFinset, List.mem_map, List.mem_finRange,
          true_and] at hB; obtain ⟨k, hBk⟩ := hB
        exact hBack false hA (fun i => by
          simp [← hBk, show (embX m i).val ≠ k.val by dsimp [embX]; omega]) hpeq
      · obtain ⟨k, hA⟩ := hWit x hx
        let B := Finset.univ.filter fun j : Fin (2 * m) => j.val ≠ k.val
        refine Finset.mem_image.mpr ⟨(_, B), Finset.mem_product.mpr ⟨hA, by
            simp only [yAllMinusSingPlusXFamily, List.mem_toFinset, List.mem_map, List.mem_finRange,
              true_and]; exact ⟨k, rfl⟩⟩,
          split2m_eq (fun j => by
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, ySing2m,
              Finset.mem_singleton, B, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
            constructor
            · rintro ⟨⟨a, _, ha⟩ | he, hne⟩
              · exfalso; have := congrArg Fin.val ha; dsimp [embX] at this; omega
              · exfalso; exact hne (@congrArg (Fin (2 * m)) Nat _ _ Fin.val he)
            · rintro ⟨a, _, ha⟩; exfalso; have := congrArg Fin.val ha; dsimp [embX] at this; omega)
            (fun i => by
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, ySing2m,
              Finset.mem_singleton, B, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
            constructor
            · rintro ⟨⟨a, ha, hai⟩ | he, _⟩
              · exact ⟨a, ha, hai⟩
              · exfalso; have := congrArg Fin.val he; dsimp [embX] at this; omega
            · rintro ⟨a, ha, hai⟩; refine ⟨Or.inl ⟨a, ha, hai⟩, by dsimp [embX]; omega⟩)⟩
    · refine hwb2m_transfer hm false _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hx
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
        obtain ⟨k, hBk⟩ := (ySing_mem_iff p.2).mp hB
        exact hBack false hA (fun i => by
          have hne : embX m i ≠ ⟨k.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [embX] at this; omega
          simp [hBk, ySing2m, Finset.mem_symmDiff, hne]) hpeq
      · obtain ⟨k, hA⟩ := hWit x hx
        refine Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hA, (ySing_mem_iff _).mpr ⟨k, rfl⟩⟩,
          split2m_eq (fun j => by
            simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_image, ySing2m,
              Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
            constructor
            · rintro (⟨⟨i, _, hi⟩ | h1, h2⟩ | ⟨h2, h1⟩)
              · exfalso; have := congrArg Fin.val hi; dsimp [embX] at this; omega
              · exact absurd h1 h2
              · exfalso; exact h1 (Or.inr h2)
            · rintro ⟨i, _, hi⟩; exfalso; have := congrArg Fin.val hi; dsimp [embX] at this; omega)
            (fun i => by
            simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_image, ySing2m,
              Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
            constructor
            · rintro (⟨⟨a, ha, hai⟩ | h1, _⟩ | ⟨h2, _⟩)
              · exact ⟨a, ha, hai⟩
              · exfalso; have := congrArg Fin.val h1; dsimp [embX] at this; omega
              · exfalso; have := congrArg Fin.val h2; dsimp [embX] at this; omega
            · rintro ⟨a, ha, hai⟩; left; refine ⟨Or.inl ⟨a, ha, hai⟩, fun h => ?_⟩
              have := congrArg Fin.val h; dsimp [embX] at this; omega)⟩

/-- **Theorem 8 (Nakamura et al. 2024 — `Quotient` and `Remainder`):**
Both `famQuotient` and `famRemainder` blow up from `O(m^3)` ZDDs (and `O(m^4)` OBDDs) to
exponential ZDD (`≥ 2^(m/12)` for `m ≥ 84`) and OBDD (`≥ 2^(m/6)`) size under every `π`. -/
theorem nakamura24_theorem8_quotient_remainder_blowup (m : Nat) :
    let Fq := boolToFamily (evalSelectorSpec m false 1)
    let Fr := boolToFamily (evalSelectorSpec m false 2)
    (zddSize (Equiv.refl _) (familyToBool Fq) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
     zddSize (Equiv.refl _) (familyToBool Fr) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
     zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) ∧
     zddSize (Equiv.refl _) (familyToBool (yEmptySingFamily m)) ≤ 2 + (m + 1) * (2 * m) ∧
     obddSize (Equiv.refl _) (familyToBool Fq) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
     obddSize (Equiv.refl _) (familyToBool Fr) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
     obddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
     obddSize (Equiv.refl _) (familyToBool (yEmptySingFamily m)) ≤
       1 + (2 * m + 1) * (2 + (m + 1) * (2 * m))) ∧
    ∀ Out ∈ [famQuotient Fq (ySingFamily m), famRemainder Fr (yEmptySingFamily m)],
      ∀ π : Equiv.Perm (Fin (2 * m)),
        (∀ G : OBDD (2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
          2 ^ (m / 6) ≤ G.size) ∧
        (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out)) := by
  intro Fq Fr
  have hFq : zddSize (Equiv.refl _) (familyToBool Fq) ≤ 2 + 4 * m * (m + 2) * (m + 1) := by
    dsimp [Fq]; rw [familyToBool_boolToFamily]; exact (selectorNet_eval m false 1).2
  have hFr : zddSize (Equiv.refl _) (familyToBool Fr) ≤ 2 + 4 * m * (m + 2) * (m + 1) := by
    dsimp [Fr]; rw [familyToBool_boolToFamily]; exact (selectorNet_eval m false 2).2
  have hG := compileListZDD_family_size (Equiv.refl (Fin (2 * m))) ((List.finRange m).map (ySing2m m))
  have hGE := compileListZDD_family_size (Equiv.refl (Fin (2 * m)))
    (∅ :: (List.finRange m).map (ySing2m m))
  simp only [List.length_map, List.length_finRange, List.length_cons, List.toFinset_cons] at hG hGE
  change zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) at hG
  change zddSize (Equiv.refl _) (familyToBool (yEmptySingFamily m)) ≤ 2 + (m + 1) * (2 * m) at hGE
  refine ⟨⟨hFq, hFr, hG, hGE, obdd_poly_of_zdd _ _ hFq, obdd_poly_of_zdd _ _ hFr,
    obdd_poly_of_zdd _ _ hG, obdd_poly_of_zdd _ _ hGE⟩, ?_⟩
  by_cases hm0 : m = 0
  · intro Out _ π; exact blowup_m0_triv hm0 Out (by omega) π
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hGne : ySingFamily m ≠ ∅ := fun h => by
      have hm0' : ySing2m m ⟨0, hm⟩ ∈ ySingFamily m := (ySing_mem_iff _).mpr ⟨⟨0, hm⟩, rfl⟩
      rw [h] at hm0'; exact Finset.notMem_empty _ hm0'
    have hGEne : yEmptySingFamily m ≠ ∅ := Finset.insert_ne_empty _ _
    intro Out hOut
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOut
    rcases hOut with rfl | rfl
    · refine hwb2m_transfer hm false _ fun x => ?_
      simp only [famQuotient, hGne, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_powerset, Bool.false_eq_true, Finset.union_empty]
      constructor
      · rintro ⟨_, hall⟩
        obtain ⟨_, _, hpos, _⟩ := (selectorSpec_mem_iff 1 _).mp (hall _ ((ySing_mem_iff _).mpr ⟨⟨0, hm⟩, rfl⟩)).1
        rw [filter_embX_union_ySing] at hpos
        let k' : Fin m := ⟨(supportSet x).card - 1, by
          have := Finset.card_le_univ (supportSet x); simp [Fintype.card_fin] at this; omega⟩
        obtain ⟨k, hyk, _, himp⟩ := (selectorSpec_mem_iff 1 _).mp (hall _ ((ySing_mem_iff _).mpr ⟨k', rfl⟩)).1
        rw [filter_y_union_embX] at hyk; rw [filter_embX_union_ySing] at himp
        have hkk : k = k' := by have := hyk ▸ Finset.mem_singleton_self k; simp at this; exact this
        rw [hkk] at himp
        have hcx : (supportSet x).card = k'.val + 1 := by dsimp [k']; omega
        exact (evalHW_eq_exists_card x).mpr ⟨k', hcx, himp hcx⟩
      · intro hx; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card x).mp hx
        have hfor : ∀ g ∈ ySingFamily m, ((supportSet x).image (embX m) ∪ g ∈ Fq) ∧
            Disjoint ((supportSet x).image (embX m)) g := fun g hg => by
          obtain ⟨k, rfl⟩ := (ySing_mem_iff g).mp hg
          refine ⟨(selectorSpec_mem_iff 1 _).mpr ⟨k, filter_y_union_embX _ k, by
              rw [filter_embX_union_ySing]; omega, fun hcw => by
              rw [filter_embX_union_ySing] at hcw ⊢
              rw [show k = kₓ from Fin.ext (by omega)]; exact hkx⟩,
            Finset.disjoint_left.mpr fun u hu1 hu2 => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
              simp only [ySing2m, Finset.mem_singleton] at hu2
              have := congrArg Fin.val hu2; dsimp [embX] at this; omega⟩
        exact ⟨⟨_, (hfor _ ((ySing_mem_iff _).mpr ⟨⟨0, hm⟩, rfl⟩)).1, Finset.subset_union_left⟩, hfor⟩
    · refine hwb2m_transfer hm false _ fun x => ?_
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, famRemainder, Finset.mem_sdiff]
      have hX_Fr : (supportSet x).image (embX m) ∈ Fr := (selectorSpec_mem_iff 2 _).mpr <| Or.inl <| by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.notMem_empty, iff_false]
        rintro ⟨i, _, hi⟩; have := congrArg Fin.val hi; dsimp [embX] at this; omega
      have hQ_iff : (supportSet x).image (embX m) ∈ famJoin (yEmptySingFamily m)
          (famQuotient Fr (yEmptySingFamily m)) ↔ ¬ evalHW m x = true := by
        constructor
        · intro hJQ; obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hJQ
          obtain ⟨hpG, hpQ⟩ := Finset.mem_product.mp hp
          have hpG0 : p.1 = ∅ := by
            simp only [yEmptySingFamily, Finset.mem_insert, ySing_mem_iff] at hpG
            rcases hpG with h0 | ⟨k, hk⟩; · exact h0
            · exfalso
              have hmem : (⟨k.val, by omega⟩ : Fin (2 * m)) ∈ (supportSet x).image (embX m) := by
                rw [← hpeq]; exact Finset.mem_union_left _ (hk ▸ Finset.mem_singleton_self _)
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
              have := congrArg Fin.val hi; dsimp [embX] at this; omega
          rw [hpG0, Finset.empty_union] at hpeq
          have hXQ : (supportSet x).image (embX m) ∈ famQuotient Fr (yEmptySingFamily m) := hpeq ▸ hpQ
          simp only [famQuotient, hGEne, ↓reduceIte, Finset.mem_filter] at hXQ
          intro hhw; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card x).mp hhw
          have hFr_k := (selectorSpec_mem_iff 2 _).mp
            (hXQ.2 _ (Finset.mem_insert_of_mem ((ySing_mem_iff _).mpr ⟨kₓ, rfl⟩))).1
          rcases hFr_k with hy0 | ⟨k, hyk, hc0 | himp⟩
          · have : kₓ ∈ Finset.univ.filter (fun j : Fin m =>
                (⟨j.val, by omega⟩ : Fin (2 * m)) ∈ (supportSet x).image (embX m) ∪ ySing2m m kₓ) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            rw [hy0] at this; exact Finset.notMem_empty _ this
          · rw [filter_embX_union_ySing] at hc0; omega
          · rw [filter_y_union_embX] at hyk; rw [filter_embX_union_ySing] at himp
            have hkk : k = kₓ := by have := hyk ▸ Finset.mem_singleton_self k; simp at this; exact this
            rw [hkk] at himp; exact (himp hcx) hkx
        · intro hnhw
          refine Finset.mem_image.mpr ⟨(∅, (supportSet x).image (embX m)), Finset.mem_product.mpr
            ⟨Finset.mem_insert_self _ _, ?_⟩, Finset.empty_union _⟩
          simp only [famQuotient, hGEne, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_powerset]
          refine ⟨⟨_, hX_Fr, le_rfl⟩, fun g hg => ?_⟩
          simp only [yEmptySingFamily, Finset.mem_insert, ySing_mem_iff] at hg
          rcases hg with rfl | ⟨k, rfl⟩
          · exact ⟨by simpa using hX_Fr, Finset.disjoint_empty_right _⟩
          · refine ⟨(selectorSpec_mem_iff 2 _).mpr <| Or.inr ⟨k, filter_y_union_embX _ k, Or.inr fun hck hmem => by
                rw [filter_embX_union_ySing] at hck hmem
                exact hnhw ((evalHW_eq_exists_card x).mpr ⟨k, hck, hmem⟩)⟩,
              Finset.disjoint_left.mpr fun u hu1 hu2 => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
                simp only [ySing2m, Finset.mem_singleton] at hu2
                have := congrArg Fin.val hu2; dsimp [embX] at this; omega⟩
      simp [hX_Fr, hQ_iff]

/-! ### Section 4b: Theorems 9–11 (`Restrict`, `Permit`, `Nonsuperset`, `Nonsubset`, `Maximal`, `Minimal`, `Closure`) -/

-- Prefix mask `Y_all = {0, ..., m - 1}` inside `Fin (m + 2 * m)`.
private def yPref3m (m : Nat) : Finset (Fin (m + 2 * m)) :=
  Finset.univ.filter fun j : Fin (m + 2 * m) => j.val < m

-- Singleton `{y_k}` (`k < m`) inside `Fin (m + 2 * m)`.
private def ySing3m (m : Nat) (k : Fin m) : Finset (Fin (m + 2 * m)) :=
  {⟨k.val, by omega⟩}

/-- Polynomial-size family `{(Y_all \ {y_k}) ∪ Pairs_all | k < m}` on `m + 2 * m` variables used in
the `famClosure` blow-up construction (`Theorem 11`). -/
def pairsYAllMinusSingFamily (m : Nat) : SetFamily (m + 2 * m) :=
  ((List.finRange m).map fun k : Fin m =>
    Finset.univ.filter fun j : Fin (m + 2 * m) => j.val ≠ k.val).toFinset

private theorem pairsYAllMinusSing_mem_iff {m : Nat} (B : Finset (Fin (m + 2 * m))) :
    B ∈ pairsYAllMinusSingFamily m ↔
      ∃ k : Fin m, B = Finset.univ.filter fun j : Fin (m + 2 * m) => j.val ≠ k.val := by
  simp [pairsYAllMinusSingFamily, List.mem_finRange, eq_comm]

private theorem yPref3m_rest (m : Nat) (useY : Bool) (j : Fin (m + 2 * m)) :
    (j ∈ (if useY then yPref3m m else ∅) ∨ j ∈ (if useY then ∅ else yPref3m m)) ↔
      ∀ i : Fin (2 * m), embPairs m i ≠ j := by
  have hdisj : j ∈ yPref3m m ↔ ∀ i : Fin (2 * m), embPairs m i ≠ j := by
    simp only [yPref3m, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hlt i heq => by have := congrArg Fin.val heq; dsimp [embPairs] at this; omega, fun h => ?_⟩
    by_contra hge; exact h ⟨j.val - m, by omega⟩ (Fin.ext (by dsimp [embPairs]; omega))
  cases useY <;> simp [hdisj]

private theorem pair3m_transfer {m : Nat} (hm : 0 < m) (useY : Bool) (Out : SetFamily (m + 2 * m))
    (hpair : ∀ z : Fin (2 * m) → Bool, (∀ i : Fin m, z (pairX i) = !(z (pairY i))) →
      ((supportSet z).image (embPairs m) ∪ (if useY then yPref3m m else ∅) ∈ Out ↔
        evalPair m z = true))
    (hbad : ∀ z : Fin (2 * m) → Bool, (∃ j, z j = false) →
      (∃ i : Fin m, z (pairX i) = true ∧ z (pairY i) = true) →
      (supportSet z).image (embPairs m) ∪ (if useY then yPref3m m else ∅) ∉ Out) :
    ∀ π : Equiv.Perm (Fin (m + 2 * m)),
      (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
        2 ^ (m / 72) ≤ G.size) ∧
      (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out)) :=
  transfer_pair_blowup hm (embPairs m) (embPairs_inj m)
    (if useY then yPref3m m else ∅) (if useY then ∅ else yPref3m m)
    (by cases useY <;> simp [Finset.disjoint_left]) (yPref3m_rest m useY) Out hpair hbad

private def pairYSet (m : Nat) (yCo : Bool) (A : Finset (Fin (m + 2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun k : Fin m =>
    if yCo then (⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∉ A
    else (⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ A

private def pairXSet (m : Nat) (flip : Bool) (A : Finset (Fin (m + 2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m =>
    if flip then embPairs m (pairY i) ∈ A else embPairs m (pairX i) ∈ A

private def pairsOk (m : Nat) (A : Finset (Fin (m + 2 * m))) : Prop :=
  ∀ i : Fin m, embPairs m (pairX i) ∈ A ↔ embPairs m (pairY i) ∉ A

private theorem mem_embPairs_union_opt {m : Nat} {z : Fin (2 * m) → Bool}
    {Y : Finset (Fin (m + 2 * m))} (hY : ∀ r : Fin (2 * m), embPairs m r ∉ Y)
    (r : Fin (2 * m)) :
    embPairs m r ∈ (supportSet z).image (embPairs m) ∪ Y ↔ z r = true := by
  simp only [Finset.mem_union, Finset.mem_image, mem_supportSet]
  refine ⟨fun h => ?_, fun hr => Or.inl ⟨r, hr, rfl⟩⟩
  rcases h with ⟨a, ha, hae⟩ | hYr
  · rwa [embPairs_inj m hae] at ha
  · exact absurd hYr (hY r)

private theorem yPref3m_no_embPairs (m : Nat) (r : Fin (2 * m)) : embPairs m r ∉ yPref3m m := by
  simp [yPref3m, embPairs]

private theorem ySing3m_no_embPairs (m : Nat) (k : Fin m) (r : Fin (2 * m)) :
    embPairs m r ∉ ySing3m m k := by
  simp only [ySing3m, Finset.mem_singleton, Fin.ext_iff, embPairs]; dsimp; omega

private theorem pairsOk_iff_comp {m : Nat} {z : Fin (2 * m) → Bool}
    {Y : Finset (Fin (m + 2 * m))} (hY : ∀ r : Fin (2 * m), embPairs m r ∉ Y) :
    pairsOk m ((supportSet z).image (embPairs m) ∪ Y) ↔
      ∀ i : Fin m, z (pairX i) = !(z (pairY i)) := by
  simp only [pairsOk, mem_embPairs_union_opt hY]
  refine forall_congr' fun i => ?_
  cases z (pairX i) <;> cases z (pairY i) <;> simp

private theorem pairXSet_union_opt {m : Nat} (z : Fin (2 * m) → Bool)
    {Y : Finset (Fin (m + 2 * m))} (hY : ∀ r : Fin (2 * m), embPairs m r ∉ Y) :
    pairXSet m false ((supportSet z).image (embPairs m) ∪ Y) = supportSet (fun i => z (pairX i)) := by
  ext i; simp [pairXSet, mem_embPairs_union_opt hY]

private theorem mem_embPairs_image {m : Nat} {z : Fin (2 * m) → Bool} (r : Fin (2 * m)) :
    embPairs m r ∈ (supportSet z).image (embPairs m) ↔ z r = true := by
  simpa only [Finset.union_empty] using
    mem_embPairs_union_opt (by simp : ∀ u : Fin (2 * m), embPairs m u ∉ (∅ : Finset _)) r

private theorem pairsOk_image {m : Nat} {z : Fin (2 * m) → Bool}
    (hcomp : ∀ i : Fin m, z (pairX i) = !(z (pairY i))) :
    pairsOk m ((supportSet z).image (embPairs m)) := by
  simpa only [Finset.union_empty] using
    (pairsOk_iff_comp (by simp : ∀ u : Fin (2 * m), embPairs m u ∉ (∅ : Finset _))).mpr hcomp

private theorem pairXSet_image {m : Nat} (z : Fin (2 * m) → Bool) :
    pairXSet m false ((supportSet z).image (embPairs m)) = supportSet (fun i => z (pairX i)) := by
  simpa only [Finset.union_empty] using
    pairXSet_union_opt z (by simp : ∀ u : Fin (2 * m), embPairs m u ∉ (∅ : Finset _))

private theorem pairXSet_congr {m : Nat} {A B : Finset (Fin (m + 2 * m))}
    (h : ∀ r : Fin (2 * m), embPairs m r ∈ A ↔ embPairs m r ∈ B) :
    pairXSet m false A = pairXSet m false B := by
  ext i; simp only [pairXSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and]; exact h (pairX i)

private theorem pair_subset_eq {m : Nat} {A B : Finset (Fin (m + 2 * m))}
    (hA : pairsOk m A) (hB : pairsOk m B)
    (hsub : ∀ r : Fin (2 * m), embPairs m r ∈ A → embPairs m r ∈ B) :
    ∀ r : Fin (2 * m), embPairs m r ∈ A ↔ embPairs m r ∈ B := by
  intro r
  refine ⟨fun hr => hsub r hr, fun hrB => ?_⟩
  rcases pair_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_contra hna
    exact ((hB i).mp hrB) (hsub (pairY i) (not_not.mp ((hA i).not.mp hna)))
  · by_contra hnb
    exact ((hB i).mp (hsub (pairX i) ((hA i).mpr hnb))) hrB

private theorem pairBaseSpec_mem_iff {m : Nat} (allY : Bool) (A : Finset (Fin (m + 2 * m))) :
    A ∈ boolToFamily (evalPairBaseSpec m allY) ↔
      (∀ k : Fin m, ((⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ A ↔ allY = true)) ∧
      pairsOk m A := by
  rw [mem_boolToFamily]; unfold evalPairBaseSpec; rw [decide_eq_true_eq]
  have hx_eq : ∀ i : Fin m, (⟨m + 2 * i.val, by omega⟩ : Fin (m + 2 * m)) = embPairs m (pairX i) :=
    fun i => Fin.ext (by simp [embPairs, pairX])
  have hy_eq : ∀ i : Fin m,
      (⟨m + 2 * i.val + 1, by omega⟩ : Fin (m + 2 * m)) = embPairs m (pairY i) :=
    fun i => Fin.ext (by simp [embPairs, pairY]; omega)
  have hp_iff : (∀ i : Fin m, famAssign A ⟨m + 2 * i.val, by omega⟩ =
      !(famAssign A ⟨m + 2 * i.val + 1, by omega⟩)) ↔ pairsOk m A := by
    refine forall_congr' fun i => ?_
    rw [hx_eq i, hy_eq i, famAssign_apply, famAssign_apply]
    by_cases h1 : embPairs m (pairX i) ∈ A <;> by_cases h2 : embPairs m (pairY i) ∈ A <;>
      simp [h1, h2]
  have hk_iff : (∀ k : Fin m, famAssign A ⟨k.val, by omega⟩ = allY) ↔
      ∀ k : Fin m, ((⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ A ↔ allY = true) := by
    refine forall_congr' fun k => ?_
    rw [famAssign_apply]; cases allY <;> simp
  exact and_congr hk_iff hp_iff

private theorem pairNetSpec_mem_iff {m : Nat} (yMode : Fin 3) (op : Fin 2)
    (A : Finset (Fin (m + 2 * m))) :
    A ∈ boolToFamily (evalPairNetSpec m yMode op false) ↔
      pairsOk m A ∧
      let Y := pairYSet m (yMode == 2) A
      let X := pairXSet m false A
      match op with
      | 0 => yMode = 0 ∧ ∃ k : Fin m, Y = {k} ∧ X.card = k.val + 1 ∧ k ∈ X
      | 1 => (yMode ≠ 0 ∧ Y = ∅) ∨
          ∃ k : Fin m, Y = {k} ∧ (X.card = 0 ∨ (X.card = k.val + 1 ∧ k ∉ X)) := by
  rw [mem_boolToFamily]; unfold evalPairNetSpec; dsimp only
  have hy_eq : (Finset.univ.filter fun k : Fin m =>
      if (yMode == 2) then famAssign A ⟨k.val, by omega⟩ = false
      else famAssign A ⟨k.val, by omega⟩ = true) = pairYSet m (yMode == 2) A := by
    ext k; cases yMode == 2 <;> simp [pairYSet, famAssign_apply]
  have hx_eq : (Finset.univ.filter fun i : Fin m =>
      (if false then famAssign A ⟨m + 2 * i.val + 1, by omega⟩
        else famAssign A ⟨m + 2 * i.val, by omega⟩) = true) = pairXSet m false A := by
    ext i
    have hx : (⟨m + 2 * i.val, by omega⟩ : Fin (m + 2 * m)) = embPairs m (pairX i) := by
      apply Fin.ext; simp [embPairs, pairX]
    simp [pairXSet, famAssign_apply, hx]
  have hp_iff : (∀ i : Fin m, famAssign A ⟨m + 2 * i.val, by omega⟩ =
      !(famAssign A ⟨m + 2 * i.val + 1, by omega⟩)) ↔ pairsOk m A := by
    refine forall_congr' fun i => ?_
    have hx : (⟨m + 2 * i.val, by omega⟩ : Fin (m + 2 * m)) = embPairs m (pairX i) := by
      apply Fin.ext; simp [embPairs, pairX]
    have hpy : (⟨m + 2 * i.val + 1, by omega⟩ : Fin (m + 2 * m)) = embPairs m (pairY i) := by
      apply Fin.ext; simp [embPairs, pairY]; omega
    rw [hx, hpy, famAssign_apply, famAssign_apply]
    by_cases h1 : embPairs m (pairX i) ∈ A <;> by_cases h2 : embPairs m (pairY i) ∈ A <;>
      simp [h1, h2]
  rw [hy_eq, hx_eq]
  rcases op with ⟨v, hv⟩
  match v with
  | 0 => simp only [Bool.and_eq_true, decide_eq_true_eq, hp_iff]
  | 1 => simp only [Bool.and_eq_true, decide_eq_true_eq, hp_iff]
  | _ + 2 => omega

private theorem yPref3m_has_y {m : Nat} (k : Fin m) :
    (⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ yPref3m m := by
  simp [yPref3m, k.isLt]

private theorem pairYSet_empty_no_pref {m : Nat} (z : Fin (2 * m) → Bool) :
    pairYSet m false ((supportSet z).image (embPairs m)) = ∅ := by
  ext k; simp only [pairYSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.notMem_empty, iff_false]
  rintro ⟨r, _, hr⟩; have := congrArg Fin.val hr; dsimp [embPairs] at this; omega

private theorem pairYSet_sing {m : Nat} (z : Fin (2 * m) → Bool) (k : Fin m) :
    pairYSet m false ((supportSet z).image (embPairs m) ∪ ySing3m m k) = {k} := by
  ext j; simp only [pairYSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union, Finset.mem_image, ySing3m, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun hj => Or.inr (Fin.ext (@congrArg (Fin m) Nat _ _ Fin.val hj))⟩
  rcases h with ⟨r, _, hr⟩ | hj
  · exfalso; have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
  · exact Fin.ext (@congrArg (Fin (m + 2 * m)) Nat _ _ Fin.val hj)

private theorem pairYSet_co_pref {m : Nat} (z : Fin (2 * m) → Bool) :
    pairYSet m true ((supportSet z).image (embPairs m) ∪ yPref3m m) = ∅ := by
  ext k; simp [pairYSet, yPref3m]

private theorem pairYSet_co_diff {m : Nat} (z : Fin (2 * m) → Bool) (k : Fin m) :
    pairYSet m true ((supportSet z).image (embPairs m) ∪ (yPref3m m \ ySing3m m k)) = {k} := by
  ext j; simp only [pairYSet, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨fun h => ?_, fun hj => ?_⟩
  · by_contra hne
    exact h (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨yPref3m_has_y j, fun hs =>
      hne (Fin.ext (by simpa [ySing3m] using hs))⟩))
  · subst hj; intro hmem
    rcases Finset.mem_union.mp hmem with him | hdiff
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp him
      have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
    · exact (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_singleton_self _)

private theorem evalPair_of_pairsOk_hwb {m : Nat} {z : Fin (2 * m) → Bool}
    (hp : ∀ i : Fin m, z (pairX i) = !(z (pairY i)))
    (hhw : evalHW m (fun i => z (pairX i)) = true) : evalPair m z = true := by
  unfold evalPair evalHW at *; rw [decide_eq_true hp, Bool.true_and, hhw]

private theorem hwb_of_evalPair {m : Nat} {z : Fin (2 * m) → Bool} (h : evalPair m z = true) :
    evalHW m (fun i => z (pairX i)) = true := by
  unfold evalPair at h; rw [Bool.and_eq_true] at h; exact h.2

private theorem not_evalHW_cases {m : Nat} (hm : 0 < m) (x : Fin m → Bool)
    (hx : evalHW m x = false) :
    (supportSet x).card = 0 ∨ ∃ k : Fin m, (supportSet x).card = k.val + 1 ∧ k ∉ supportSet x := by
  by_cases hc : (supportSet x).card = 0
  · exact Or.inl hc
  · right
    have hle : (supportSet x).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (supportSet x)
    refine ⟨⟨(supportSet x).card - 1, by omega⟩, by dsimp; omega, fun hmem => ?_⟩
    have ht := (evalHW_eq_exists_card x).mpr ⟨⟨(supportSet x).card - 1, by omega⟩,
      by dsimp; omega, hmem⟩
    rw [ht] at hx; exact Bool.noConfusion hx

private theorem pair3m_ft_mem {m : Nat} {z : Fin (2 * m) → Bool}
    (hcomp : ∀ i : Fin m, z (pairX i) = !(z (pairY i))) :
    (supportSet z).image (embPairs m) ∪ yPref3m m ∈ boolToFamily (evalPairBaseSpec m true) :=
  (pairBaseSpec_mem_iff true _).mpr
    ⟨fun k => by simp [yPref3m_has_y k], (pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp⟩

private theorem pair3m_ff_mem {m : Nat} {z : Fin (2 * m) → Bool}
    (hcomp : ∀ i : Fin m, z (pairX i) = !(z (pairY i))) :
    (supportSet z).image (embPairs m) ∪ ∅ ∈ boolToFamily (evalPairBaseSpec m false) :=
  (pairBaseSpec_mem_iff false _).mpr ⟨fun k => by
    simp only [Finset.union_empty, Finset.mem_image, Bool.false_eq_true, iff_false]
    rintro ⟨r, _, hr⟩; have := congrArg Fin.val hr; dsimp [embPairs] at this; omega,
    (pairsOk_iff_comp (by simp)).mpr hcomp⟩

private theorem pair3m_bad_not_base {m : Nat} (allY useY : Bool) {z : Fin (2 * m) → Bool}
    {i : Fin m} (hix : z (pairX i) = true) (hiy : z (pairY i) = true) :
    (supportSet z).image (embPairs m) ∪ (if useY then yPref3m m else ∅) ∉
      boolToFamily (evalPairBaseSpec m allY) := by
  intro hm
  have hp := ((pairBaseSpec_mem_iff allY _).mp hm).2 i
  cases useY <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
  · exact hp.mp ((mem_embPairs_union_opt (by simp) (pairX i)).mpr hix)
      ((mem_embPairs_union_opt (by simp) (pairY i)).mpr hiy)
  · exact hp.mp ((mem_embPairs_union_opt (yPref3m_no_embPairs m) (pairX i)).mpr hix)
      ((mem_embPairs_union_opt (yPref3m_no_embPairs m) (pairY i)).mpr hiy)

/-- **Theorem 9 (Nakamura et al. 2024 — `Restrict` and `Permit`):**
Both `famRestrict` and `famPermit` blow up from `O(m^3)` ZDDs (and `O(m^4)` OBDDs) to
exponential ZDD (`≥ 2^(m/144)` for `m ≥ 1872`) and OBDD (`≥ 2^(m/72)`) size under every `π`. -/
theorem nakamura24_theorem9_restrict_permit_blowup (m : Nat) :
    let Ft := boolToFamily (evalPairBaseSpec m true)
    let Ff := boolToFamily (evalPairBaseSpec m false)
    let G0 := boolToFamily (evalPairNetSpec m 0 0 false)
    (zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m ∧
     zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m ∧
     zddSize (Equiv.refl _) (familyToBool G0) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
     obddSize (Equiv.refl _) (familyToBool Ft) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
     obddSize (Equiv.refl _) (familyToBool Ff) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
     obddSize (Equiv.refl _) (familyToBool G0) ≤
       1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1))) ∧
    ∀ Out ∈ [famRestrict Ft G0, famPermit Ff G0],
      ∀ π : Equiv.Perm (Fin (m + 2 * m)),
        (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
          2 ^ (m / 72) ≤ G.size) ∧
        (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out)) := by
  intro Ft Ff G0
  have hFt : zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m := by
    dsimp [Ft]; rw [familyToBool_boolToFamily]; exact (pairBaseNet_eval m true).2
  have hFf : zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m := by
    dsimp [Ff]; rw [familyToBool_boolToFamily]; exact (pairBaseNet_eval m false).2
  have hG0 : zddSize (Equiv.refl _) (familyToBool G0) ≤ 2 + 12 * m * (m + 2) * (m + 1) := by
    dsimp [G0]; rw [familyToBool_boolToFamily]; exact (pairNet_eval m 0 0 false).2
  refine ⟨⟨hFt, hFf, hG0, obdd_poly_of_zdd _ _ hFt, obdd_poly_of_zdd _ _ hFf,
    obdd_poly_of_zdd _ _ hG0⟩, ?_⟩
  by_cases hm0 : m = 0
  · intro Out _ π; exact blowup_m0_triv hm0 Out (by omega) π
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    intro Out hOut
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOut
    rcases hOut with rfl | rfl
    · refine pair3m_transfer hm true _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · rw [mem_famRestrict_iff]; constructor
        · rintro ⟨_, B, hB, hBT⟩
          obtain ⟨hBp, _, k, _, hcard, hk⟩ := (pairNetSpec_mem_iff 0 0 B).mp hB
          have hpair_eq := pair_subset_eq hBp ((pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp)
            (fun r hr => hBT hr)
          have hXeq : pairXSet m false B = supportSet (fun i => z (pairX i)) :=
            (pairXSet_congr hpair_eq).trans (pairXSet_union_opt z (yPref3m_no_embPairs m))
          rw [hXeq] at hcard hk
          exact evalPair_of_pairsOk_hwb hcomp ((evalHW_eq_exists_card _).mpr ⟨k, hcard, hk⟩)
        · intro hev; obtain ⟨k, hcard, hk⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨pair3m_ft_mem hcomp, (supportSet z).image (embPairs m) ∪ ySing3m m k, ?_, ?_⟩
          · refine (pairNetSpec_mem_iff 0 0 _).mpr
              ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, rfl, k, pairYSet_sing z k, ?_⟩
            rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hcard, hk⟩
          · exact Finset.union_subset Finset.subset_union_left (fun u hu => by
              simp only [ySing3m, Finset.mem_singleton] at hu; subst hu
              exact Finset.mem_union_right _ (yPref3m_has_y k))
      · rw [mem_famRestrict_iff] at hmem
        exact pair3m_bad_not_base true true hix hiy hmem.1
    · refine pair3m_transfer hm false _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · rw [mem_famPermit_iff]; constructor
        · rintro ⟨_, B, hB, hTB⟩
          obtain ⟨hBp, _, k, _, hcard, hk⟩ := (pairNetSpec_mem_iff 0 0 B).mp hB
          have hpair_eq := pair_subset_eq ((pairsOk_iff_comp (by simp)).mpr hcomp) hBp
            (fun r hr => hTB hr)
          have hXeq : pairXSet m false B = supportSet (fun i => z (pairX i)) :=
            (pairXSet_congr hpair_eq).symm.trans
              (pairXSet_union_opt z (by simp : ∀ r, embPairs m r ∉ (∅ : Finset (Fin (m + 2 * m)))))
          rw [hXeq] at hcard hk
          exact evalPair_of_pairsOk_hwb hcomp ((evalHW_eq_exists_card _).mpr ⟨k, hcard, hk⟩)
        · intro hev; obtain ⟨k, hcard, hk⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨pair3m_ff_mem hcomp, (supportSet z).image (embPairs m) ∪ ySing3m m k, ?_, ?_⟩
          · refine (pairNetSpec_mem_iff 0 0 _).mpr
              ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, rfl, k, pairYSet_sing z k, ?_⟩
            rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hcard, hk⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
            exact Finset.subset_union_left
      · rw [mem_famPermit_iff] at hmem
        exact pair3m_bad_not_base false false hix hiy hmem.1

/-- **Theorem 10 (Nakamura et al. 2024 — `Nonsuperset` and `Nonsubset`):**
Both `famNonsuperset` and `famNonsubset` blow up from `O(m^3)` ZDDs (and `O(m^4)` OBDDs) to
exponential ZDD (`≥ 2^(m/144)` for `m ≥ 1872`) and OBDD (`≥ 2^(m/72)`) size under every `π`. -/
theorem nakamura24_theorem10_nonsuperset_nonsubset_blowup (m : Nat) :
    let Ft := boolToFamily (evalPairBaseSpec m true)
    let Ff := boolToFamily (evalPairBaseSpec m false)
    let G1 := boolToFamily (evalPairNetSpec m 0 1 false)
    (zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m ∧
     zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m ∧
     zddSize (Equiv.refl _) (familyToBool G1) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
     obddSize (Equiv.refl _) (familyToBool Ft) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
     obddSize (Equiv.refl _) (familyToBool Ff) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
     obddSize (Equiv.refl _) (familyToBool G1) ≤
       1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1))) ∧
    ∀ Out ∈ [famNonsuperset Ft G1, famNonsubset Ff G1],
      ∀ π : Equiv.Perm (Fin (m + 2 * m)),
        (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
          2 ^ (m / 72) ≤ G.size) ∧
        (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out)) := by
  intro Ft Ff G1
  have hFt : zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m := by
    dsimp [Ft]; rw [familyToBool_boolToFamily]; exact (pairBaseNet_eval m true).2
  have hFf : zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m := by
    dsimp [Ff]; rw [familyToBool_boolToFamily]; exact (pairBaseNet_eval m false).2
  have hG1 : zddSize (Equiv.refl _) (familyToBool G1) ≤ 2 + 12 * m * (m + 2) * (m + 1) := by
    dsimp [G1]; rw [familyToBool_boolToFamily]; exact (pairNet_eval m 0 1 false).2
  refine ⟨⟨hFt, hFf, hG1, obdd_poly_of_zdd _ _ hFt, obdd_poly_of_zdd _ _ hFf,
    obdd_poly_of_zdd _ _ hG1⟩, ?_⟩
  by_cases hm0 : m = 0
  · intro Out _ π; exact blowup_m0_triv hm0 Out (by omega) π
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    intro Out hOut
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOut
    rcases hOut with rfl | rfl
    · refine pair3m_transfer hm true _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · rw [mem_famNonsuperset_iff]; constructor
        · rintro ⟨_, hno⟩; apply evalPair_of_pairsOk_hwb hcomp
          by_contra hnf
          rcases not_evalHW_cases hm _ (Bool.eq_false_iff.mpr hnf) with hc0 | ⟨k, hck, hnk⟩
          · let B := (supportSet z).image (embPairs m) ∪ ySing3m m ⟨0, hm⟩
            refine hno B ((pairNetSpec_mem_iff 0 1 B).mpr ?_) ?_
            · refine ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m _)).mpr hcomp, Or.inr ⟨⟨0, hm⟩,
                pairYSet_sing z ⟨0, hm⟩, Or.inl ?_⟩⟩
              rw [pairXSet_union_opt z (ySing3m_no_embPairs m _)]; exact hc0
            · exact Finset.union_subset Finset.subset_union_left (fun u hu => by
                simp only [ySing3m, Finset.mem_singleton] at hu; subst hu
                simp only [↓reduceIte]
                exact Finset.mem_union_right _ (yPref3m_has_y ⟨0, hm⟩))
          · let B := (supportSet z).image (embPairs m) ∪ ySing3m m k
            refine hno B ((pairNetSpec_mem_iff 0 1 B).mpr ?_) ?_
            · refine ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, Or.inr ⟨k,
                pairYSet_sing z k, Or.inr ?_⟩⟩
              rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hck, hnk⟩
            · exact Finset.union_subset Finset.subset_union_left (fun u hu => by
                simp only [ySing3m, Finset.mem_singleton] at hu; subst hu
                simp only [↓reduceIte]
                exact Finset.mem_union_right _ (yPref3m_has_y k))
        · intro hev; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨pair3m_ft_mem hcomp, fun B hB hBT => ?_⟩
          rcases (pairNetSpec_mem_iff 0 1 B).mp hB with ⟨hBp, (⟨hne, _⟩ | ⟨k, _, hcond⟩)⟩
          · exact hne rfl
          · have hpair_eq := pair_subset_eq hBp ((pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp)
              (fun r hr => hBT hr)
            have hXeq : pairXSet m false B = supportSet (fun i => z (pairX i)) :=
              (pairXSet_congr hpair_eq).trans (pairXSet_union_opt z (yPref3m_no_embPairs m))
            rw [hXeq] at hcond
            rcases hcond with hc0 | ⟨hck, hnk⟩
            · omega
            · exact hnk ((show k = kₓ from Fin.ext (by omega)) ▸ hkx)
      · rw [mem_famNonsuperset_iff] at hmem
        exact pair3m_bad_not_base true true hix hiy hmem.1
    · refine pair3m_transfer hm false _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · rw [mem_famNonsubset_iff]; constructor
        · rintro ⟨_, hno⟩; apply evalPair_of_pairsOk_hwb hcomp
          by_contra hnf
          rcases not_evalHW_cases hm _ (Bool.eq_false_iff.mpr hnf) with hc0 | ⟨k, hck, hnk⟩
          · let B := (supportSet z).image (embPairs m) ∪ ySing3m m ⟨0, hm⟩
            refine hno B ((pairNetSpec_mem_iff 0 1 B).mpr ?_) ?_
            · refine ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m _)).mpr hcomp, Or.inr ⟨⟨0, hm⟩,
                pairYSet_sing z ⟨0, hm⟩, Or.inl ?_⟩⟩
              rw [pairXSet_union_opt z (ySing3m_no_embPairs m _)]; exact hc0
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
              exact Finset.subset_union_left
          · let B := (supportSet z).image (embPairs m) ∪ ySing3m m k
            refine hno B ((pairNetSpec_mem_iff 0 1 B).mpr ?_) ?_
            · refine ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, Or.inr ⟨k,
                pairYSet_sing z k, Or.inr ?_⟩⟩
              rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hck, hnk⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
              exact Finset.subset_union_left
        · intro hev; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨pair3m_ff_mem hcomp, fun B hB hTB => ?_⟩
          rcases (pairNetSpec_mem_iff 0 1 B).mp hB with ⟨hBp, (⟨hne, _⟩ | ⟨k, _, hcond⟩)⟩
          · exact hne rfl
          · have hpair_eq := pair_subset_eq ((pairsOk_iff_comp (by simp)).mpr hcomp) hBp
              (fun r hr => hTB hr)
            have hXeq : pairXSet m false B = supportSet (fun i => z (pairX i)) :=
              (pairXSet_congr hpair_eq).symm.trans
                (pairXSet_union_opt z (by simp : ∀ r, embPairs m r ∉ (∅ : Finset (Fin (m + 2 * m)))))
            rw [hXeq] at hcond
            rcases hcond with hc0 | ⟨hck, hnk⟩
            · omega
            · exact hnk ((show k = kₓ from Fin.ext (by omega)) ▸ hkx)
      · rw [mem_famNonsubset_iff] at hmem
        exact pair3m_bad_not_base false false hix hiy hmem.1

/-- **Theorem 11 (Nakamura et al. 2024 — `Maximal`, `Minimal`, and `Closure`):**
`famMaximal`, `famMinimal`, and `famClosure` blow up from `O(m^3)`–`O(m^5)` ZDDs (and OBDDs) to
exponential ZDD (`≥ 2^(m/144)` for `m ≥ 1872`) and OBDD (`≥ 2^(m/72)`) size under every `π`. -/
theorem nakamura24_theorem11_maximal_minimal_closure_blowup (m : Nat) :
    let Fmax := boolToFamily (evalPairNetSpec m 1 1 false)
    let Fmin := boolToFamily (evalPairNetSpec m 2 1 false)
    let G0 := boolToFamily (evalPairNetSpec m 0 0 false)
    let Fcl := G0 ∪ pairsYAllMinusSingFamily m
    (zddSize (Equiv.refl _) (familyToBool Fmax) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
     zddSize (Equiv.refl _) (familyToBool Fmin) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
     zddSize (Equiv.refl _) (familyToBool Fcl) ≤
       (3 + 12 * m * (m + 2) * (m + 1)) * (3 + m * (m + 2 * m)) ∧
     obddSize (Equiv.refl _) (familyToBool Fmax) ≤
       1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1)) ∧
     obddSize (Equiv.refl _) (familyToBool Fmin) ≤
       1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1)) ∧
     obddSize (Equiv.refl _) (familyToBool Fcl) ≤
       1 + (m + 2 * m + 1) * ((3 + 12 * m * (m + 2) * (m + 1)) * (3 + m * (m + 2 * m)))) ∧
    ∀ Out ∈ [famMaximal Fmax, famMinimal Fmin, famClosure Fcl],
      ∀ π : Equiv.Perm (Fin (m + 2 * m)),
        (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
          2 ^ (m / 72) ≤ G.size) ∧
        (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out)) := by
  intro Fmax Fmin G0 Fcl
  have hFmax : zddSize (Equiv.refl _) (familyToBool Fmax) ≤ 2 + 12 * m * (m + 2) * (m + 1) := by
    dsimp [Fmax]; rw [familyToBool_boolToFamily]; exact (pairNet_eval m 1 1 false).2
  have hFmin : zddSize (Equiv.refl _) (familyToBool Fmin) ≤ 2 + 12 * m * (m + 2) * (m + 1) := by
    dsimp [Fmin]; rw [familyToBool_boolToFamily]; exact (pairNet_eval m 2 1 false).2
  have hG0 : zddSize (Equiv.refl _) (familyToBool G0) ≤ 2 + 12 * m * (m + 2) * (m + 1) := by
    dsimp [G0]; rw [familyToBool_boolToFamily]; exact (pairNet_eval m 0 0 false).2
  have hPall := compileListZDD_family_size (Equiv.refl (Fin (m + 2 * m)))
    ((List.finRange m).map fun k : Fin m => Finset.univ.filter fun j : Fin (m + 2 * m) => j.val ≠ k.val)
  simp only [List.length_map, List.length_finRange] at hPall
  change zddSize (Equiv.refl _) (familyToBool (pairsYAllMinusSingFamily m)) ≤ 2 + m * (m + 2 * m) at hPall
  have hFcl : zddSize (Equiv.refl _) (familyToBool Fcl) ≤
      (3 + 12 * m * (m + 2) * (m + 1)) * (3 + m * (m + 2 * m)) := by
    have hun : familyToBool Fcl = fun x => familyToBool G0 x ||
        familyToBool (pairsYAllMinusSingFamily m) x := by
      funext x; simp [Fcl, familyToBool]
    rw [hun]
    exact (zddSize_union_le (Equiv.refl _) (familyToBool G0)
      (familyToBool (pairsYAllMinusSingFamily m))).trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨⟨hFmax, hFmin, hFcl, obdd_poly_of_zdd _ _ hFmax, obdd_poly_of_zdd _ _ hFmin,
    obdd_poly_of_zdd _ _ hFcl⟩, ?_⟩
  by_cases hm0 : m = 0
  · intro Out _ π; exact blowup_m0_triv hm0 Out (by omega) π
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    intro Out hOut
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOut
    rcases hOut with rfl | rfl | rfl
    · refine pair3m_transfer hm false _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · simp only [famMaximal, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
        have hT_mem : (supportSet z).image (embPairs m) ∈ Fmax := (pairNetSpec_mem_iff 1 1 _).mpr
          ⟨pairsOk_image hcomp, Or.inl ⟨by decide, by
            change pairYSet m false ((supportSet z).image (embPairs m)) = ∅
            exact pairYSet_empty_no_pref z⟩⟩
        constructor
        · rintro ⟨_, hmax⟩; apply evalPair_of_pairsOk_hwb hcomp
          by_contra hnf
          rcases not_evalHW_cases hm _ (Bool.eq_false_iff.mpr hnf) with hc0 | ⟨k, hck, hnk⟩
          · let A' := (supportSet z).image (embPairs m) ∪ ySing3m m ⟨0, hm⟩
            have hA' : A' ∈ Fmax := (pairNetSpec_mem_iff 1 1 A').mpr
              ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m _)).mpr hcomp, Or.inr ⟨⟨0, hm⟩,
                by change pairYSet m false A' = {⟨0, hm⟩}; exact pairYSet_sing z ⟨0, hm⟩,
                Or.inl (by rw [pairXSet_union_opt z (ySing3m_no_embPairs m _)]; exact hc0)⟩⟩
            have heq := hmax A' hA' (Finset.subset_union_left)
            have hin : (⟨0, by omega⟩ : Fin (m + 2 * m)) ∈ A' := Finset.mem_union_right _ (by simp [ySing3m])
            rw [← heq] at hin; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hin
            have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
          · let A' := (supportSet z).image (embPairs m) ∪ ySing3m m k
            have hA' : A' ∈ Fmax := (pairNetSpec_mem_iff 1 1 A').mpr
              ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, Or.inr ⟨k,
                by change pairYSet m false A' = {k}; exact pairYSet_sing z k,
                Or.inr (by rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hck, hnk⟩)⟩⟩
            have heq := hmax A' hA' (Finset.subset_union_left)
            have hin : (⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ A' :=
              Finset.mem_union_right _ (by simp [ySing3m])
            rw [← heq] at hin; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hin
            have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
        · intro hev; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨hT_mem, fun A' hA' hsub => ?_⟩
          rcases (pairNetSpec_mem_iff 1 1 A').mp hA' with ⟨hAp, ⟨_, hYem⟩ | ⟨k, _, hcond⟩⟩
          · have hpair_eq := pair_subset_eq (pairsOk_image hcomp) hAp (fun r hr => hsub hr)
            ext u; by_cases hu : u.val < m
            · have hy_emp := Finset.eq_empty_iff_forall_notMem.mp hYem ⟨u.val, hu⟩
              have hy_beq : ((1 : Fin 3) == 2) = false := rfl
              simp only [pairYSet, hy_beq, Bool.false_eq_true, ↓reduceIte,
                Finset.mem_filter, Finset.mem_univ, true_and] at hy_emp
              have hu_eq : (⟨u.val, by omega⟩ : Fin (m + 2 * m)) = u := Fin.ext rfl
              rw [hu_eq] at hy_emp
              refine ⟨fun h => ?_, fun h => absurd h hy_emp⟩
              obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
              have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
            · have : u = embPairs m ⟨u.val - m, by omega⟩ := Fin.ext (by dsimp [embPairs]; omega)
              rw [this]; exact hpair_eq _
          · exfalso
            have hpair_eq := pair_subset_eq (pairsOk_image hcomp) hAp (fun r hr => hsub hr)
            have hXeq : pairXSet m false A' = supportSet (fun i => z (pairX i)) :=
              (pairXSet_congr hpair_eq).symm.trans (pairXSet_image z)
            rw [hXeq] at hcond
            rcases hcond with hc0 | ⟨hck, hnk⟩
            · omega
            · exact hnk ((show k = kₓ from Fin.ext (by omega)) ▸ hkx)
      · simp only [famMaximal, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at hmem
        have hp := ((pairNetSpec_mem_iff 1 1 _).mp hmem.1).1 i
        exact hp.mp ((mem_embPairs_image (pairX i)).mpr hix) ((mem_embPairs_image (pairY i)).mpr hiy)
    · refine pair3m_transfer hm true _ (fun z hcomp => ?_) (fun z _ ⟨i, hix, hiy⟩ hmem => ?_)
      · simp only [famMinimal, Finset.mem_filter, ↓reduceIte]
        have hT_mem : (supportSet z).image (embPairs m) ∪ yPref3m m ∈ Fmin := (pairNetSpec_mem_iff 2 1 _).mpr
          ⟨(pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp, Or.inl ⟨by decide, pairYSet_co_pref z⟩⟩
        constructor
        · rintro ⟨_, hmin⟩; apply evalPair_of_pairsOk_hwb hcomp
          by_contra hnf
          rcases not_evalHW_cases hm _ (Bool.eq_false_iff.mpr hnf) with hc0 | ⟨k, hck, hnk⟩
          · let A' := (supportSet z).image (embPairs m) ∪ (yPref3m m \ ySing3m m ⟨0, hm⟩)
            have hno_emb : ∀ r : Fin (2 * m), embPairs m r ∉ yPref3m m \ ySing3m m ⟨0, hm⟩ := fun r hr =>
              yPref3m_no_embPairs m r (Finset.mem_sdiff.mp hr).1
            have hA' : A' ∈ Fmin := (pairNetSpec_mem_iff 2 1 A').mpr
              ⟨(pairsOk_iff_comp hno_emb).mpr hcomp, Or.inr ⟨⟨0, hm⟩, pairYSet_co_diff z ⟨0, hm⟩,
                Or.inl (by rw [pairXSet_union_opt z hno_emb]; exact hc0)⟩⟩
            have heq := hmin A' hA' (Finset.union_subset Finset.subset_union_left (fun u hu =>
              Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1))
            have hin : (⟨0, by omega⟩ : Fin (m + 2 * m)) ∈ (supportSet z).image (embPairs m) ∪ yPref3m m :=
              Finset.mem_union_right _ (yPref3m_has_y ⟨0, hm⟩)
            rw [heq] at hin
            rcases Finset.mem_union.mp hin with himg | hdiff
            · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
              have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
            · exact (Finset.mem_sdiff.mp hdiff).2 (by simp [ySing3m])
          · let A' := (supportSet z).image (embPairs m) ∪ (yPref3m m \ ySing3m m k)
            have hno_emb : ∀ r : Fin (2 * m), embPairs m r ∉ yPref3m m \ ySing3m m k := fun r hr =>
              yPref3m_no_embPairs m r (Finset.mem_sdiff.mp hr).1
            have hA' : A' ∈ Fmin := (pairNetSpec_mem_iff 2 1 A').mpr
              ⟨(pairsOk_iff_comp hno_emb).mpr hcomp, Or.inr ⟨k, pairYSet_co_diff z k,
                Or.inr (by rw [pairXSet_union_opt z hno_emb]; exact ⟨hck, hnk⟩)⟩⟩
            have heq := hmin A' hA' (Finset.union_subset Finset.subset_union_left (fun u hu =>
              Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1))
            have hin : (⟨k.val, by omega⟩ : Fin (m + 2 * m)) ∈ (supportSet z).image (embPairs m) ∪ yPref3m m :=
              Finset.mem_union_right _ (yPref3m_has_y k)
            rw [heq] at hin
            rcases Finset.mem_union.mp hin with himg | hdiff
            · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
              have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
            · exact (Finset.mem_sdiff.mp hdiff).2 (by simp [ySing3m])
        · intro hev; obtain ⟨kₓ, hcx, hkx⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          refine ⟨hT_mem, fun A' hA' hsub => ?_⟩
          rcases (pairNetSpec_mem_iff 2 1 A').mp hA' with ⟨hAp, ⟨_, hYem⟩ | ⟨k, _, hcond⟩⟩
          · have hpair_eq := pair_subset_eq hAp ((pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp)
              (fun r hr => hsub hr)
            ext u; by_cases hu : u.val < m
            · have hy_emp := Finset.eq_empty_iff_forall_notMem.mp hYem ⟨u.val, hu⟩
              have hy_beq : ((2 : Fin 3) == 2) = true := rfl
              simp only [pairYSet, hy_beq, ↓reduceIte,
                Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy_emp
              have hu_eq : (⟨u.val, by omega⟩ : Fin (m + 2 * m)) = u := Fin.ext rfl
              rw [hu_eq] at hy_emp
              exact ⟨fun _ => hy_emp, fun h => hsub h⟩
            · have : u = embPairs m ⟨u.val - m, by omega⟩ := Fin.ext (by dsimp [embPairs]; omega)
              rw [this]; exact (hpair_eq _).symm
          · exfalso
            have hpair_eq := pair_subset_eq hAp ((pairsOk_iff_comp (yPref3m_no_embPairs m)).mpr hcomp)
              (fun r hr => hsub hr)
            have hXeq : pairXSet m false A' = supportSet (fun i => z (pairX i)) :=
              (pairXSet_congr hpair_eq).trans (pairXSet_union_opt z (yPref3m_no_embPairs m))
            rw [hXeq] at hcond
            rcases hcond with hc0 | ⟨hck, hnk⟩
            · omega
            · exact hnk ((show k = kₓ from Fin.ext (by omega)) ▸ hkx)
      · simp only [famMinimal, Finset.mem_filter, ↓reduceIte] at hmem
        have hp := ((pairNetSpec_mem_iff 2 1 _).mp hmem.1).1 i
        have := (mem_embPairs_union_opt (yPref3m_no_embPairs m) (pairY i)).mpr hiy
        exact hp.mp ((mem_embPairs_union_opt (yPref3m_no_embPairs m) (pairX i)).mpr hix) this
    · refine pair3m_transfer hm false _ (fun z hcomp => ?_) (fun z ⟨j, hzf⟩ ⟨i, hix, hiy⟩ hmem => ?_)
      · rw [mem_famClosure_iff]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
        constructor
        · rintro ⟨F', hFsub, hFint⟩; apply evalPair_of_pairsOk_hwb hcomp
          have hFne : F' ≠ ∅ := by
            intro he; subst he
            have hin : embPairs m (pairX ⟨0, hm⟩) ∈ (supportSet z).image (embPairs m) := by
              rw [← hFint]; simp [famInterAll]
            have hin2 : embPairs m (pairY ⟨0, hm⟩) ∈ (supportSet z).image (embPairs m) := by
              rw [← hFint]; simp [famInterAll]
            have hx1 := (mem_embPairs_image (pairX ⟨0, hm⟩)).mp hin
            have hy1 := (mem_embPairs_image (pairY ⟨0, hm⟩)).mp hin2
            rw [hcomp ⟨0, hm⟩, hy1] at hx1; exact Bool.noConfusion hx1
          have hexG0 : ∃ A ∈ F', A ∈ G0 := by
            by_contra hnone; push Not at hnone
            have hallP : ∀ S ∈ F', S ∈ pairsYAllMinusSingFamily m := fun S hS =>
              Or.resolve_left (Finset.mem_union.mp (hFsub hS)) (hnone S hS)
            obtain ⟨_, _⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
            have hmemP : ∀ r : Fin (2 * m), embPairs m r ∈ (supportSet z).image (embPairs m) := fun r => by
              rw [← hFint, mem_famInterAll_iff]; intro S hS
              obtain ⟨k, rfl⟩ := (pairsYAllMinusSing_mem_iff S).mp (hallP S hS)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp [embPairs]; omega
            have hx1 : z (pairX ⟨0, hm⟩) = true := (mem_embPairs_image (pairX ⟨0, hm⟩)).mp (hmemP _)
            have hy1 : z (pairY ⟨0, hm⟩) = true := (mem_embPairs_image (pairY ⟨0, hm⟩)).mp (hmemP _)
            rw [hcomp ⟨0, hm⟩, hy1] at hx1; exact Bool.noConfusion hx1
          obtain ⟨A, hAF, hAG0⟩ := hexG0
          obtain ⟨hAp, _, k, _, hcard, hk⟩ := (pairNetSpec_mem_iff 0 0 A).mp hAG0
          have hsubA : ∀ r : Fin (2 * m), embPairs m r ∈ (supportSet z).image (embPairs m) →
              embPairs m r ∈ A := fun r hr => by
            rw [← hFint, mem_famInterAll_iff] at hr; exact hr A hAF
          have hpair_eq := pair_subset_eq (pairsOk_image hcomp) hAp hsubA
          have hXeq : pairXSet m false A = supportSet (fun i => z (pairX i)) :=
            (pairXSet_congr hpair_eq).symm.trans (pairXSet_image z)
          rw [hXeq] at hcard hk
          exact (evalHW_eq_exists_card _).mpr ⟨k, hcard, hk⟩
        · intro hev; obtain ⟨k, hck, hkx⟩ := (evalHW_eq_exists_card _).mp (hwb_of_evalPair hev)
          let A := (supportSet z).image (embPairs m) ∪ ySing3m m k
          let B := Finset.univ.filter fun j : Fin (m + 2 * m) => j.val ≠ k.val
          have hA : A ∈ G0 := (pairNetSpec_mem_iff 0 0 A).mpr
            ⟨(pairsOk_iff_comp (ySing3m_no_embPairs m k)).mpr hcomp, rfl, k, pairYSet_sing z k, by
              rw [pairXSet_union_opt z (ySing3m_no_embPairs m k)]; exact ⟨hck, hkx⟩⟩
          have hB : B ∈ pairsYAllMinusSingFamily m := (pairsYAllMinusSing_mem_iff B).mpr ⟨k, rfl⟩
          refine ⟨{A, B}, fun S hS => ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl
            · exact Finset.mem_union_left _ hA
            · exact Finset.mem_union_right _ hB
          · ext u; simp only [mem_famInterAll_iff, Finset.mem_insert, Finset.mem_singleton,
              forall_eq_or_imp, forall_eq]
            constructor
            · rintro ⟨hAu, hBu⟩
              rcases Finset.mem_union.mp hAu with him | hsing
              · exact him
              · simp only [ySing3m, Finset.mem_singleton] at hsing
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hBu
                exact absurd (congrArg Fin.val hsing) hBu
            · intro him
              refine ⟨Finset.mem_union_left _ him, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              obtain ⟨r, _, hr⟩ := Finset.mem_image.mp him
              have := congrArg Fin.val hr; dsimp [embPairs] at this; omega
      · rw [mem_famClosure_iff] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at hmem
        obtain ⟨F', hFsub, hFint⟩ := hmem
        by_cases hexG0 : ∃ A ∈ F', A ∈ G0
        · obtain ⟨A, hAF, hAG0⟩ := hexG0
          have hp := ((pairNetSpec_mem_iff 0 0 A).mp hAG0).1 i
          have hsub : (supportSet z).image (embPairs m) ⊆ A := fun u hu => by
            rw [← hFint, mem_famInterAll_iff] at hu; exact hu A hAF
          exact hp.mp (hsub (Finset.mem_image.mpr ⟨pairX i, (mem_supportSet _ _).mpr hix, rfl⟩))
            (hsub (Finset.mem_image.mpr ⟨pairY i, (mem_supportSet _ _).mpr hiy, rfl⟩))
        · push Not at hexG0
          have hin : embPairs m j ∈ (supportSet z).image (embPairs m) := by
            rw [← hFint, mem_famInterAll_iff]; intro S hS
            have hSP := Or.resolve_left (Finset.mem_union.mp (hFsub hS)) (hexG0 S hS)
            obtain ⟨k, rfl⟩ := (pairsYAllMinusSing_mem_iff S).mp hSP
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp [embPairs]; omega
          have := (mem_embPairs_image j).mp hin
          rw [this] at hzf; exact Bool.noConfusion hzf

/-! ### Section 4c: Theorem 12 (Repaired `famMinHit`: `F_m^♯ ∩ C_m = P_m`) -/

/-- Row indicator set `paperRowSet m i` on `m * m` grid variables (`0..m-1` per row `i`). -/
def paperRowSet (m : Nat) (i : Fin m) : Finset (Fin (m * m)) :=
  Finset.univ.image fun j : Fin m => gridEquiv m (i, j)

/-- Column indicator set `paperColSet m j` on `m * m` grid variables (`0..m-1` per col `j`). -/
def paperColSet (m : Nat) (j : Fin m) : Finset (Fin (m * m)) :=
  Finset.univ.image fun i : Fin m => gridEquiv m (i, j)

/-- Explicit list of all `2 * m` row and column constraints forming `F_m`. -/
def paperRowColList (m : Nat) : List (Finset (Fin (m * m))) :=
  (List.finRange m).map (paperRowSet m) ++ (List.finRange m).map (paperColSet m)

/-- Row-column hitting constraint family `F_m` of Nakamura et al. (`Theorem 12`). -/
def paperRowColFamily (m : Nat) : SetFamily (m * m) :=
  (paperRowColList m).toFinset

private theorem mem_paperRowColFamily_iff {m : Nat} (A : Finset (Fin (m * m))) :
    A ∈ paperRowColFamily m ↔ (∃ i : Fin m, A = paperRowSet m i) ∨ (∃ j : Fin m, A = paperColSet m j) := by
  simp [paperRowColFamily, paperRowColList, List.mem_finRange, eq_comm]

private theorem card_eq_sum_rowOnes {m : Nat} (S : Finset (Fin (m * m))) :
    S.card = ∑ i : Fin m, (rowOnes (famAssign S) i).card := by
  have heq : S = Finset.univ.biUnion fun i : Fin m =>
      (rowOnes (famAssign S) i).image (fun j => gridEquiv m (i, j)) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, rowOnes,
      Finset.mem_filter, famAssign_apply, decide_eq_true_eq]
    constructor
    · intro hu
      obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv m).surjective u
      exact ⟨i, j, hu, rfl⟩
    · rintro ⟨i, j, hmem, rfl⟩; exact hmem
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ (fun j₁ j₂ hj =>
      (Prod.mk.inj ((gridEquiv m).injective hj)).2)
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro u hu1 hu2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hu2
    exact hne (Prod.mk.inj ((gridEquiv m).injective h2)).1.symm

private theorem card_eq_sum_colOnes {m : Nat} (S : Finset (Fin (m * m))) :
    S.card = ∑ j : Fin m, (colOnes (famAssign S) j).card := by
  have heq : S = Finset.univ.biUnion fun j : Fin m =>
      (colOnes (famAssign S) j).image (fun i => gridEquiv m (i, j)) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, colOnes,
      Finset.mem_filter, famAssign_apply, decide_eq_true_eq]
    constructor
    · intro hu
      obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv m).surjective u
      exact ⟨j, i, hu, rfl⟩
    · rintro ⟨j, i, hmem, rfl⟩; exact hmem
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.card_image_of_injective _ (fun i₁ i₂ hi =>
      (Prod.mk.inj ((gridEquiv m).injective hi)).1)
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro u hu1 hu2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨i₂, _, h2⟩ := Finset.mem_image.mp hu2
    exact hne (Prod.mk.inj ((gridEquiv m).injective h2)).2.symm

private theorem fin_sum_eq_card_all_one {m : Nat} (f : Fin m → Nat)
    (hge : ∀ i, 1 ≤ f i) (hsum : ∑ i : Fin m, f i = m) : ∀ i, f i = 1 := by
  have hadd : ∑ j : Fin m, (f j - 1) + ∑ _j : Fin m, 1 = ∑ j : Fin m, f j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hge j)
  have h1 : ∑ _j : Fin m, 1 = m := by simp [Finset.sum_const, Fintype.card_fin]
  have hz : ∑ j : Fin m, (f j - 1) = 0 := by omega
  intro i
  have hle : f i - 1 ≤ ∑ j : Fin m, (f j - 1) :=
    Finset.single_le_sum (f := fun j : Fin m => f j - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have := hge i; omega

/-- **Repaired Theorem 12 Identity (`F_m^♯ ∩ C_m = P_m`):**
Intersecting minimal hitting sets of `F_m` with `exactCardFamily (m * m) m` yields `P_m`
(`permMat m`) for EVERY `m : Nat`. -/
theorem paperRowCol_minHit_inter_exactCard (m : Nat) :
    famMinHit (paperRowColFamily m) ∩ exactCardFamily (m * m) m = permMat m := by
  ext S
  simp only [Finset.mem_inter, mem_famMinHit_iff, exactCardFamily, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_univ, true_and, permMat, mem_boolToFamily, evalPermMat,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hhit, _⟩, hcard⟩
    have hrow_ge : ∀ i : Fin m, 1 ≤ (rowOnes (famAssign S) i).card := fun i => by
      have hnd := hhit (paperRowSet m i) ((mem_paperRowColFamily_iff _).mpr (Or.inl ⟨i, rfl⟩))
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huS, huR⟩ := hnd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huR
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [famAssign_apply, huS]⟩⟩
    have hcol_ge : ∀ j : Fin m, 1 ≤ (colOnes (famAssign S) j).card := fun j => by
      have hnd := hhit (paperColSet m j) ((mem_paperRowColFamily_iff _).mpr (Or.inr ⟨j, rfl⟩))
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huS, huC⟩ := hnd
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huC
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [famAssign_apply, huS]⟩⟩
    exact ⟨fin_sum_eq_card_all_one _ hrow_ge (by rw [← card_eq_sum_rowOnes, hcard]),
      fin_sum_eq_card_all_one _ hcol_ge (by rw [← card_eq_sum_colOnes, hcard])⟩
  · rintro ⟨hrow, hcol⟩
    have hcard : S.card = m := by
      rw [card_eq_sum_rowOnes]; simp [hrow, Finset.sum_const, Fintype.card_fin]
    refine ⟨⟨fun A hA => ?_, fun S' hSS => ?_⟩, hcard⟩
    · rcases (mem_paperRowColFamily_iff A).mp hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hrow i]; decide : 0 < (rowOnes (famAssign S) i).card)
        have hm := (Finset.mem_filter.mp hj).2; simp only [famAssign_apply, decide_eq_true_eq] at hm
        exact Finset.not_disjoint_iff.mpr ⟨gridEquiv m (i, j), hm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcol j]; decide : 0 < (colOnes (famAssign S) j).card)
        have hm := (Finset.mem_filter.mp hi).2; simp only [famAssign_apply, decide_eq_true_eq] at hm
        exact Finset.not_disjoint_iff.mpr ⟨gridEquiv m (i, j), hm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · obtain ⟨u, huS, huS'⟩ := Finset.exists_of_ssubset hSS
      obtain ⟨⟨i₀, j₀⟩, rfl⟩ := (gridEquiv m).surjective u
      refine ⟨paperRowSet m i₀, (mem_paperRowColFamily_iff _).mpr (Or.inl ⟨i₀, rfl⟩), ?_⟩
      rw [Finset.disjoint_left]
      intro v hvS' hvR
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvR
      by_cases hjj : j = j₀
      · subst hjj; exact huS' hvS'
      · have hj₀ : j₀ ∈ rowOnes (famAssign S) i₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [famAssign_apply, huS]⟩
        have hj : j ∈ rowOnes (famAssign S) i₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [famAssign_apply, hSS.1 hvS']⟩
        exact hjj (Finset.card_le_one.mp (hrow i₀).le j hj j₀ hj₀)

private theorem pow2_ge_poly5_12 (a : Nat) (ha : 26 ≤ a) : (12 * a + 14) ^ 5 ≤ 2 ^ (3 * a) := by
  have hind : ∀ k : Nat, (12 * (26 + k) + 14) ^ 5 ≤ 2 ^ (3 * (26 + k)) := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      have hlin : 2 * (12 * (26 + (k + 1)) + 14) ≤ 3 * (12 * (26 + k) + 14) := by omega
      have h5 : (2 * (12 * (26 + (k + 1)) + 14)) ^ 5 ≤ (3 * (12 * (26 + k) + 14)) ^ 5 :=
        Nat.pow_le_pow_left hlin 5
      rw [Nat.mul_pow, Nat.mul_pow] at h5
      have h3pow : 3 ^ 5 * (12 * (26 + k) + 14) ^ 5 ≤ 256 * (12 * (26 + k) + 14) ^ 5 :=
        Nat.mul_le_mul_right _ (by decide)
      have h2pow : 2 ^ 5 = 32 := by decide
      rw [h2pow] at h5
      have hstep : (12 * (26 + (k + 1)) + 14) ^ 5 ≤ 8 * (12 * (26 + k) + 14) ^ 5 := by omega
      have hpow : 2 ^ (3 * (26 + (k + 1))) = 8 * 2 ^ (3 * (26 + k)) := by
        rw [show 3 * (26 + (k + 1)) = 3 * (26 + k) + 3 by omega, Nat.pow_add, Nat.mul_comm]
      omega
  have hk := hind (a - 26); rw [Nat.add_sub_of_le ha] at hk; exact hk

private theorem pow2_ge_poly5_6 (b : Nat) (hb : 52 ≤ b) : (6 * b + 8) ^ 5 ≤ 2 ^ b := by
  have hind : ∀ k : Nat, (6 * (52 + k) + 8) ^ 5 ≤ 2 ^ (52 + k) := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      have hlin : 8 * (6 * (52 + (k + 1)) + 8) ≤ 9 * (6 * (52 + k) + 8) := by omega
      have h5 : (8 * (6 * (52 + (k + 1)) + 8)) ^ 5 ≤ (9 * (6 * (52 + k) + 8)) ^ 5 :=
        Nat.pow_le_pow_left hlin 5
      rw [Nat.mul_pow, Nat.mul_pow] at h5
      have h85 : 8 ^ 5 = 32768 := by decide
      have h95 : 9 ^ 5 * (6 * (52 + k) + 8) ^ 5 ≤ 65536 * (6 * (52 + k) + 8) ^ 5 :=
        Nat.mul_le_mul_right _ (by decide)
      rw [h85] at h5
      have hstep : (6 * (52 + (k + 1)) + 8) ^ 5 ≤ 2 * (6 * (52 + k) + 8) ^ 5 := by omega
      have hpow : 2 ^ (52 + (k + 1)) = 2 * 2 ^ (52 + k) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      omega
  have hk := hind (b - 52); rw [Nat.add_sub_of_le hb] at hk; exact hk

private theorem minhit_poly_le_pow5 (m : Nat) :
    1 + (m * m + 1) * (3 + m * m * (m + 2)) ≤ (m + 3) ^ 5 := by
  have hexp : (m + 3) ^ 5 =
      m * m * m * m * m + 15 * (m * m * m * m) + 90 * (m * m * m) +
        270 * (m * m) + 405 * m + 243 := by ring
  nlinarith

/-- **Theorem 12 (Nakamura et al. 2024 — Repaired `famMinHit` via `F_m^♯ ∩ C_m = P_m`):**
From the `O(m^3)` ZDD (and `O(m^5)` OBDD) constraint family `F_m = paperRowColFamily m`, the
minimal hitting sets `F_m^♯` satisfy both unconditional intersection blow-up (`F_m^♯ ∩ C_m = P_m`,
`≥ 2^(m/3)` OBDD / `≥ 2^(m/6)` ZDD for `96 ≤ m`) and unconditional order-independent exponential
lower bounds on `F_m^♯` itself (`2^(m/6) ≤ G.size` and `2^(m/12) ≤ zddSize π F_m^♯` for `312 ≤ m`). -/
theorem nakamura24_theorem12_minhit_blowup (m : Nat) :
    let F := paperRowColFamily m
    let F_sh := famMinHit F
    let C := exactCardFamily (m * m) m
    zddSize (Equiv.refl _) (familyToBool F) ≤ 2 + (2 * m) * (m * m) ∧
    obddSize (Equiv.refl _) (familyToBool F) ≤ 1 + (m * m + 1) * (2 + (2 * m) * (m * m)) ∧
    (∀ π : Equiv.Perm (Fin (m * m)), zddSize π (familyToBool C) ≤ 2 + m * m * (m + 2)) ∧
    (∀ π : Equiv.Perm (Fin (m * m)), obddSize π (familyToBool C) ≤
      1 + (m * m + 1) * (2 + m * m * (m + 2))) ∧
    F_sh ∩ C = permMat m ∧
    ∀ π : Equiv.Perm (Fin (m * m)),
      (∀ G : OBDD (m * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool F_sh y) →
        2 ^ (m / 3) ≤ G.size * (1 + (m * m + 1) * (2 + m * m * (m + 2))) ∧
        (312 ≤ m → 2 ^ (m / 6) ≤ G.size)) ∧
      2 ^ (m / 3) ≤
        1 + (m * m + 1) * ((zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2))) ∧
      (312 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool F_sh)) ∧
      (∀ G : OBDD (m * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool (F_sh ∩ C) y) →
        2 ^ (m / 3) ≤ G.size) ∧
      (96 ≤ m → 2 ^ (m / 6) ≤ zddSize π (familyToBool (F_sh ∩ C))) := by
  intro F F_sh C
  have hF : zddSize (Equiv.refl _) (familyToBool F) ≤ 2 + (2 * m) * (m * m) := by
    have hcs := compileListZDD_family_size (Equiv.refl (Fin (m * m))) (paperRowColList m)
    have hlen : (paperRowColList m).length = 2 * m := by
      simp [paperRowColList, List.length_finRange, Nat.two_mul]
    rwa [hlen] at hcs
  have hCz : ∀ π : Equiv.Perm (Fin (m * m)), zddSize π (familyToBool C) ≤ 2 + m * m * (m + 2) :=
    fun π => by rw [familyToBool_exactCardFamily]; exact (exactCardNet_spec (m * m) m π).2
  have hCo : ∀ π : Equiv.Perm (Fin (m * m)), obddSize π (familyToBool C) ≤
      1 + (m * m + 1) * (2 + m * m * (m + 2)) := fun π => obdd_poly_of_zdd π C (hCz π)
  have hinter_eq : F_sh ∩ C = permMat m := paperRowCol_minHit_inter_exactCard m
  have htoBool : familyToBool (F_sh ∩ C) = evalPermMat m := by
    rw [hinter_eq, permMat, familyToBool_boolToFamily]
  have hsplit : familyToBool (F_sh ∩ C) = fun x => familyToBool F_sh x && familyToBool C x := by
    funext x; simp [familyToBool]
  refine ⟨hF, obdd_poly_of_zdd _ _ hF, hCz, hCo, hinter_eq, fun π => ?_⟩
  have hz_inter : 2 ^ (m / 3) ≤
      1 + (m * m + 1) * ((zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2))) := by
    have h6 := (nakamura24_theorem6_zdd m π).1
    have hzi := zddSize_inter_le π (familyToBool F_sh) (familyToBool C)
    rw [← hsplit, htoBool] at hzi
    have hmul : zddSize π (evalPermMat m) ≤
        (zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2)) :=
      hzi.trans (Nat.mul_le_mul_left _ (by have := hCz π; omega))
    exact h6.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmul) 1)
  have hz_sh : 312 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool F_sh) := fun hm => by
    set a := m / 12
    have ha26 : 26 ≤ a := by omega
    have hm_ub : m + 3 ≤ 12 * a + 14 := by omega
    have hpoly : 1 + (m * m + 1) * (3 + m * m * (m + 2)) ≤ 2 ^ (3 * a) :=
      (minhit_poly_le_pow5 m).trans ((Nat.pow_le_pow_left hm_ub 5).trans (pow2_ge_poly5_12 a ha26))
    have ha4 : a + 3 * a ≤ m / 3 := by omega
    have hpow4 : 2 ^ a * 2 ^ (3 * a) ≤ 2 ^ (m / 3) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) ha4
    by_contra hlt
    have hlt' : zddSize π (familyToBool F_sh) + 1 ≤ 2 ^ a := by omega
    have h1 : (zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2)) ≤
        2 ^ a * (3 + m * m * (m + 2)) := Nat.mul_le_mul_right _ hlt'
    have hmul : (m * m + 1) * ((zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2))) ≤
        (m * m + 1) * (2 ^ a * (3 + m * m * (m + 2))) :=
      Nat.mul_le_mul_left _ h1
    have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 26)
      (Nat.pow_le_pow_right (by decide) ha26)
    have hstrict : 1 + (m * m + 1) * (2 ^ a * (3 + m * m * (m + 2))) <
        2 ^ a * (1 + (m * m + 1) * (3 + m * m * (m + 2))) := by nlinarith
    have hlt_pow : 1 + (m * m + 1) *
        ((zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2))) < 2 ^ (m / 3) :=
      lt_of_le_of_lt (Nat.add_le_add_left hmul 1)
        (lt_of_lt_of_le hstrict (Nat.le_trans (Nat.mul_le_mul_left _ hpoly) hpow4))
    exact absurd hz_inter (Nat.not_le_of_lt hlt_pow)
  refine ⟨fun G hwo heval => ?_, hz_inter, hz_sh,
    fun G hwo heval => nakamura24_theorem6_obdd m π G hwo (fun x => (heval x).trans (congrFun htoBool x)),
    fun hm => (htoBool ▸ (nakamura24_theorem6_zdd m π).2.2 hm)⟩
  have ho_sub : obddSize π (familyToBool F_sh) ≤ G.size := obddSize_le_of_wellOrdered hwo heval
  have ho_inter : 2 ^ (m / 3) ≤ obddSize π (familyToBool F_sh) * obddSize π (familyToBool C) := by
    have hc := canonicalOBDD_spec π (evalPermMat m)
    have h6 := nakamura24_theorem6_obdd m π (canonicalOBDD π (evalPermMat m)) hc.1.wellOrdered hc.2
    have hoi := obddSize_inter_le π (familyToBool F_sh) (familyToBool C)
    rw [← hsplit, htoBool] at hoi
    exact h6.trans (by simpa [obddSize] using hoi)
  have hB1 : 2 ^ (m / 3) ≤ G.size * (1 + (m * m + 1) * (2 + m * m * (m + 2))) :=
    ho_inter.trans (Nat.mul_le_mul ho_sub (hCo π))
  refine ⟨hB1, fun hm => ?_⟩
  set b := m / 6
  have hb52 : 52 ≤ b := by omega
  have hm_ub : m + 3 ≤ 6 * b + 8 := by omega
  have hpoly : 1 + (m * m + 1) * (2 + m * m * (m + 2)) < 2 ^ b := by
    have hlt : 1 + (m * m + 1) * (2 + m * m * (m + 2)) < 1 + (m * m + 1) * (3 + m * m * (m + 2)) := by
      nlinarith
    exact hlt.trans_le ((minhit_poly_le_pow5 m).trans ((Nat.pow_le_pow_left hm_ub 5).trans (pow2_ge_poly5_6 b hb52)))
  have hpow2 : 2 ^ b * 2 ^ b ≤ 2 ^ (m / 3) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra hlt
  have hlt' : G.size < 2 ^ b := by omega
  have hpos := hwo.size_pos
  have hmul : G.size * (1 + (m * m + 1) * (2 + m * m * (m + 2))) < 2 ^ b * 2 ^ b :=
    Nat.mul_lt_mul_of_lt_of_lt hlt' hpoly
  omega

/-! ### Section 4d: Explicit BDD Input-Size Transfer (`Sec 3.5` / `Lemma 2`) -/

/-- **BDD Polynomial Input Transfer (`Sec 3.5`):** Any set family represented by a ZDD of size `≤ B`
under `π` admits a reduced (and well-ordered) OBDD under the same ordering `π` of size `≤ 1 + (N + 1) * B`. -/
theorem bdd_poly_input_transfer {N : Nat} (π : Equiv.Perm (Fin N)) (F : SetFamily N)
    {B : Nat} (hB : zddSize π (familyToBool F) ≤ B) :
    obddSize π (familyToBool F) ≤ 1 + (N + 1) * B ∧
    ∃ G : OBDD N, WellOrdered π G ∧ (∀ x, evalOBDD G x = familyToBool F x) ∧
      G.size ≤ 1 + (N + 1) * B := by
  have hc := canonicalOBDD_spec π (familyToBool F)
  have hle := obdd_poly_of_zdd π F hB
  exact ⟨hle, canonicalOBDD π (familyToBool F), hc.1.wellOrdered, hc.2, hle⟩

/-- **BDD Intersection Transfer (`Sec 3.5`):** Product OBDD size bound `B_<(F ∩ G) ≤ B_<(F) * B_<(G)`
under arbitrary variable ordering `π`. -/
theorem bdd_size_inter_poly_transfer {N : Nat} (π : Equiv.Perm (Fin N)) (F G : SetFamily N) :
    obddSize π (familyToBool (F ∩ G)) ≤ obddSize π (familyToBool F) * obddSize π (familyToBool G) := by
  have hsp : familyToBool (F ∩ G) = fun x => familyToBool F x && familyToBool G x := by
    funext x; simp [familyToBool]
  rw [hsp]; exact obddSize_inter_le π (familyToBool F) (familyToBool G)

/-! ## Section 5: Concrete Refutations & Ground-Truth Witnesses (`m = 3`, `m = 2`, `n = 1` `Lemma 2`) -/

/-- Explicit `m = 3` refutation witness `{'y1', 'y2', 'y6', 'y9'}` (`{0, 1, 5, 8}` in 0-indexed
row-major `Fin 9`, corresponding to matrix rows `[1,1,0], [0,0,1], [0,0,1]`). -/
def witnessMinHitM3 : Finset (Fin (3 * 3)) :=
  {0, 1, 5, 8}

private theorem fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩; have h : v = 0 ∨ v = 1 := by omega
  rcases h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem m3_col0_only (t : Fin 3) (v : Fin (3 * 3)) (hv : v ∈ witnessMinHitM3)
    (h : gridEquiv 3 (t, 0) = v) : v = 0 := by
  have hval : t.val * 3 + (0 : Fin 3).val = v.val := congrArg Fin.val h
  simp only [witnessMinHitM3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rfl
  · change t.val * 3 + 0 = 1 at hval; exact absurd hval (by omega)
  · change t.val * 3 + 0 = 5 at hval; exact absurd hval (by omega)
  · change t.val * 3 + 0 = 8 at hval; exact absurd hval (by omega)

private theorem m3_col1_only (t : Fin 3) (v : Fin (3 * 3)) (hv : v ∈ witnessMinHitM3)
    (h : gridEquiv 3 (t, 1) = v) : v = 1 := by
  have hval : t.val * 3 + (1 : Fin 3).val = v.val := congrArg Fin.val h
  simp only [witnessMinHitM3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · change t.val * 3 + 1 = 0 at hval; exact absurd hval (by omega)
  · rfl
  · change t.val * 3 + 1 = 5 at hval; exact absurd hval (by omega)
  · change t.val * 3 + 1 = 8 at hval; exact absurd hval (by omega)

private theorem m3_row1_only (t : Fin 3) (v : Fin (3 * 3)) (hv : v ∈ witnessMinHitM3)
    (h : gridEquiv 3 (1, t) = v) : v = 5 := by
  have hval : (1 : Fin 3).val * 3 + t.val = v.val := congrArg Fin.val h
  have ht : t.val < 3 := t.isLt
  simp only [witnessMinHitM3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · change 1 * 3 + t.val = 0 at hval; exact absurd hval (by omega)
  · change 1 * 3 + t.val = 1 at hval; exact absurd hval (by omega)
  · rfl
  · change 1 * 3 + t.val = 8 at hval; exact absurd hval (by omega)

private theorem m3_row2_only (t : Fin 3) (v : Fin (3 * 3)) (hv : v ∈ witnessMinHitM3)
    (h : gridEquiv 3 (2, t) = v) : v = 8 := by
  have hval : (2 : Fin 3).val * 3 + t.val = v.val := congrArg Fin.val h
  have ht : t.val < 3 := t.isLt
  simp only [witnessMinHitM3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · change 2 * 3 + t.val = 0 at hval; exact absurd hval (by omega)
  · change 2 * 3 + t.val = 1 at hval; exact absurd hval (by omega)
  · change 2 * 3 + t.val = 5 at hval; exact absurd hval (by omega)
  · rfl

private theorem m3_hhit : ∀ A ∈ paperRowColFamily 3, ¬ Disjoint witnessMinHitM3 A := by
  intro A hA
  rcases (mem_paperRowColFamily_iff A).mp hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact Finset.not_disjoint_iff.mpr ⟨0, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
    · exact Finset.not_disjoint_iff.mpr ⟨5, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨2, Finset.mem_univ _, Fin.ext rfl⟩⟩
    · exact Finset.not_disjoint_iff.mpr ⟨8, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨2, Finset.mem_univ _, Fin.ext rfl⟩⟩
  · rcases j with ⟨jv, hjv⟩
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · exact Finset.not_disjoint_iff.mpr ⟨0, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
    · exact Finset.not_disjoint_iff.mpr ⟨1, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
    · exact Finset.not_disjoint_iff.mpr ⟨5, by simp [witnessMinHitM3],
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Fin.ext rfl⟩⟩

private theorem m3_hmin (S' : Finset (Fin (3 * 3))) (hSS : S' ⊂ witnessMinHitM3) :
    ∃ A ∈ paperRowColFamily 3, Disjoint S' A := by
  obtain ⟨u, huW, huS'⟩ := Finset.exists_of_ssubset hSS
  have hdisj_row (r : Fin 3)
      (hall : ∀ t : Fin 3, ∀ v ∈ witnessMinHitM3, gridEquiv 3 (r, t) = v → v = u) :
      ∃ L ∈ paperRowColFamily 3, Disjoint S' L :=
    ⟨paperRowSet 3 r, (mem_paperRowColFamily_iff _).mpr (Or.inl ⟨r, rfl⟩),
      Finset.disjoint_left.mpr fun v hvS' hvA => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvA
        exact huS' (hall t _ (hSS.1 hvS') rfl ▸ hvS')⟩
  have hdisj_col (c : Fin 3)
      (hall : ∀ t : Fin 3, ∀ v ∈ witnessMinHitM3, gridEquiv 3 (t, c) = v → v = u) :
      ∃ L ∈ paperRowColFamily 3, Disjoint S' L :=
    ⟨paperColSet 3 c, (mem_paperRowColFamily_iff _).mpr (Or.inr ⟨c, rfl⟩),
      Finset.disjoint_left.mpr fun v hvS' hvA => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvA
        exact huS' (hall t _ (hSS.1 hvS') rfl ▸ hvS')⟩
  simp only [witnessMinHitM3, Finset.mem_insert, Finset.mem_singleton] at huW
  rcases huW with rfl | rfl | rfl | rfl
  · exact hdisj_col 0 m3_col0_only
  · exact hdisj_col 1 m3_col1_only
  · exact hdisj_row 1 m3_row1_only
  · exact hdisj_row 2 m3_row2_only

private theorem m3_hnot : witnessMinHitM3 ∉ permMat 3 := by
  intro hm; rw [permMat, mem_boolToFamily, evalPermMat, decide_eq_true_eq] at hm
  have h0 : (0 : Fin 3) ∈ rowOnes (famAssign witnessMinHitM3) 0 := by
    simp only [rowOnes, Finset.mem_filter, Finset.mem_univ, true_and, famAssign_apply,
      decide_eq_true_eq]
    rw [show gridEquiv 3 (0, 0) = (0 : Fin (3 * 3)) from Fin.ext rfl]
    simp [witnessMinHitM3]
  have h1 : (1 : Fin 3) ∈ rowOnes (famAssign witnessMinHitM3) 0 := by
    simp only [rowOnes, Finset.mem_filter, Finset.mem_univ, true_and, famAssign_apply,
      decide_eq_true_eq]
    rw [show gridEquiv 3 (0, 1) = (1 : Fin (3 * 3)) from Fin.ext rfl]
    simp [witnessMinHitM3]
  exact absurd (congrArg Fin.val (Finset.card_le_one.mp (hm.1 0).le _ h0 _ h1)) (by decide)

private theorem m3_hmem : witnessMinHitM3 ∈ famMinHit (paperRowColFamily 3) := by
  rw [mem_famMinHit_iff]
  exact ⟨m3_hhit, m3_hmin⟩

/-- Ground-truth `m = 3` refutation of unguarded `F_m^♯ = P_m`: `witnessMinHitM3` belongs to
`famMinHit (paperRowColFamily 3)`, has cardinality `4 ≠ 3`, and does not belong to `permMat 3`,
hence `famMinHit (paperRowColFamily 3) ≠ permMat 3`. -/
theorem nakamura24_minhit_m3_refutation :
    witnessMinHitM3 ∈ famMinHit (paperRowColFamily 3) ∧
    witnessMinHitM3 ∉ permMat 3 ∧
    famMinHit (paperRowColFamily 3) ≠ permMat 3 := by
  constructor
  · exact m3_hmem
  · constructor
    · exact m3_hnot
    · intro heq
      have hmem := m3_hmem
      rw [heq] at hmem
      exact m3_hnot hmem

/-- Ground-truth `m = 2` equivalence: for `m = 2`, every minimal row-column hitting set has
cardinality `2`, so `famMinHit (paperRowColFamily 2) = permMat 2`. -/
theorem paperRowCol_minHit_eq_permMat_m2 : famMinHit (paperRowColFamily 2) = permMat 2 := by
  ext S; refine ⟨fun hS => ?_, fun hS => ?_⟩
  · obtain ⟨hhit, hmin⟩ := mem_famMinHit_iff.mp hS
    have hhit2 : ∀ (L : Finset (Fin 4)) (a b : Fin 4), L ∈ paperRowColFamily 2 →
        (∀ u ∈ L, u = a ∨ u = b) → a ∈ S ∨ b ∈ S := fun L a b hL hsub => by
      obtain ⟨u, huS, huL⟩ := Finset.not_disjoint_iff.mp (hhit L hL)
      rcases hsub u huL with rfl | rfl <;> [exact Or.inl huS; exact Or.inr huS]
    let p00 : Fin 4 := 0; let p01 : Fin 4 := 1
    let p10 : Fin 4 := 2; let p11 : Fin 4 := 3
    have hr0 : p00 ∈ S ∨ p01 ∈ S :=
      hhit2 _ p00 p01 ((mem_paperRowColFamily_iff _).mpr (Or.inl ⟨0, rfl⟩)) fun u hu => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
        rcases fin2_eq t with rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Fin.ext rfl)
    have hr1 : p10 ∈ S ∨ p11 ∈ S :=
      hhit2 _ p10 p11 ((mem_paperRowColFamily_iff _).mpr (Or.inl ⟨1, rfl⟩)) fun u hu => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
        rcases fin2_eq t with rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Fin.ext rfl)
    have hc0 : p00 ∈ S ∨ p10 ∈ S :=
      hhit2 _ p00 p10 ((mem_paperRowColFamily_iff _).mpr (Or.inr ⟨0, rfl⟩)) fun u hu => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
        rcases fin2_eq t with rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Fin.ext rfl)
    have hc1 : p01 ∈ S ∨ p11 ∈ S :=
      hhit2 _ p01 p11 ((mem_paperRowColFamily_iff _).mpr (Or.inr ⟨1, rfl⟩)) fun u hu => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
        rcases fin2_eq t with rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Fin.ext rfl)
    have hforce : ∀ {a b : Fin 4}, a ≠ b → a ∈ S → b ∈ S →
        (∀ A ∈ paperRowColFamily 2, ¬ Disjoint ({a, b} : Finset (Fin 4)) A) → S.card = 2 :=
      fun {a b} hne ha hb hDh => by
        have hD : ({a, b} : Finset (Fin 4)) ⊆ S := by simp [Finset.insert_subset_iff, ha, hb]
        have heq : S = {a, b} := by
          by_contra hnc
          obtain ⟨A, hA, hdisj⟩ :=
            hmin {a, b} (Finset.ssubset_iff_subset_ne.mpr ⟨hD, fun h => hnc h.symm⟩)
          exact hDh A hA hdisj
        rw [heq, Finset.card_pair hne]
    have h01_10 : p01 ∈ S → p10 ∈ S → S.card = 2 := by
      intro h01 h10
      refine hforce (by decide) h01 h10 fun A hA => ?_
      rcases (mem_paperRowColFamily_iff A).mp hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rcases fin2_eq i with rfl | rfl
        · exact Finset.not_disjoint_iff.mpr ⟨p01, by simp,
            Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Fin.ext rfl⟩⟩
        · exact Finset.not_disjoint_iff.mpr ⟨p10, by simp,
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
      · rcases fin2_eq j with rfl | rfl
        · exact Finset.not_disjoint_iff.mpr ⟨p10, by simp,
            Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Fin.ext rfl⟩⟩
        · exact Finset.not_disjoint_iff.mpr ⟨p01, by simp,
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
    have hcard2 : S.card = 2 := by
      by_cases h00 : p00 ∈ S <;> by_cases h11 : p11 ∈ S
      · refine hforce (by decide) h00 h11 fun A hA => ?_
        rcases (mem_paperRowColFamily_iff A).mp hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rcases fin2_eq i with rfl | rfl
          · exact Finset.not_disjoint_iff.mpr ⟨p00, by simp,
              Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
          · exact Finset.not_disjoint_iff.mpr ⟨p11, by simp,
              Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Fin.ext rfl⟩⟩
        · rcases fin2_eq j with rfl | rfl
          · exact Finset.not_disjoint_iff.mpr ⟨p00, by simp,
              Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext rfl⟩⟩
          · exact Finset.not_disjoint_iff.mpr ⟨p11, by simp,
              Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Fin.ext rfl⟩⟩
      · exact h01_10 (hc1.resolve_right h11) (hr1.resolve_right h11)
      · exact h01_10 (hr0.resolve_left h00) (hc0.resolve_left h00)
      · exact h01_10 (hr0.resolve_left h00) (hc0.resolve_left h00)
    have hC : S ∈ exactCardFamily (2 * 2) 2 := by simp [exactCardFamily, hcard2]
    have hinter : S ∈ famMinHit (paperRowColFamily 2) ∩ exactCardFamily (2 * 2) 2 :=
      Finset.mem_inter.mpr ⟨hS, hC⟩
    rwa [paperRowCol_minHit_inter_exactCard 2] at hinter
  · rw [← paperRowCol_minHit_inter_exactCard 2] at hS
    exact (Finset.mem_inter.mp hS).1

/-- Concrete `decide` ground-truth sanity check for `m = 2` (`evalPermMat 2`, `evalHW 2`,
`permMat 2`, `hwHalfFamily 2`, and `paperRowCol_minHit_inter_exactCard 2`). -/
theorem witness_family_eval_decide :
    evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 0 ∨ idx.val = 3)) = true ∧
    evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 1 ∨ idx.val = 2)) = true ∧
    evalPermMat 2 (fun _ : Fin 4 => false) = false ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 0)) = true ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 1)) = false := by
  decide

private theorem obdd_neg_one_ge_three (G : OBDD 1) (hwo : WellOrdered (Equiv.refl (Fin 1)) G)
    (heval : ∀ x, evalOBDD G x = familyToBool ({∅} : SetFamily 1) x) : 3 ≤ G.size := by
  have hf_f : familyToBool ({∅} : SetFamily 1) (fun _ => false) = true := by
    have hsf : supportSet (fun _ : Fin 1 => false) = ∅ := by ext i; simp [supportSet]
    simp [familyToBool, hsf]
  have hf_t : familyToBool ({∅} : SetFamily 1) (fun _ => true) = false := by
    have hst : supportSet (fun _ : Fin 1 => true) = Finset.univ := by ext i; simp [supportSet]
    simp only [familyToBool, decide_eq_false_iff_not, hst, Finset.mem_singleton]
    intro heq; have h0 := Finset.mem_univ (0 : Fin 1); rw [heq] at h0; exact Finset.notMem_empty _ h0
  rcases hroot : G.nodes[G.root]'hwo.root_lt with b | ⟨v, lo, hi⟩
  · have hget : G.nodes[G.root]? = some (.sink b) :=
      (List.getElem?_eq_getElem hwo.root_lt).trans (congrArg some hroot)
    have h0 : b = true := by
      have h := heval (fun _ => false); rw [hf_f] at h
      have ev : evalOBDD G (fun _ => false) = b := by unfold evalOBDD evalNode evalNodeFuel; rw [hget]
      exact ev.symm.trans h
    have h1 : b = false := by
      have h := heval (fun _ => true); rw [hf_t] at h
      have ev : evalOBDD G (fun _ => true) = b := by unfold evalOBDD evalNode evalNodeFuel; rw [hget]
      exact ev.symm.trans h
    exact absurd (h0.symm.trans h1) (by decide)
  · have hch := hwo.nodes_wo G.root hwo.root_lt v lo hi hroot
    have hrv : ((Equiv.refl (Fin 1)).symm v).val = 0 := by simp
    have hr_rt : idxRank (Equiv.refl (Fin 1)) G.nodes G.root = 0 := by
      rw [idxRank_getElem _ _ _ hwo.root_lt, hroot]; exact hrv
    have hne_rl : G.root ≠ lo := fun heq => by rw [heq] at hr_rt; omega
    have hne_rh : G.root ≠ hi := fun heq => by rw [heq] at hr_rt; omega
    have hne_lh : lo ≠ hi := fun heq => by
      have hget : G.nodes[G.root]? = some (.branch v lo hi) :=
        (List.getElem?_eq_getElem hwo.root_lt).trans (congrArg some hroot)
      have hstep : ∀ x : Fin 1 → Bool,
          evalOBDD G x = evalNodeFuel G.nodes 1 hi x := fun x => by
        unfold evalOBDD evalNode; rw [evalNodeFuel, hget]; dsimp only
        split_ifs
        · exact rfl
        · rw [heq]
      have hr_hi : idxRank (Equiv.refl (Fin 1)) G.nodes hi = 1 := by
        have := idxRank_le (Equiv.refl (Fin 1)) G.nodes hi; omega
      rcases hnd_hi : G.nodes[hi]'hch.2.1 with b | ⟨v', _, _⟩
      · have hget_hi : G.nodes[hi]? = some (.sink b) :=
          (List.getElem?_eq_getElem hch.2.1).trans (congrArg some hnd_hi)
        have hb : ∀ x, evalNodeFuel G.nodes 1 hi x = b := fun x => by
          unfold evalNodeFuel; rw [hget_hi]
        have h0 := heval (fun _ => false); rw [hstep _, hb, hf_f] at h0
        have h1 := heval (fun _ => true); rw [hstep _, hb, hf_t] at h1
        exact absurd (h0.symm.trans h1) (by decide)
      · have hr := idxRank_getElem (Equiv.refl (Fin 1)) G.nodes hi hch.2.1
        rw [hnd_hi] at hr; simp [nodeRank] at hr; omega
    have hfin : ({G.root, lo, hi} : Finset Nat) ⊆ Finset.range G.size := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> [exact Finset.mem_range.mpr hwo.root_lt;
        exact Finset.mem_range.mpr hch.1; exact Finset.mem_range.mpr hch.2.1]
    have hc3 : ({G.root, lo, hi} : Finset Nat).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_lh]; simp [hne_rl, hne_rh]
    exact hc3 ▸ (Finset.card_le_card hfin).trans_eq (Finset.card_range G.size)

/-- Strict `n = 1` `Lemma 2` `+1` negative control (`F := {∅}`): under `π = Equiv.refl (Fin 1)`,
`zddSize π ({∅}) = 1` whereas `3 ≤ obddSize π ({∅})`, demonstrating both that naive
`B_<(F) ≤ (n + 1) * Z_<(F)` fails (`3 > 2`) and that repaired `B_<(F) ≤ 1 + (n + 1) * Z_<(F)`
(`3 ≤ 3`) is tight. -/
theorem lemma2_plus_one_negative_control :
    let f := familyToBool ({∅} : SetFamily 1)
    zddSize (Equiv.refl (Fin 1)) f = 1 ∧
    3 ≤ obddSize (Equiv.refl (Fin 1)) f ∧
    ¬ (obddSize (Equiv.refl (Fin 1)) f ≤ (1 + 1) * zddSize (Equiv.refl (Fin 1)) f) ∧
    obddSize (Equiv.refl (Fin 1)) f ≤ 1 + (1 + 1) * zddSize (Equiv.refl (Fin 1)) f := by
  intro f
  let Gz : ZDD 1 := ⟨[.sink true], 0⟩
  have hGz_wo : WellOrderedZDD (Equiv.refl (Fin 1)) Gz :=
    ⟨by decide, fun u hu v lo hi hnd => by
      have : u = 0 := by dsimp [Gz, ZDD.toOBDD] at hu; omega
      subst this; dsimp [Gz, ZDD.toOBDD] at hnd; cases hnd⟩
  have hGz_ev : ∀ x : Fin 1 → Bool, evalZDD (Equiv.refl (Fin 1)) Gz x = f x := fun x => by
    unfold evalZDD evalZDDNode evalZDDNodeAt; dsimp [Gz]
    have hrk : idxRank (Equiv.refl (Fin 1)) [BDDNode.sink true] 0 = 1 := rfl
    have hevl : evalZDDLocal (Equiv.refl (Fin 1)) [BDDNode.sink true] 0 x = true := rfl
    rw [hrk, hevl, Bool.and_true, Bool.eq_iff_iff, zerosInRange_eq_true_iff]
    simp only [Equiv.refl_symm, Equiv.refl_apply, f, familyToBool, decide_eq_true_eq,
      Finset.mem_singleton]
    refine ⟨fun h => ?_, fun hs j _ _ => ?_⟩
    · ext i; have : i = 0 := Fin.ext (by omega)
      subst this; simp [supportSet, h 0 (Nat.zero_le _) (by decide)]
    · by_contra hn
      have hj : j ∈ supportSet x := (mem_supportSet x j).mpr (Bool.eq_true_of_not_eq_false hn)
      rw [hs] at hj; exact Finset.notMem_empty _ hj
  have hz1 : zddSize (Equiv.refl (Fin 1)) f = 1 :=
    Nat.le_antisymm (zddSize_le_of_wellOrdered hGz_wo hGz_ev) (zddSize_pos _ _)
  have hc := canonicalOBDD_spec (Equiv.refl (Fin 1)) f
  have ho3 : 3 ≤ obddSize (Equiv.refl (Fin 1)) f :=
    obdd_neg_one_ge_three (canonicalOBDD (Equiv.refl (Fin 1)) f) hc.1.wellOrdered hc.2
  refine ⟨hz1, ho3, fun h => by omega, (nakamura24_lemma2_obdd_le_zdd (Equiv.refl (Fin 1)) f).1⟩

end PNP.NakamuraND24FamilyAlgebraBlowupTheorem
