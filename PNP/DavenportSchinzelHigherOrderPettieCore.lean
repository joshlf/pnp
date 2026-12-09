/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DavenportSchinzelOrder3HartSharirCore
import Mathlib.Data.Nat.Choose.Basic
/-!
# Higher-Order Davenport–Schinzel Sequences and Exact Order-5 Ackermann Envelopes
Formalizes the higher-order Davenport–Schinzel extremal hierarchy `λ_s(n)` for all `s ≥ 4`, including Pettie's sharp
order-5 theorem `λ_5(n) = Θ(n α(n) 2^{α(n)})`.
## References
- H. Davenport & A. Schinzel (1965), *A Combinatorial Problem Connected with Differential Equations*, *American Journal
of Mathematics* 87(3):684, `doi:10.2307/2373068`.
- P. K. Agarwal, M. Sharir & P. Shor (1989), *Sharp upper and lower bounds on the length of general Davenport-Schinzel
sequences*, *Journal of Combinatorial Theory, Series A* 52(2):228–274, `doi:10.1016/0097-3165(89)90032-0`.
- G. Nivasch (2010), *Improved bounds and new techniques for Davenport--Schinzel sequences and their generalizations*,
*Journal of the ACM* 57(3):1–44, `doi:10.1145/1706591.1706597`.
- S. Pettie (2011), *Origins of Nonlinearity in Davenport–Schinzel Sequences*, *SIAM Journal on Discrete Mathematics*
25(1):211–233, `doi:10.1137/080735862`.
- S. Pettie (2015), *Sharp Bounds on Davenport-Schinzel Sequences of Every Order*, *Journal of the ACM* 62(5):1–40,
`doi:10.1145/2794075`.
## Prior-Art Attribution
Related Lean 4 developments credited without code overlap: `https://github.com/facebookresearch/atlas-lean`
(`DavenportSchinzel.lean`, 128-line defs-only); `https://github.com/cslib-community/cslib-frontier` (renamed to
`https://github.com/cslib-community/complexitylib`, `InverseAckermann.lean`/`Tarjan.lean`).
-/
set_option autoImplicit false namespace PNP.DavenportSchinzelHigherOrderPettieCore open Finset open scoped BigOperators
open PNP.DavenportSchinzelOrder3HartSharirCore
local syntax "by(" withoutPosition(sepBy1(tactic, ";")) ")" : term local notation "AB" => List.nodup_iff_count_le_one.mp
local macro_rules | `(term| by( $ts;* )) => `(term| (by $ts;*)) local notation "AC" => List.eq_nil_of_length_eq_zero
private abbrev zmar {α : Type*} {a : α} (l₁ : List α) {l₂ : List α} (h : a ∈ l₂) := List.mem_append_right l₁ h
private abbrev zmal {α : Type*} {a : α} {l₁ : List α} (l₂ : List α) (h : a ∈ l₁) := List.mem_append_left l₂ h
local macro "ob " p:Lean.Parser.Tactic.rcasesPatMed " := " t:term : tactic => `(tactic| obtain $p := $t)
private abbrev zpr {a m n : ℕ} (ha : 0 < a) (h : m ≤ n) : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha h
local macro "hv " h:ident " : " ty:term " := " t:term : tactic => `(tactic| have $h : $ty := $t)
private abbrev zpl {a b : ℕ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := Nat.pow_le_pow_left h n
private abbrev zrm (n : ℕ) {m : ℕ} (h : 0 < m) : n ≤ n * m := Nat.le_mul_of_pos_right n h local notation "aw" => altWord
private abbrev zlm (n : ℕ) {m : ℕ} (h : 0 < m) : n ≤ m * n := Nat.le_mul_of_pos_left n h local notation "Ay" => congrArg
private abbrev zsa {α} {l₁ l₂ r₁ r₂ : List α} := @List.Sublist.append α l₁ l₂ r₁ r₂ local notation "BT" => List.map_cons
private abbrev zop (n m : ℕ) (h : 0 < m) : 1 ≤ m ^ n := Nat.one_le_pow n m h local notation "Aa" => List.mem_of_getElem?
local macro "bc " h:ident " : " t:term : tactic => `(tactic| by_cases $h : $t) local notation "lgt" => List.getElem_take
private abbrev zss {α} {a : α} {l : List α} := @List.singleton_sublist α a l local notation "Ab" => List.length_finRange
local macro "hv " h:ident " := " t:term : tactic => `(tactic| have $h := $t) local notation "Ac" => Finset.sum_eq_single
private abbrev zfcl {α} {s t : Finset α} := @Finset.card_le_card α s t private abbrev zlt {a b c} := @Nat.le_trans a b c
private abbrev znn {α} {l : List α} := @List.ne_nil_of_length_pos α l local notation "A8" => List.sublist_append_iff.mp
private abbrev zlp {α} {l : List α} := @List.length_pos_of_ne_nil α l local notation "A9" => List.Nodup.getElem_inj_iff
private abbrev zgm {α} {l : List α} {n} := @List.getElem_mem α l n private abbrev zmr {a b} := @Nat.mul_le_mul_right a b
private abbrev zmm {a b c d} := @Nat.mul_le_mul a b c d local notation "BO" => Nat.mul_pow local notation "Ah" => Or.inl
local macro "bn " h:ident : tactic => `(tactic| by_contra $h) local macro "sb " h:ident : tactic => `(tactic| subst $h)
local macro "it " xs:ident+ : tactic => `(tactic| intro $xs*) local macro "rf " t:term : tactic => `(tactic| refine $t)
local macro "ex " t:term : tactic => `(tactic| exact $t) private abbrev zsar {α} := @List.sublist_append_right α
private abbrev zsal {α} := @List.sublist_append_left α private abbrev zar {a b} := @Nat.add_le_add_right a b
private abbrev zml {a b} := @Nat.mul_le_mul_left a b private abbrev zal {a b} := @Nat.add_le_add_left a b
local macro "cn" : tactic => `(tactic| constructor) local macro "si" : tactic => `(tactic| split_ifs)
private abbrev zfsl {ι α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α] {s : Finset ι} {f g : ι → α} (h
 : ∀ i ∈ s, f i ≤ g i) := Finset.sum_le_sum h local notation "AV" => List.mem_replicate.mp local notation "Ai" => Or.inr
local macro "so " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp
 only [$s,*] $(l)?) local notation "AD" => List.idxOf_lt_length_iff.mpr local notation "Bw" => Prod.mk.inj
local macro "sp " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp
 [$s,*] $(l)?) local notation "Cc" => Nat.le_of_add_le_add_right local notation "Ax" => List.mem_filter.mp
local macro "rc " g:Lean.Parser.Tactic.elimTarget,+ " with " p:Lean.Parser.Tactic.rcasesPatLo : tactic =>
`(tactic| rcases $g,* with $p) local notation "AE" => ds_blocked_base_row_bound local notation "A4" => List.flatten_cons
local macro "ob " p:Lean.Parser.Tactic.rcasesPatMed " : " ty:term " := " t:term : tactic => `(tactic| obtain $p :
 $ty := $t) private theorem zble {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h
private theorem zblt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h local notation "BW" => ackP_succ_succ
local notation "zbl" => zble rfl local notation "zbt" => zblt rfl local macro "ac" : tactic => `(tactic| ac_rfl)
 local macro "cg1" : tactic => `(tactic| congr 1) local syntax "E" "(" withoutPosition(sepBy1(tactic, ";")) ")" : tactic
local macro_rules | `(tactic| E($ts;*)) => `(tactic| exact (by($ts;*))) local notation "AF" => List.drop_eq_getElem_cons
local syntax "O2" "(" withoutPosition(tactic ";" tactic) ")" : tactic local notation "CO" => Nat.le_of_mul_le_mul_left
local macro_rules | `(tactic| O2($a; $b)) => `(tactic| (first | $a; skip | $b; skip)) local notation "Bx" => Nat.pow_add
local syntax "R" "(" withoutPosition(sepBy1(tactic, ";")) ")" : tactic local notation "Ci" => Nat.sub_lt_left_of_lt_add
local macro_rules | `(tactic| R($ts;*)) => `(tactic| refine (by($ts;*))) local notation "AG" => Finset.disjoint_left.mpr
local notation "nms" => Nat.mul_assoc local notation "nma" => Nat.mul_add local notation "nam" => Nat.add_mul
local notation "nom" => Nat.one_mul local notation "ntm" => Nat.two_mul local notation "nmo" => Nat.mul_one
local notation "AQ" => List.Sublist.cons_cons local notation "AW" => List.mem_toFinset.mpr local notation "Ck" => absurd
local notation "AR" => List.sublist_cons_self local notation "Cy" => Nat.sub_le_of_le_add local notation "DX" => Fin.ext
local notation "AS" => List.count_eq_zero.mpr local notation "A7" => List.mem_flatMap.mp local notation "B1" => dsLambda
local notation "AT" => Finset.sum_add_distrib local notation "An" => compressAdj_isDSSeq local notation "DV" => Prod.fst
local notation "AU" => Finset.mem_biUnion.mpr local notation "BE" => Nat.lt_of_lt_of_le local notation "CA" => IsAltFree
local notation "Cg" => Nat.eq_zero_of_le_zero local notation "CZ" => Nat.add_sub_of_le local notation "CM" => Nat.sub_le
local notation "Cw" => Nat.le_of_succ_le_succ local notation "Cs" => Nat.sub_pos_of_lt local notation "BD" => List.range
local notation "Cx" => Nat.lt_of_succ_lt_succ local notation "D1" => Nat.add_sub_assoc local notation "BF" => supGlobSet
local notation "D9" => List.count_pos_iff.mpr local notation "A5" => List.append_assoc local notation "BH" => hasPrevSup
local notation "DL" => List.drop_eq_nil_of_le local notation "BG" => List.count_filter local notation "BJ" => hasNextSup
local notation "AX" => List.mem_singleton.mp local notation "CH" => Nat.sub_add_cancel local notation "C7" => Nat.choose
local notation "AY" => List.take_append_drop local notation "BI" => Finset.mem_filter local notation "CY" => Nat.sub_sub
local notation "AZ" => Finset.mem_filter.mpr local notation "BK" => List.Sublist.refl local notation "Cn" => Nat.zero_le
local notation "DA" => List.count_pos_iff.mp local notation "BM" => List.count_append local notation "By" => Nat.pow_pos
local notation "DD" => Nat.le_div_iff_mul_le local notation "BN" => decide_eq_true_eq local notation "Bz" => Nat.mul_pos
local notation "DG" => List.getElem_finRange local notation "lnr" => List.nodup_range local notation "C3" => ackP_ge_two
local notation "DR" => List.length_singleton local notation "Ch" => Nat.lt_one_iff.mp local notation "C4" => DecidableEq
local notation "DS" => List.length_replicate local notation "Cz" => Nat.le_of_lt_succ local notation "C5" => List.length
local notation "DU" => List.singleton_append local notation "DF" => List.Sublist.cons local notation "C6" => compressAdj
local notation "D2" => Nat.sub_le_sub_right local notation "Ca" => Nat.lt_of_le_of_lt local notation "CL" => Nat.le_succ
local notation "Af" => List.mem_flatten.mpr local notation "B6" => Nat.add_sub_cancel local notation "Co" => Nat.pow_one
local notation "Ag" => List.mem_flatMap.mpr local notation "B7" => List.mem_cons_self local notation "Cq" => Nat.pow_two
local notation "Aj" => Finset.mem_filter.mp local notation "DH" => Bool.not_eq_true' local notation "CD" => Nat.add_comm
local notation "Ak" => Nat.choose_one_right local notation "DK" => List.sum_toFinset local notation "BP" => Nat.mul_comm
local notation "Am" => Nat.choose_succ_succ local notation "DP" => List.mem_finRange local notation "BR" => ackP_col_one
local notation "Ap" => List.getElem_reverse local notation "BV" => List.length_take local notation "CF" => Nat.add_assoc
local notation "CI" => Nat.le_sub_of_add_le local notation "BY" => List.length_drop local notation "Bg" => List.cons.inj
local notation "Cf" => Nat.add_right_cancel local notation "CG" => Nat.le_add_right local notation "Bi" => List.map_take
local notation "DE" => Nat.add_lt_of_lt_sub local notation "BQ" => List.filter_cons local notation "Bs" => List.map_drop
local notation "DQ" => List.reverse_reverse local notation "BS" => Fin.val_ne_of_ne local notation "Bt" => List.finRange
local notation "DT" => List.mem_toFinset.mp local notation "BU" => List.cons_append local notation "D3" => Nat.lt_irrefl
local notation "Ar" => List.length_flatten local notation "B8" => List.mem_append.mp local notation "Bu" => List.flatten
local notation "As" => List.length_reverse local notation "B9" => List.length_append local notation "Bv" => supHatBlocks
local notation "At" => List.filter_sublist local notation "BA" => List.getElem_idxOf local notation "fsu" => Finset.univ
local notation "Au" => List.nodup_finRange local notation "BB" => flatMap_flatten_eq local notation "CC" => Nat.succ_pos
local notation "Aw" => List.filterMap_cons local notation "BC" => map_filter_flatten local notation "CS" => supFstBlocks
local notation "Az" => List.flatten_append local notation "lgd" => List.getElem_drop local notation "CT" => supLstBlocks
local notation "B0" => altWord_sublist_add local notation "CJ" => Nat.lt_of_le_of_ne local notation "CW" => Nat.ne_of_gt
local notation "B2" => Nat.succ_eq_add_one local notation "CU" => supMidTaggedBlocks local notation "CX" => Nat.le_of_eq
local notation "B3" => List.reverse_append local notation "Cd" => Nat.pos_of_ne_zero local notation "Cl" => Nat.zero_add
local notation "B5" => List.length_flatMap local notation "Ce" => Nat.add_right_comm local notation "Cr" => Nat.add_zero
local notation "CN" => Nat.add_sub_cancel' local notation "D5" => Nat.lt_succ_iff.mp local notation "DM" => Nat.ne_of_lt
local notation "CR" => Nat.add_lt_add_left local notation "D7" => Finset.mem_map.mpr local notation "DW" => Fin.val_cast
local notation "D8" => Finset.Subset.refl local notation "BX" => List.length_cons local notation "Bj" => List.mem_map.mp
local notation "Ba" => List.getElem_map local notation "Bc" => List.ext_getElem local notation "Bd" => Bool.and_eq_true
local notation "Bf" => Finset.sum_congr local notation "Bh" => List.mem_reverse local notation "CK" => Nat.not_le_of_gt
local notation "CP" => Nat.le_of_not_lt local notation "CQ" => Nat.lt_of_not_le local notation "Cj" => Nat.not_lt_of_le
local notation "Ct" => Nat.lt_succ_self local notation "Cv" => Nat.succ_lt_succ local notation "DI" => Nat.succ_le_succ
local notation "DN" => List.drop_append local notation "DO" => Nat.lt_of_not_ge local notation "Bk" => List.append_nil
local notation "Bl" => List.nil_append local notation "Bm" => List.length_map local notation "Bn" => Finset.mem_univ
local notation "Bo" => ackP_mono_right local notation "Bp" => List.mem_append local notation "Bq" => Finset.card_map
local notation "CE" => Nat.le_add_left local notation "CV" => Nat.le_antisymm local notation "Cb" => Nat.not_lt_zero
local notation "D0" => Nat.div_add_mod local notation "D6" => List.append_inj local notation "DJ" => List.map_append
local notation "DY" => Option.some.inj local notation "BZ" => decide_eq_true local notation "Bb" => ackP_mono_left
local notation "Be" => List.replicate local notation "Br" => IsNodupBlocked local notation "CB" => Nat.add_le_add
local notation "D4" => Nat.lt_min.mp
local macro "acr0" : tactic => `(tactic| (simp only [nma, nam, nms, nom, nmo]; ac_rfl)) local notation "C8" => ackP_zero
local macro "acr" : tactic => `(tactic| (simp only [nma, nam, nms, ntm, nom, nmo]; ac_rfl))
local macro "sor " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp
 only [↓reduceIte, $s,*] $(l)?) local notation "Ad" => Nat.choose_le_choose local notation "Al" => supLoc
local macro "ds " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| dsimp
 [$s,*] $(l)?) local macro "smu " t:term : tactic => `(tactic| simpa using $t)
local macro "rwf " a:term " => " b:term l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| rw [show $a = $b
 from rfl] $(l)?) local notation "AL" => le_dsLambda_of_isDSSeq local notation "Ao" => supFst
local macro "rwac " a:term " => " b:term l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| rw [show $a = $b
 from by(ac)] $(l)?) local notation "A6" => List.mem_flatten.mp local notation "Aq" => supLst
local macro "rwa " a:term " => " b:term l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| rw [show $a = $b
 from by(acr)] $(l)?) local macro "LL" t:term:max : term => `(List (List $t))
local macro "LLL" t:term:max : term => `(List (List (List $t))) local macro "bS" : term => `(term| by(simp))
local macro "rf0" t:term : term => `(show $t from rfl) local macro "rfa" t:term : term => `(show $t from by(ac))
local macro "eK" a:term:max b:term:max : tactic => `(tactic| exact absurd $a $b) local notation "A3" => List.mem_cons.mp
local macro "spA" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [altWord] $(l)?)
private theorem le_eq_trans {a b c : ℕ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c := h1 ▸ h2 local notation "A0" => List.map_map
private theorem znle {a b : ℕ} (h : Nat.ble a b = false) : ¬ a ≤ b := fun h' => Bool.noConfusion (h.symm.trans
 (Nat.ble_eq.mpr h')) local notation "AA" => pettie_nivasch_superblock_decomposition local notation "BL" => Nat.pow_succ
private theorem zneq {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun h' => Bool.noConfusion (h.symm.trans
 (Nat.beq_eq.mpr h')) local notation "DB" => List.isChain_cons_cons.mp local notation "AH" => isDSSeqFinB_eq_true_iff
private theorem zfn {n a b : ℕ} (ha : a < n) (hb : b < n) (h : Nat.beq a b = false) : (⟨a, ha⟩ : Fin n) ≠ ⟨b,
 hb⟩ := fun e => zneq h (congrArg Fin.val e) private theorem zll {a b c : ℕ} (h : a < b) : a < b + c := BE h (CG b c)
private theorem zs1 {a b : ℕ} (h : a < b) : b - 1 - a < b := Ca (CM _ _) (Nat.sub_lt (Ca (Cn a) h) Nat.one_pos)
private theorem zs2 {a b : ℕ} (h : a < b) : b - 1 - (b - 1 - a) = a := Nat.sub_sub_self (Nat.le_pred_of_lt h)
private theorem zs3 {a b : ℕ} (h : a < b) : b - 1 - a + 1 = b - a := by(rw [Nat.sub_right_comm, CH (Cs h)])
private theorem zs4 {a b : ℕ} (h : a < b) : b = a + 1 + (b - 1 - a) := by(rw [CF, CD 1, zs3 h, CZ h.le])
private theorem ztk_lt {α : Type*} {B : List α} {k m : ℕ} (hk : k < m) (hB : k < B.length) : k < (B.take
 m).length := by(rw [BV]; ex Nat.lt_min.mpr ⟨hk, hB⟩) local notation "AI" => map_getElem_finRange_eq local notation
 "C9" => supLocSet
private theorem zdp_lt {α : Type*} {B : List α} {k m : ℕ} (hk : m ≤ k) (hB : k < B.length) : k - m < (B.drop
 m).length := by(rw [BY]; ex Nat.sub_lt_sub_right hk hB) local notation "Ae" => List.mem_cons_of_mem local notation
 "Av" => invAck
private theorem zs_left_ge {n m v : ℕ} (hvn : v < n) : m ≤ n + m - 1 - v := by(rw [CY, CD 1 v, CD n m, D1 hvn m]; ex CG
 _ _) local notation "AJ" => decide_eq_false_iff_not local notation "AK" => List.mem_iff_getElem.mp
private theorem zs_right_lt {n m v : ℕ} (hnv : n ≤ v) (hm : 0 < m) : n + m - 1 - v < m := by(rw [Nat.sub_right_comm];
 ex Ca (D2 (Cy (CD v m ▸ zar hnv m)) 1) (Nat.sub_lt hm Nat.one_pos)) local notation "DC" => Nat.add_sub_cancel_left
private theorem w8_eq1 {n m v : ℕ} (hnv : n ≤ v) : n + m - 1 - v = m - 1 - (v - n) := by(rw [CY, CY, CD 1 v, CD 1 (v -
 n)]; nth_rw 1 [← CZ hnv]; rw [CF n (v - n) 1, Nat.add_sub_add_left]) local notation "AM" => List.take_of_length_le
private theorem w8_eq2 {n m v : ℕ} (hv : v < m) : m - 1 - v + n = n + m - 1 - v := by(rw [CD _ n, CY, CY, D1 (CD 1 v ▸
 hv)]) local notation "AO" => List.length_take_of_le local notation "AP" => Finset.card_biUnion_le
private theorem q9 : ∀ w : List (Fin 2), IsAdjFree w → w = aw (0 : Fin 2) 1 w.length ∨ w = aw (1 : Fin 2) 0 w.length
 | [], _ => Ah rfl | [⟨0, _⟩], _ => Ah rfl | [⟨1, _⟩], _ => Ai rfl | [⟨n + 2, h⟩], _ => Ck h (znle rfl)
 | x :: y :: rest, h => by
  hv c1 := (DB h).1; hv c2 := q9 (y :: rest) (DB h).2
  hv f2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ => match v, hv with
   | 0, _ => Ah rfl | 1, _ => Ai rfl | n + 2, hv => Ck hv (znle rfl)
  rc c2 with h0 | h1 <;> rc f2 x with rfl | rfl <;> rc f2 y with rfl | rfl
  eK rfl c1; eK (Bg h0).1 (zfn (n := 2) (zbt) (zbt) rfl).symm; ex Ai (Ay (1 :: ·) h0); eK rfl c1; eK rfl c1; ex Ah (Ay
   (0 :: ·) h1); eK (Bg h1).1 (zfn (n := 2) (zbt) (zbt) rfl); eK rfl c1
private def y5 {β : Type*} (W : ℕ) : ℕ → List β → LL β
 | 0, _ => [] | _ + 1, [] => [] | k + 1, L => L.take W :: y5 W k (L.drop W)
/-- Width-`W` superblock partition of `L` (`1 ≤ W`). -/
def chunkList {β : Type*} (W : ℕ) (L : List β) : LL β := y5 W L.length L local notation "cL" => chunkList
variable {α : Type*}
private theorem m7 : ∀ (k m : ℕ) (a b : α), k ≤ m → (aw a b m).take k = aw a b k
 | 0, _, _, _, _ => rfl | k + 1, 0, _, _, h => Ck h (CK (CC k))
 | k + 1, m + 1, a, b, h => by(rw [altWord, altWord, List.take_succ_cons, m7 k m b a (Cw h)])
private theorem u9 {a b : α} (hab : a ≠ b) : ∀ k : ℕ, IsAdjFree (aw a b k)
 | 0 => List.isChain_nil | 1 => List.isChain_singleton _
 | k + 2 => List.isChain_cons_cons.mpr ⟨hab, u9 hab.symm (k + 1)⟩
/-- Exact two-symbol Davenport–Schinzel length `λ_s(2) = s + 1` for every order `s : Nat`. -/
theorem dsLambda_two_symbols_eq (s : ℕ) : B1 s 2 = s + 1 := by(apply dsLambda_eq_of_bound_and_witness s 2 (s + 1);
 R(intro w ⟨h1, h2⟩; bn hgt; hv hle : s + 2 ≤ w.length := CQ hgt; rc q9 w h1 with hw | hw; E(ex h2 0 1 (zfn (zbt) (zbt)
 rfl) (by(rw [hw, ← m7 (s + 2) w.length 0 1 hle]; ex List.take_sublist _ _))); E(ex h2 1 0 (zfn (zbt) (zbt) rfl) (by(rw
  [hw, ← m7 (s + 2) w.length 1 0 hle]; ex List.take_sublist _ _)))); R(R(rf ⟨aw (0 : Fin 2) 1 (s + 1), ⟨u9 (zfn (zbt)
  (zbt) rfl) (s + 1), ?_⟩, altWord_length 0 1 (s + 1)⟩; intro a b _ hs; hv hl := hs.length_le; rw [altWord_length,
  altWord_length] at hl; eK hl (CK (Ct (s + 1))))))
/-- Concrete `decide`-checked witnesses over `Fin 3` separating orders `3, 4, 5, 6`. -/
theorem ds_higher_order_decide_witnesses : let w3 : List (Fin 3) := [0, 1, 0, 2, 0, 2, 1, 2]
 let w4 : List (Fin 3) := [0, 1, 0, 1, 2, 1, 2, 0, 2, 0];
 let w5 : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2];
 let w6 : List (Fin 3) := [0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 2, 0]; (isDSSeqFinB 3 3 w3 = true ∧ isDSSeqFinB 3
  2 w3 = false ∧ w3.length = 8) ∧ (isDSSeqFinB 3 4 w4 = true ∧ isDSSeqFinB 3 3 w4 = false ∧ w4.length = 10) ∧
  (isDSSeqFinB 3 5 w5 = true ∧ isDSSeqFinB 3 4 w5 = false ∧ w5.length = 14) ∧ (isDSSeqFinB 3 6 w6 = true ∧ isDSSeqFinB
  3 5 w6 = false ∧ w6.length = 16) := ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
/-- Concrete lower-bound inequalities on `dsLambda s 3` for `s ∈ {3, 4, 5, 6}`. -/
theorem dsLambda_three_symbols_lower_witnesses : 8 ≤ B1 3 3 ∧ 10 ≤ B1 4 3 ∧ 14 ≤ B1 5 3 ∧ 16 ≤ B1 6
 3 := by(hv h := ds_higher_order_decide_witnesses; ex ⟨AL 3 3 _ ((AH 3 3 _).mp h.1.1), AL 4 3 _ ((AH 3 4 _).mp
 h.2.1.1), AL 5 3 _ ((AH 3 5 _).mp h.2.2.1.1), AL 6 3 _ ((AH 3 6 _).mp h.2.2.2.1)⟩)
/-- Unlabeled binary derivation tree topology whose leaves align left-to-right with blocks. -/
inductive BTree where | leaf : BTree | bin (l r : BTree) : BTree
/-- Number of leaves in a binary derivation tree `t`. -/
def BTree.leafCount : BTree → ℕ | .leaf => 1 | .bin l r => l.leafCount + r.leafCount
local notation "DZ" => BTree.leafCount
local macro "rL" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| rw [BTree.leafCount] $(l)?)
local macro "sK" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| so [BTree.leafCount] $(l)?)
private theorem btk {β : Type*} {a b : ℕ} {L : List β} (h : L.length = a + b) : (L.take a).length =
 a := List.length_take_of_le (h ▸ CG _ _)
private theorem bdp {β : Type*} {a b : ℕ} {L : List β} (h : L.length = a + b) : (L.drop a).length = b := by(rw [BY, h,
 DC]) private theorem BTree.lc_pos : ∀ t : BTree, 1 ≤ DZ t | .leaf => le_refl 1 | .bin l _ => zlt l.lc_pos (CG _ _)
/-- Left-right mirror reversal of a binary derivation tree. -/
def BTree.rev : BTree → BTree | .leaf => .leaf | .bin l r => .bin r.rev l.rev
@[simp] private theorem BTree.rev_leafCount : ∀ t : BTree, t.rev.leafCount = DZ t
 | .leaf => rfl | .bin l r => by(rw [BTree.rev, BTree.leafCount, BTree.leafCount, l.rev_leafCount, r.rev_leafCount, CD])
local notation "Da" => BTree.rev_leafCount
@[simp] private theorem BTree.rev_rev : ∀ t : BTree, t.rev.rev = t
 | .leaf => rfl | .bin l r => by(rw [BTree.rev, BTree.rev, l.rev_rev, r.rev_rev])
/-- Block-level and element-level mirror reversal of a blocked sequence `B`. -/
def revBlocks (B : LL α) : LL α := B.reverse.map List.reverse local notation "Db" => revBlocks
private theorem y0 (B : LL α) : C5 (Db B) = C5 B ∧ Db (Db B) = B ∧ Bu (Db B) = B.flatten.reverse ∧ (∀ (k : ℕ) (hk : k <
 C5 B), (Db B)[k]'by(rw [revBlocks, Bm, As]; ex hk) = (B[B.length - 1 - k]'(zs1 hk)).reverse) := by(rf ⟨by(rw
 [revBlocks, Bm, As]), ?_, ?_, fun k hk => by(so [revBlocks, Ba, Ap])⟩; E(unfold revBlocks; rw [← List.map_reverse, DQ,
 A0, show List.reverse ∘ List.reverse = (id : List α → List α) from funext DQ, List.map_id]);
 E(induction B with | nil => rfl | cons b bs ih => E(rw [revBlocks, List.reverse_cons, DJ, List.map_singleton, Az, A4,
 List.flatten_nil, Bk]; rw [revBlocks] at ih; rw [ih, A4, B3])))
private theorem w7 {B : LL α} {l r : ℕ} (h : C5 B = l + r) : (Db B).take r = Db (B.drop l) ∧ (Db B).drop r = Db (B.take
 l) := by(hv c2 : B = B.take l ++ B.drop l := (AY l B).symm; hv c1 : C5 (B.drop l) = r := bdp h; hv h1 : B.reverse.take
 r = (B.drop l).reverse := by((conv_lhs => rw [c2, B3]); rw [List.take_append_of_le_length by(rw [As]; ex c1.symm.le),
 AM by(rw [As]; ex c1.le)]); hv h2 : B.reverse.drop r = (B.take l).reverse := by((conv_lhs => rw [c2, B3]); rw [DN, DL
 by(rw [As]; ex c1.le), Bl, show r - (B.drop l).reverse.length = 0 from by(rw [As, c1, Nat.sub_self]),
 List.drop_zero]); unfold revBlocks; rw [← Bi, ← Bs, h1, h2]; ex ⟨rfl, rfl⟩)
private theorem k9 {B : LL α} {a : α} {i k : ℕ} (hi : i < C5 B) (hik : i < k) (ha : a ∈ B[i]) : a ∈ (Bu (B.take
 k)) := by(hv c1 : i < C5 (B.take k) := ztk_lt hik hi; ex Af ⟨(B.take k)[i]'c1, zgm c1, by(rw [lgt]; ex ha)⟩)
private theorem k7 {B : LL α} {a : α} {i k : ℕ} (hi : i < C5 B) (hki : k ≤ i) (ha : a ∈ B[i]) : a ∈ (Bu (B.drop
 k)) := by(hv c1 : i - k < C5 (B.drop k) := zdp_lt hki hi; rf Af ⟨(B.drop k)[i - k]'c1, zgm c1, ?_⟩; simpa [lgd, CN
 hki] using ha)
private theorem g6 : ∀ G : LLL α, Bu (G.map Bu) = Bu (Bu G) | [] => rfl | g :: gs => by(rw [BT, A4, A4, g6 gs, Az])
private theorem a5 {L₁ L₂ : LL α} (h : L₁.Sublist L₂) : L₁.flatten.Sublist L₂.flatten := by
 induction h with | slnil => ex BK [] | cons a _ ih => ex ih.trans (zsar a _) | cons_cons a _ ih => ex zsa (BK a) ih
private theorem t9 {B : LL α} {k v : ℕ} (c1 : k ≤ C5 B) (hkv : k ≤ v) : Bu (B.take v) = (Bu (B.take k)) ++ Bu ((B.drop
 k).take (v - k)) := by(rw [← Az]; cg1; (conv_lhs => rw [← AY k B]); rw [List.take_append, AO c1, AM (by(rw [AO c1]; ex
 hkv))])
private theorem t8 {B : LL α} {k v : ℕ} (c1 : k ≤ C5 B) (hvk : v < k) : (B.drop (v + 1)).flatten = Bu ((B.take k).drop
 (v + 1)) ++ Bu (B.drop k) := by(rw [← Az]; cg1; (conv_lhs => rw [← AY k B]); rw [DN, AO c1, Nat.sub_eq_zero_of_le hvk,
 List.drop_zero])
private theorem s5 [AddCommMonoid α] (m : ℕ) (f : Fin m → α) : ((Bt m).map f).sum = ∑ q : Fin m, f q := by(hv c1 : (Bt
 m).toFinset = fsu := by(ext q; simp); rw [← c1, DK _ (Au _)])
private theorem a2 {α β : Type*} : ∀ (k : ℕ) (x y : α × β), (aw x y k).map Prod.snd = aw x.2 y.2 k
 | 0, _, _ => rfl | k + 1, x, y => by(sp [altWord, a2 k y x])
/-- First block index `k` in `B` containing symbol `a`, if any. -/
def firstIdxOf [C4 α] (a : α) : LL α → Option ℕ
 | [] => none | b :: bs => if a ∈ b then some 0 else (firstIdxOf a bs).map (· + 1) local notation "Dc" => firstIdxOf
/-- Last block index `k` in `B` containing symbol `a`, if any. -/
def lastIdxOf [C4 α] (a : α) : LL α → Option ℕ
 | [] => none | b :: bs => match lastIdxOf a bs with | some k => some (k + 1) | none => if a ∈ b then some 0 else none
local notation "Dd" => lastIdxOf
private theorem u4 [C4 α] (a : α) : ∀ bs : LL α, Dd a bs = none → a ∉ (Bu bs)
 | [], _ => bS
 | b :: bs, h => by
  so [lastIdxOf] at h; cases h1 : Dd a bs with | some k => E(sp [h1] at h) | none => E(so [h1, ite_eq_right_iff,
   reduceCtorEq, imp_false] at h; ex fun hm => (B8 hm).elim h (u4 a bs h1))
private theorem x0 [C4 α] (a : α) : ∀ (B : LL α) (k : ℕ), Dc a B = some k ↔ ∃ hk : k < (C5 B), a ∈ B[k] ∧ a ∉ (Bu
 (B.take k))
 | [], _ => by(sp [firstIdxOf])
 | b :: bs, k => by(so [firstIdxOf]; bc c1 : a ∈ b; E(sor [c1, Option.some.injEq]; rf ⟨by(rintro rfl; ex ⟨bS, c1, bS⟩),
 fun ⟨_, _, hnot⟩ => ?_⟩;
 cases k with | zero => rfl | succ _ => ex Ck by(rw [List.take_succ_cons, A4]; ex zmal _ c1) hnot); E(sor [c1,
 Option.map_eq_some_iff]; cn; E(rintro ⟨k', hk', rfl⟩; ob ⟨c2, ha, hnot⟩ := (x0 a bs k').mp hk'; ex ⟨Cv c2, ha, fun
  h => by(rw [List.take_succ_cons, A4, Bp] at h; ex h.elim c1 hnot)⟩); E(rintro ⟨hk, ha, hnot⟩;
 cases k with | zero => eK ha c1 | succ k' => E(ex ⟨k', (x0 a bs k').mpr ⟨Cx hk, ha, fun h => hnot by(rw
 [List.take_succ_cons, A4]; ex zmar _ h)⟩, rfl⟩))))
private theorem x1 [C4 α] (a : α) : ∀ (B : LL α) (k : ℕ), Dd a B = some k ↔ ∃ hk : k < (C5 B), a ∈ B[k] ∧ a ∉ (Bu
 (B.drop (k + 1)))
 | [], _ => by(sp [lastIdxOf])
 | b :: bs, k => by
  so [lastIdxOf]; cases htl : Dd a bs with
  | some k' =>
   so [Option.some.injEq]; ob ⟨c4, ha, c2⟩ := (x1 a bs k').mp htl; cn; E(rintro rfl; ex ⟨Cv c4, ha, by(simpa using c2)⟩)
   · rintro ⟨hk, ha_k, hnot_k⟩; cases k with
     | zero => ex Ck (Af ⟨bs[k'], zgm c4, ha⟩) by(smu hnot_k)
     | succ k₀ => E(ex Ay (· + 1) (DY (htl.symm.trans ((x1 a bs k₀).mpr ⟨Cx hk, ha_k, by(simpa using hnot_k)⟩))))
  | none => E(hv c3 := u4 a bs htl; bc c1 : a ∈ b; E(sor [c1, Option.some.injEq]; rf ⟨by(rintro rfl; ex ⟨bS, c1, by(smu
  c3)⟩), fun ⟨hk, ha_k, _⟩ => ?_⟩; cases k with | zero => rfl | succ k₀ => eK (Af ⟨bs[k₀]'(Cx hk), zgm _, ha_k⟩) c3);
  E(sor [c1, reduceCtorEq, false_iff, not_exists, not_and]; intro hk ha_k _;
  cases k with | zero => ex c1 ha_k | succ k₀ => ex c3 (Af ⟨bs[k₀]'(Cx hk), zgm _, ha_k⟩)))
private theorem x6 [C4 α] (a : α) (B : LL α) : (∃ k, Dc a B = some k) ↔ a ∈ (Bu B) := by
 rf ⟨fun ⟨k, hk⟩ => let ⟨hlt, ha, _⟩ := (x0 a B k).mp hk; Af ⟨B[k], zgm hlt, ha⟩, fun hin => ?_⟩
 induction B with | nil => simp at hin | cons b bs ih => E(rw [A4, Bp] at hin; bc c1 : a ∈ b; ex ⟨0, by(sp [firstIdxOf,
 c1])⟩; E(ob ⟨k, hk⟩ := ih (hin.resolve_left c1); ex ⟨k + 1, by(sp [firstIdxOf, c1, hk])⟩))
private theorem x3 [C4 α] (a : α) (B : LL α) : (∃ k, Dd a B = some k) ↔ a ∈ (Bu B) := by(rf ⟨fun ⟨k, hk⟩ =>
 let ⟨hlt, ha, _⟩ := (x1 a B k).mp hk; Af ⟨B[k], zgm hlt, ha⟩, fun hin => ?_⟩;
 cases h : Dd a B with | some k => ex ⟨k, rfl⟩ | none => eK hin (u4 a B h))
private theorem lIo_none [C4 α] {a : α} {B : LL α} (h : a ∉ (Bu B)) : Dd a B = none :=
 by(cases h0 : Dd a B with | none => rfl | some k => eK ((x3 a B).mp ⟨k, h0⟩) h)
private theorem r7 [C4 α] (a : α) (B : LL α) : Dc a (Db B) = (Dd a B).map (C5 B - 1 - ·) ∧ Dd a (Db B) = (Dc a B).map
 (C5 B - 1 - ·) := by
 hv hr := y0 B; hv hp : ∀ (k : ℕ) (hk : k < C5 B), (a ∈ (Db B)[B.length - 1 - k]'by(rw [hr.1]; ex zs1 hk) ↔ a ∈ B[k]) ∧
  (a ∈ (Bu ((Db B).take (C5 B - 1 - k))) ↔ a ∈ (Bu (B.drop (k + 1)))) ∧ (a ∈ ((Db B).drop (C5 B - 1 - k + 1)).flatten ↔
  a ∈ (Bu (B.take k))) := fun k hk => by(hv s1 := w7 (B := B) (l := k + 1) (r := C5 B - 1 - k) (zs4 hk); hv s2 := w7
  (B := B) (l := k) (r := C5 B - k) (CZ hk.le).symm; rf ⟨?_, by(rw [s1.1, (y0 _).2.2.1, Bh]), by(rw [zs3 hk, s2.2, (y0
  _).2.2.1, Bh])⟩; rw [hr.2.2.2 (C5 B - 1 - k) (zs1 hk), Bh]; so [zs2 hk]); cn
 · cases hl : Dd a B with
   | none => cases hf : Dc a (Db B) with | none => rfl | some j => E(eK (List.mem_reverse.mp (hr.2.2.1 ▸ (x6 a _).mp ⟨j,
    hf⟩)) (u4 a B hl))
   | some k => E(ob ⟨hk, ha, hn⟩ := (x1 a B k).mp hl; so [Option.map_some, x0]; ex ⟨by(rw [hr.1]; ex zs1 hk), (hp k
    hk).1.mpr ha, fun h => hn ((hp k hk).2.1.mp h)⟩)
 · cases hf : Dc a B with
   | none => cases hl : Dd a (Db B) with | none => rfl | some j =>
    ob ⟨k, hk⟩ := (x6 a B).mpr (List.mem_reverse.mp (hr.2.2.1 ▸ (x3 a _).mp ⟨j, hl⟩)); rw [hf] at hk; cases hk
   | some k => E(ob ⟨hk, ha, hn⟩ := (x0 a B k).mp hf; so [Option.map_some, x1]; ex ⟨by(rw [hr.1]; ex zs1 hk), (hp k
    hk).1.mpr ha, fun h => hn ((hp k hk).2.2.mp h)⟩)
private theorem g0 [C4 α] (a : α) : ∀ {B₁ B₂ : LL α}, B₁.length = B₂.length → (∀ (k : ℕ) (h₁ : k < B₁.length) (h₂ : k <
 B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) → Dc a B₁ = Dc a B₂ ∧ Dd a B₁ = Dd a B₂
 | [], [], _, _ => ⟨rfl, rfl⟩ | _ :: _, [], h, _ => by(simp at h)| [], _ :: _, h, _ => by(simp at h)
 | b₁ :: bs₁, b₂ :: bs₂, h, hm => by(hv h0 : a ∈ b₁ ↔ a ∈ b₂ := hm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _); hv ht :=
  g0 a (Nat.succ.inj h) (fun k h₁ h₂ => hm (k + 1) (Cv h₁) (Cv h₂)); so [firstIdxOf, lastIdxOf, h0, ht.1, ht.2,
   and_self])
/-- Left-wing dove feathers of `a` inside subtree `t` on block slice `B`. -/
def leftWingFeathers [C4 α] (a : α) : BTree → LL α → List ℕ
 | .leaf, _ => []
 | .bin l r, B => (let L := B.take (DZ l); let R := B.drop (DZ l); if a ∈ (Bu L) then leftWingFeathers a l L ++
  (match lastIdxOf a R with | some k => [l.leafCount + k] | none => []) else (leftWingFeathers a r R).map (· + DZ l))
/-- Right-wing hawk feathers of `a` inside subtree `t` on block slice `B`. -/
def rightWingFeathers [C4 α] (a : α) : BTree → LL α → List ℕ
 | .leaf, _ => []
 | .bin l r, B => (let L := B.take (DZ l); let R := B.drop (DZ l); if a ∈ (Bu R) then
  (match firstIdxOf a L with | some k => [k] | none => []) ++ (rightWingFeathers a r R).map (· + DZ l) else
  rightWingFeathers a l L)
/-- Dove feathers of `a` in binary derivation tree `t` on block list `B`. -/
def treeDoveFeathers [C4 α] (a : α) : BTree → LL α → List ℕ
 | .leaf, _ => []
 | .bin l r, B => (let L := B.take (DZ l); let R := B.drop (DZ l);
 if a ∈ (Bu L) ∧ a ∈ (Bu R) then leftWingFeathers a l L else if a ∈ (Bu L) then treeDoveFeathers a l L else
  (treeDoveFeathers a r R).map (· + DZ l))
/-- Hawk feathers of `a` in binary derivation tree `t` on block list `B`. -/
def treeHawkFeathers [C4 α] (a : α) : BTree → LL α → List ℕ
 | .leaf, _ => []
 | .bin l r, B => (let L := B.take (DZ l); let R := B.drop (DZ l);
 if a ∈ (Bu L) ∧ a ∈ (Bu R) then (rightWingFeathers a r R).map (· + DZ l) else if a ∈ (Bu L) then treeHawkFeathers a l
  L else (treeHawkFeathers a r R).map (· + DZ l))
private theorem v7 [C4 α] (a : α) : ∀ (u : BTree) (C : LL α), a ∉ (Bu C) → treeDoveFeathers a u C = [] ∧
 treeHawkFeathers a u C = []
 | .leaf, _, _ => ⟨rfl, rfl⟩
 | .bin l r, C, hC => by(hv h1 : a ∉ (Bu (C.take (DZ l))) := fun h => hC by(rw [← AY (DZ l) C, Az]; ex zmal _ h); hv h2
  : a ∉ (Bu (C.drop (DZ l))) := fun h => hC by(rw [← AY (DZ l) C, Az]; ex zmar _ h); sp [treeDoveFeathers,
   treeHawkFeathers, h1, (v7 a r _ h2).1, (v7 a r _ h2).2])
private theorem m2 [C4 α] (a : α) : ∀ (t : BTree) (B : LL α), C5 B = DZ t → (∀ k ∈ leftWingFeathers a t B, k < DZ t) ∧
 (∀ k ∈ rightWingFeathers a t B, k < DZ t) ∧ (∀ k ∈ treeDoveFeathers a t B, k < DZ t) ∧ (∀ k ∈ treeHawkFeathers a t B,
 k < DZ t)
 | .leaf, _, _ => by(sp [leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers])
 | .bin l r, B, h => by(sK at h; hv iL := m2 a l (B.take (DZ l)) (btk h); hv iR := m2 a r (B.drop (DZ l)) (bdp h);
  rf ⟨?_, ?_, ?_, ?_⟩; E(it k hk; so [leftWingFeathers] at hk; split_ifs at hk; E(rc B8 hk with h1 | h2; E(rL; ex BE
  (iL.1 k h1) (CG _ _)); E(cases hl : Dd a (B.drop (DZ l)); sp [hl] at h2; sp [hl] at h2; ob ⟨hj, _, _⟩ := (x1 a _ _).mp
  hl; rw [bdp h] at hj; rL; ex h2 ▸ CR hj (DZ l))); E(rc Bj hk with ⟨j, hj, rfl⟩; rL; ex CD j _ ▸ CR (iR.1 j hj) _));
  E(it k hk; so [rightWingFeathers] at hk; split_ifs at hk; E(rc B8 hk with h1 | h2; E(cases hf : Dc a (B.take (DZ l));
  sp [hf] at h1; sp [hf] at h1; ob ⟨hj, _, _⟩ := (x0 a _ _).mp hf; rw [btk h] at hj; rL; ex h1 ▸ BE hj (CG _ _)); E(rc
  Bj h2 with ⟨j, hj, rfl⟩; rL; ex CD j _ ▸ CR (iR.2.1 j hj) _)); E(rL; ex BE (iL.2.1 k hk) (CG _ _))); E(it k hk; so
  [treeDoveFeathers] at hk; split_ifs at hk; E(rL; ex BE (iL.1 k hk) (CG _ _)); E(rL; ex BE (iL.2.2.1 k hk) (CG _ _));
  E(rc Bj hk with ⟨j, hj, rfl⟩; rL; ex CD j _ ▸ CR (iR.2.2.1 j hj) _)); E(it k hk; so [treeHawkFeathers] at hk;
  split_ifs at hk; E(rc Bj hk with ⟨j, hj, rfl⟩; rL; ex CD j _ ▸ CR (iR.2.1 j hj) _); E(rL; ex BE (iL.2.2.2 k hk) (CG _
  _)); E(rc Bj hk with ⟨j, hj, rfl⟩; rL; ex CD j _ ▸ CR (iR.2.2.2 j hj) _)))
private theorem w8 {L₁ L₂ : List ℕ} {n m v : ℕ} (h1 : ∀ x ∈ L₁, x < m) (h2 : ∀ x ∈ L₂, x < m) (c2 : ∀ w < m, m - 1 - w
 ∈ L₁ ↔ w ∈ L₂) (hv : v < n + m) : (n + m - 1 - v ∈ L₁ ↔ v ∈ L₂.map (· + n)) ∧ (n + m - 1 - v ∈ L₁.map (· + n) ↔ v ∈
 L₂) := by(so [List.mem_map]; cn; R(bc c1 : v < n; E(ex ⟨fun h => Ck (zs_left_ge c1) (CK (h1 _ h)), fun ⟨x, _, h⟩ => Ck
 (Ca (CE n x) (h ▸ c1)) (D3 n)⟩); E(hv hnv : n ≤ v := CP c1; hv hvm : v - n < m := Ci hnv (CD n m ▸ hv); rw [w8_eq1
 hnv, c2 (v - n) hvm]; ex ⟨fun h => ⟨v - n, h, CH hnv⟩, fun ⟨x, hx, he⟩ => by(rw [← he, B6]; ex hx)⟩)); R(bc c1 : v <
 m; E(ex ⟨fun ⟨x, hx, he⟩ => (c2 v c1).mp (by(rw [← Cf (he.trans (w8_eq2 c1).symm)]; ex hx)), fun h => ⟨m - 1 - v, (c2
 v c1).mpr h, w8_eq2 c1⟩⟩); E(hv hmv : m ≤ v := CP c1; hv hn : 0 < n := Cd fun hn0 => Ck (Ca hmv (by(rw [hn0, Cl]
 at hv; ex hv))) (D3 m); ex ⟨fun ⟨x, _, he⟩ => Ck (Ca (CE n x) (he ▸ CD n m ▸ zs_right_lt hmv hn)) (D3 n), fun h => Ck
 (h2 v h) c1⟩)))
private theorem y1 [C4 α] (a : α) : ∀ (t : BTree) (B : LL α), C5 B = DZ t → (C5 (leftWingFeathers a t.rev (Db B)) = C5
 (rightWingFeathers a t B) ∧ (∀ v < DZ t, (DZ t - 1 - v) ∈ leftWingFeathers a t.rev (Db B) ↔ v ∈ rightWingFeathers a t
 B)) ∧ (C5 (treeDoveFeathers a t.rev (Db B)) = C5 (treeHawkFeathers a t B) ∧ (∀ v < DZ t, (DZ t - 1 - v) ∈
 treeDoveFeathers a t.rev (Db B) ↔ v ∈ treeHawkFeathers a t B))
 | .leaf, _, _ => by(sp [BTree.rev, leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers])
 | .bin l r, B, h => by
  sK at h; hv c4 := w7 (B := B) (l := DZ l) (r := DZ r) h; hv hL : C5 (B.take (DZ l)) = DZ l := btk h; hv hR : C5
   (B.drop (DZ l)) = DZ r := bdp h; hv iL := y1 a l (B.take (DZ l)) hL; hv iR := y1 a r (B.drop (DZ l)) hR; hv mL : a ∈
   (Bu (Db (B.take (DZ l)))) ↔ a ∈ (Bu (B.take (DZ l))) := by(rw [(y0 (B.take (DZ l))).2.2.1, Bh]); hv mR : a ∈ (Bu (Db
   (B.drop (DZ l)))) ↔ a ∈ (Bu (B.drop (DZ l))) := by(rw [(y0 (B.drop (DZ l))).2.2.1, Bh]); hv c8 := (r7 a (B.take (DZ
   l))).2; rw [hL] at c8; hv c3 := m2 a l.rev (Db (B.take (DZ l))) (by(rw [(y0 _).1, hL, Da])); hv c1 := m2 a r.rev (Db
   (B.drop (DZ l))) (by(rw [(y0 _).1, hR, Da])); hv c7 := m2 a l (B.take (DZ l)) hL; hv c6 := m2 a r (B.drop (DZ l))
   hR; so [Da] at c3 c1; cn
  · so [BTree.rev, leftWingFeathers, rightWingFeathers, Da, c4.1, c4.2, mR, c8]; bc c2 : a ∈ (Bu (B.drop (DZ l)));
    E(sor [c2]; rf ⟨by(sp [iR.1.1]; cases Dc a (B.take (DZ l)) <;> sp [CD]), fun v hv => ?_⟩; so [BTree.leafCount,
     Bp] at hv ⊢; hv hm := (w8 c1.1 c6.2.1 iR.1.2 hv).1; bc hvL : v < DZ l; E(hv n1 : DZ l + DZ r - 1 - v ∉
      leftWingFeathers a r.rev (Db (B.drop (DZ l))) := fun hh => Ck (zs_left_ge hvL) (CK (c1.1 _ hh)); hv n2 : v ∉
      (rightWingFeathers a r (B.drop (DZ l))).map
     (· + DZ l) := fun hh => by(rc Bj hh with ⟨j, _, hj⟩; eK hvL (Nat.not_lt_of_ge (hj ▸ CE _ _))); so [n1, n2,
     false_or, or_false];
     cases hf : Dc a (B.take (DZ l)) with | none => simp | some k => E(ob ⟨hk, _, _⟩ := (x0 a _ k).mp hf; rw [hL] at hk;
      so [Option.map_some, List.mem_singleton, CD (DZ l) (DZ r), ← w8_eq2 hvL, CD _ (DZ r)]; ex ⟨fun h =>
       Nat.add_left_cancel h |> congrArg (DZ l - 1 - ·) |> fun h' => by(rw [zs2 hvL, zs2 hk] at h'; ex h'), fun h =>
       by(rw [h])⟩)); E(R(hv hvl : DZ l ≤ v := CP hvL; hv n1 : DZ l + DZ r - 1 - v ∉
      (match (Dc a (B.take (DZ l))).map (DZ l - 1 - ·) with | some k => [r.leafCount + k] | none => []) := by(cases Dc a
      (B.take (DZ l)) <;> simp; ex DM (BE (zs_right_lt hvl r.lc_pos) (CG _ _))); hv n2 : v ∉
      (match Dc a (B.take (DZ l)) with | some k => [k] | none => []) := fun h => by(cases hf : Dc a (B.take (DZ l));
      sp [hf] at h; sp [hf] at h; sb h; ob ⟨hk, _, _⟩ := (x0 a _ v).mp hf; rw [hL] at hk; ex CK hk hvl); so [n1, n2,
       or_false, false_or]; ex hm))); E(sor [c2, Bm, iL.1.1, true_and]; ex fun v hv => by(sK at hv ⊢; rw [CD] at hv ⊢;
      ex (w8 c3.1 c7.2.1 iL.1.2 hv).2))
  · so [BTree.rev, treeDoveFeathers, treeHawkFeathers, Da, c4.1, c4.2, mL, mR]; bc c5 : a ∈ (Bu (B.take (DZ l))) <;>
     bc c2 : a ∈ (Bu (B.drop (DZ l)))
    · E(sor [c5, c2, and_self, Bm, iR.1.1, true_and]; ex fun v hv => (w8 c1.1 c6.2.1 iR.1.2 hv).1)
    · E(sor [c5, c2, and_false, false_and, Bm, iL.2.1, true_and]; ex fun v hv => by(sK at hv ⊢; rw [CD] at hv ⊢; ex (w8
       c3.2.2.1 c7.2.2.2 iL.2.2 hv).2))
    · E(sor [c5, c2, and_false, false_and, Bm, iR.2.1, true_and]; ex fun v hv => (w8 c1.2.2.1 c6.2.2.2 iR.2.2 hv).1)
    · sor [c5, c2, and_false, (v7 a l.rev _ by(rwa [mL])).1, (v7 a r _ c2).2, List.map_nil, List.length_nil,
       List.not_mem_nil, true_and, implies_true]
private theorem a4 (a : α) {B₁ B₂ : LL α} (h : B₁.length = B₂.length) (hm : ∀ (k : ℕ) (h₁ : k < B₁.length) (h₂ : k <
 B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) : a ∈ B₁.flatten ↔ a ∈ B₂.flatten := by(cn <;> intro hi <;> rc A6 hi with ⟨b, hb,
 c1⟩ <;> ob ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; ex Af ⟨B₂[k]'(h ▸ hk), zgm _, (hm k hk (h ▸ hk)).mp c1⟩; ex Af
  ⟨B₁[k]'(h.symm ▸ hk), zgm _, (hm k (h.symm ▸ hk) hk).mpr c1⟩)
private theorem v5 [C4 α] (a : α) : ∀ (t : BTree) {B₁ B₂ : LL α}, B₁.length = DZ t → B₂.length = DZ t → (∀ (k : ℕ) (h₁
 : k < B₁.length) (h₂ : k < B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) → leftWingFeathers a t B₁ = leftWingFeathers a t B₂ ∧
 rightWingFeathers a t B₁ = rightWingFeathers a t B₂ ∧ treeDoveFeathers a t B₁ = treeDoveFeathers a t B₂ ∧
 treeHawkFeathers a t B₁ = treeHawkFeathers a t B₂
 | .leaf, _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
 | .bin l r, B₁, B₂, h1, h2, hm => by(sK at h1 h2; hv c6 : C5 (B₁.take (DZ l)) = DZ l := btk h1; hv c5 : C5 (B₂.take (DZ
  l)) = DZ l := btk h2; hv c4 : C5 (B₁.drop (DZ l)) = DZ r := bdp h1; hv c3 : C5 (B₂.drop (DZ l)) = DZ r := bdp h2;
   hv c2 : ∀ k (hk1 : k < C5 (B₁.take (DZ l))) (hk2 : k < C5 (B₂.take (DZ l))), a ∈ (B₁.take (DZ l))[k] ↔ a ∈ (B₂.take
   (DZ l))[k] := fun k hk1 hk2 => by(so [lgt]; ex hm k (h1 ▸ zll (c6 ▸ hk1)) (h2 ▸ zll (c5 ▸ hk2))); hv c1 : ∀ k (hk1 :
   k < C5 (B₁.drop (DZ l))) (hk2 : k < C5 (B₂.drop (DZ l))), a ∈ (B₁.drop (DZ l))[k] ↔ a ∈ (B₂.drop (DZ l))[k] := fun k
   hk1 hk2 => by(so [lgd]; ex hm (DZ l + k) (h1 ▸ CR (c4 ▸ hk1) _) (h2 ▸ CR (c3 ▸ hk2) _)); hv iL := v5 a l c6 c5 c2;
   hv iR := v5 a r c4 c3 c1; so [leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers, a4 a
   (c6.trans c5.symm) c2, a4 a (c4.trans c3.symm) c1, (g0 a (c6.trans c5.symm) c2).1, (g0 a (c4.trans c3.symm) c1).2,
   iL.1, iL.2.1, iL.2.2.1, iL.2.2.2, iR.1, iR.2.1, iR.2.2.1, iR.2.2.2, and_self])
private theorem f8 [C4 α] (a : α) : ∀ (t : BTree) (B : LL α), C5 (leftWingFeathers a t B) ≤ (treeDoveFeathers a t
 B).length + 1
 | .leaf, _ => by(sp [leftWingFeathers, treeDoveFeathers])
 | .bin l r, B => by(so [leftWingFeathers, treeDoveFeathers]; bc hL : a ∈ (Bu (B.take (DZ l))); E(bc hR : a ∈ (Bu
  (B.drop (DZ l))); E(sor [hL, hR, and_self, B9]; cases Dd a (B.drop (DZ l)) <;> simp); E(R(hv hn := lIo_none hR; sor
  [hL, hR, and_false, hn, Bk]; ex f8 a l _))); E(sor [hL, false_and, Bm]; ex f8 a r _))
private theorem a6 [C4 α] (a : α) (t : BTree) (B : LL α) (h : C5 B = DZ t) : (C5 (rightWingFeathers a t B)) ≤ C5
 (treeHawkFeathers a t B) + 1 := by(rw [← (y1 a t B h).1.1, ← (y1 a t B h).2.1]; ex f8 a t.rev (Db B))
private theorem k0 [C4 α] (a : α) : ∀ (t : BTree) (B : LL α), C5 B = DZ t → (C5 (leftWingFeathers a t B)) ≤ C5
 (B.filter (fun b => decide (a ∈ b))) - 1
 | .leaf, _, _ => by(sp [leftWingFeathers])
 | .bin l r, B, h => by
  sK at h; hv hsp : C5 (B.filter (fun b => decide (a ∈ b))) = C5 ((B.take (DZ l)).filter (fun b => decide (a ∈ b))) +
   C5 ((B.drop (DZ l)).filter (fun b => decide (a ∈ b))) := by((conv_lhs => rw [← AY (DZ l) B, List.filter_append,
   B9])); hv iL := k0 a l (B.take (DZ l)) (btk h); hv iR := k0 a r (B.drop (DZ l)) (bdp h); hv hp : ∀ C : LL α, a ∈ (Bu
   C) → 1 ≤ C5
   (C.filter (fun b => decide (a ∈ b))) := fun C hC => by(rc A6 hC with ⟨b, hb, c1⟩; ex zlp (List.ne_nil_of_mem
   (List.mem_filter.mpr ⟨hb, BZ c1⟩))); so [leftWingFeathers]; bc hL : a ∈ (Bu (B.take (DZ l)))
  · have := hp _ hL; cases hl : Dd a (B.drop (DZ l)) with
    | none => E(sor [hL, Bk]; rw [hsp]; ex zlt iL (D2 (CG _ _) 1))
    | some k => E(hv hk := hp _ ((x3 a _).mp ⟨k, hl⟩); sor [hL, B9, DR, hsp]; ex CI (CB (zlt (zar iL 1) (CH this).le)
     hk))
  · sor [hL, Bm]; rw [hsp]; ex zlt iR (D2 (CE _ _) 1)
private theorem a8 [C4 α] (a : α) (t : BTree) (B : LL α) (h : C5 B = DZ t) : (C5 (rightWingFeathers a t B)) ≤ C5
 (B.filter (fun b => decide (a ∈ b))) - 1 := by(rw [← (y1 a t B h).1.1]; hv h1 := k0 a t.rev (Db B) (by(rw [(y0 B).1,
 h, Da])); hv hf : C5 ((Db B).filter (fun b => decide (a ∈ b))) = (C5 (B.filter (fun b => decide (a ∈
 b)))) := by(unfold revBlocks; rw [List.filter_map, Bm]; rw [show ((fun b : List α => decide (a ∈ b)) ∘ List.reverse) =
 (fun b => decide (a ∈ b)) from funext fun _ => bS, List.filter_reverse, As]); rwa [hf] at h1)
private theorem f9 [C4 α] (a : α) : ∀ {B : LL α}, Br B → (B.filter (fun b => decide (a ∈ b))).length = B.flatten.count a
 | [], _ => rfl
 | b :: bs, hB => by(hv c2 := f9 a (fun c hc => hB c (Ae b hc)); so [BQ, A4, BM]; bc c1 : a ∈ b; R(hv h1 : b.count a =
  1 := by(rw [List.Nodup.count (hB b B7)]; sp [c1]); sor [c1, decide_true, BX, h1, c2, CD]); R(sp [c1, AS c1, c2]))
private theorem y7 [C4 α] (a : α) : ∀ (t : BTree) (B : LL α) (v : ℕ) (hv : v < (C5 B)), C5 B = DZ t → a ∈ B[v] → a ∈
 (Bu (B.take v)) → v ∉ leftWingFeathers a t B → a ∈ (Bu (B.drop (v + 1)))
 | .leaf, _, v, hv, h, _, hp, _ => by(rL at h; have : v = 0 := Ch (h ▸ hv); sb this; simp at hp)
 | .bin l r, B, v, hv, h, hav, hp, hnf => by(sK at h; bc c3 : v < DZ l; R(R(hv c2 := k9 hv c3 hav; hv hd := y7 a l
  (B.take (DZ l)) v (ztk_lt c3 hv) (btk h) by(rw [lgt]; ex hav) by(rwa [List.take_take, Nat.min_eq_left c3.le]) (fun
   hh => hnf by(sp [leftWingFeathers, c2, hh])); rw [t8 (h ▸ CG _ _) c3]; ex zmal _ hd)); R(hv hvl : DZ l ≤ v := CP c3;
  let v' := v - DZ l; hv hv' : v' < C5 (B.drop (DZ l)) := zdp_lt hvl hv; hv hav' : a ∈ (B.drop (DZ l))[v'] := by(rw
   [lgd]; simpa [v', CN hvl] using hav); hv c4 : (B.drop (DZ l)).drop (v' + 1) = B.drop (v + 1) := by(rw
   [List.drop_drop, CD v' 1, ← CF, Ce (DZ l) 1 v', CN hvl]); bc c2 : a ∈ (Bu (B.take (DZ l))); E(ob ⟨k, hk⟩ := (x3 a
   _).mpr (Af ⟨_, zgm hv', hav'⟩); ob ⟨c5, c6, c1⟩ := (x1 a _ k).mp hk; hv hne : v' ≠ k := fun he => hnf by(sp
   [leftWingFeathers, c2, hk]; ex Ai (by(rw [← he]; ex (CN hvl).symm))); hv hlt : v' < k := CJ (D5 (DO fun hge => c1
   (k7 hv' hge hav'))) hne; rw [← c4]; ex k7 c5 hlt c6); E(rw [t9 (h ▸ CG _ _) hvl, Bp] at hp; rw [← c4]; ex y7 a r
   (B.drop (DZ l)) v' hv' (bdp h) hav' (hp.resolve_left c2) fun hh => hnf by(sp [leftWingFeathers, c2]; ex ⟨v', hh,
   by(rw [CD, CN hvl])⟩))))
private theorem k5 [C4 α] (a : α) (t : BTree) (B : LL α) (v : ℕ) (hv : v < C5 B) (h : C5 B = DZ t) (c2 : a ∈ B[v]) (hd
 : a ∈ (Bu (B.drop (v + 1)))) (c1 : v ∉ rightWingFeathers a t B) : a ∈ (B.take v).flatten := by(hv hr := y0 B; hv hvB :
 v < DZ t := h ▸ hv; let v' := DZ t - 1 - v; hv hv' : v' < C5 (Db B) := by(rw [hr.1, h]; ex zs1 hvB); hv s1 := w7
 (B := B) (l := v + 1) (r := v') (h ▸ zs4 hvB); hv s2 := w7 (B := B) (l := v) (r := v' + 1) (h ▸ by(rw [zs3 hvB, CZ
 hvB.le])); hv hav' : a ∈ (Db B)[v']'hv' := by(rw [hr.2.2.2 v' (h ▸ zs1 hvB), Bh]; simpa [v', h, zs2 hvB] using c2);
 hv ho := y7 a t.rev (Db B) v' hv' by(rw [hr.1, h, Da]) hav' by(rw [s1.1, (y0 _).2.2.1, Bh]; ex hd) (fun hh => c1 ((y1
 a t B h).1.2 v hvB |>.mp hh)); rwa [s2.2, (y0 _).2.2.1, Bh] at ho)
private theorem q4 {a b : α} (hab : a ≠ b) : ∀ L : List α, a ∈ L → b ∈ L → [a, b].Sublist L ∨ [b, a].Sublist L
 | [], ha, _ => by(simp at ha)
 | x :: xs, ha, hb => by(rc A3 ha with rfl | hax <;> rc A3 hb with h | hbx; eK h.symm hab; ex Ah (AQ a (zss.mpr hbx));
  E(sb h; ex Ai (AQ b (zss.mpr hax))); ex (q4 hab xs hax hbx).imp (DF x) (DF x))
/-- Nesting predicate for `a, b` around prefix `P` and suffix `S`. -/
def AreNested (a b : α) (P S : List α) : Prop := ([a, b].Sublist P ∧ [b, a].Sublist S) ∨ ([b, a].Sublist P ∧ [a,
 b].Sublist S)
private theorem AreNested.mono {a b : α} {P₁ P₂ S₁ S₂ : List α} (h : AreNested a b P₁ S₁) (hP : P₁.Sublist P₂) (hS :
 S₁.Sublist S₂) : AreNested a b P₂ S₂ := h.imp (fun ⟨h1, h2⟩ => ⟨h1.trans hP, h2.trans hS⟩) (fun ⟨h1, h2⟩ => ⟨h1.trans
 hP, h2.trans hS⟩)
private theorem AreNested.symm {a b : α} {P S : List α} (h : AreNested a b P S) : AreNested b a P S := Or.symm h
private theorem AreNested.of_reverse {a b : α} {P S : List α} (h : AreNested a b S.reverse P.reverse) : AreNested a b P
 S := by(hv hr : ∀ (x y : α) (L : List α), [x, y].Sublist L.reverse → [y, x].Sublist L := fun _ _ _ hs => by(smu
 List.reverse_sublist.mpr hs); ex h.imp (fun ⟨h1, h2⟩ => ⟨hr b a P h2, hr a b S h1⟩) (fun ⟨h1, h2⟩ => ⟨hr a b P h2, hr
 b a S h1⟩))
private theorem k3 {l r : BTree} {B : LL α} {v : ℕ} (hv : v < C5 B) (h : C5 B = (DZ l) + DZ r) : C5 (B.take (DZ l)) =
 DZ l ∧ C5 (B.drop (DZ l)) = DZ r ∧ (∀ c1 : v < DZ l, (B.take (DZ l)).take v = B.take v ∧ Bu (B.drop (v + 1)) =
 ((B.take (DZ l)).drop (v + 1)).flatten ++ Bu (B.drop (DZ l)) ∧ ∀ x ∈ B[v], x ∈ (B.take (DZ l))[v]'(ztk_lt c1 hv) ∧ x ∈
 (B.take (DZ l)).flatten) ∧ (∀ c2 : DZ l ≤ v, v - DZ l < C5 (B.drop (DZ l)) ∧ Bu (B.take v) = (Bu (B.take (DZ l))) ++
 Bu ((B.drop (DZ l)).take (v - DZ l)) ∧ (B.drop (DZ l)).drop (v - (DZ l) + 1) = B.drop (v + 1) ∧ ∀ x ∈ B[v], x ∈
 (B.drop (DZ l))[v - DZ l]'(zdp_lt c2 hv) ∧ x ∈ (B.drop (DZ l)).flatten) := ⟨btk h, bdp h, fun c1 => ⟨by(rw
 [List.take_take, Nat.min_eq_left c1.le]), t8 (h ▸ CG _ _) c1, fun x hx => ⟨by(rw [lgt]; ex hx), k9 hv c1 hx⟩⟩, fun
 c2 => ⟨zdp_lt c2 hv, t9 (h ▸ CG _ _) c2, by(rw [List.drop_drop, CD (v - DZ l) 1, ← CF, Ce (DZ l) 1 (v - DZ l), CN
 c2]), fun x hx => ⟨by(simpa [lgd, CN c2] using hx), k7 hv c2 hx⟩⟩⟩
private theorem v6 [C4 α] {a b : α} (c5 : a ≠ b) : ∀ (t : BTree) (B : LL α) (v : ℕ) (hv : v < C5 B) (Rt : List α), C5 B
 = DZ t → a ∈ B[v] → b ∈ B[v] → a ∈ (Bu (B.take v)) → b ∈ (B.take v).flatten → v ∉ leftWingFeathers a t B → v ∉
 leftWingFeathers b t B → a ∈ Rt → b ∈ Rt → AreNested a b (Bu (B.take v)) ((B.drop (v + 1)).flatten ++ Rt)
 | .leaf, _, v, hv, _, h, _, _, hp, _, _, _, _, _ => by(rL at h; have : v = 0 := Ch (h ▸ hv); sb this; simp at hp)
 | .bin l r, B, v, hv, Rt, h, hav, hbv, hap, hbp, hna, hnb, haR, hbR => by
  sK at h; ob ⟨hL, hR, sL, sR⟩ := k3 hv h; bc c8 : v < DZ l
  · R(ob ⟨c1, c4, hm⟩ := sL c8; rw [← c1, c4, A5]; ex v6 c5 l _ v (ztk_lt c8 hv) (Bu (B.drop (DZ l)) ++ Rt) hL (hm a
     hav).1 (hm b hbv).1 (c1.symm ▸ hap) (c1.symm ▸ hbp) (fun hh => hna by(sp [leftWingFeathers, (hm a hav).2, hh]))
     (fun hh => hnb by(sp [leftWingFeathers, (hm b hbv).2, hh])) (zmar _ haR) (zmar _ hbR))
  · hv hvl : DZ l ≤ v := CP c8; ob ⟨hv', c1, c4, hm⟩ := sR hvl; let v' := v - DZ l
    bc c3 : a ∈ (Bu (B.take (DZ l))) <;> bc c2 : b ∈ (Bu (B.take (DZ l)))
    · R(hv s1 := y7 a (.bin l r) B v hv (by(rL; ex h)) hav hap hna; hv s2 := y7 b (.bin l r) B v hv (by(rL; ex h)) hbv
       hbp hnb; rc q4 c5 _ c3 c2 with h1 | h1; E(ex Ah ⟨h1.trans (c1 ▸ zsal _ _), zsa (zss.mpr s2) (zss.mpr haR)⟩);
       E(ex Ai ⟨h1.trans (c1 ▸ zsal _ _), zsa (zss.mpr s1) (zss.mpr hbR)⟩))
    · R(hv c6 := (c1 ▸ Bp).mp hbp |>.resolve_left c2; hv s2 := c4 ▸ y7 b r _ v' hv' hR (hm b hbv).1 c6 (fun hh => hnb
       by(sp [leftWingFeathers, c2]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩)); rw [c1]; ex Ah ⟨zsa (zss.mpr c3) (zss.mpr c6),
       zsa (zss.mpr s2) (zss.mpr haR)⟩)
    · R(hv c7 := (c1 ▸ Bp).mp hap |>.resolve_left c3; hv s1 := c4 ▸ y7 a r _ v' hv' hR (hm a hav).1 c7 (fun hh => hna
       by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩)); rw [c1]; ex Ai ⟨zsa (zss.mpr c2) (zss.mpr c7),
       zsa (zss.mpr s1) (zss.mpr hbR)⟩)
    · rw [c1, ← c4]; ex (v6 c5 r _ v' hv' Rt hR (hm a hav).1 (hm b hbv).1 ((c1 ▸ Bp).mp hap |>.resolve_left c3) ((c1 ▸
       Bp).mp hbp |>.resolve_left c2) (fun hh => hna by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩))
       (fun hh => hnb by(sp [leftWingFeathers, c2]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩)) haR hbR).mono (zsar _ _) (BK _)
private theorem f4 [C4 α] {a b : α} : ∀ (u : BTree) (B : LL α) (v : ℕ) (hv : v < (C5 B)) (Lt Rt : List α), C5 B = DZ u
 → a ∈ B[v] → b ∈ B[v] → a ∈ Lt → a ∈ (Bu (B.drop (v + 1))) → v ∉ rightWingFeathers a u B → b ∈ Rt → b ∈ (Bu (B.take
 v)) → v ∉ leftWingFeathers b u B → AreNested a b (Lt ++ Bu (B.take v)) ((B.drop (v + 1)).flatten ++ Rt)
 | .leaf, _, v, hv, _, _, h, _, _, _, _, _, _, hp, _ => by(rL at h; have : v = 0 := Ch (h ▸ hv); sb this; simp at hp)
 | .bin l r, B, v, hv, Lt, Rt, h, hav, hbv, haL, has, hna, hbR, hbp, hnb => by(sK at h; ob ⟨hL, hR, sL, sR⟩ := k3 hv h;
  bc c7 : v < DZ l; R(ob ⟨c1, c2, hm⟩ := sL c7; hv c5 : v ∉ leftWingFeathers b l (B.take (DZ l)) := fun hh => hnb by(sp
   [leftWingFeathers, (hm b hbv).2, hh]); bc c4 : a ∈ (Bu (B.drop (DZ l))); E(hv s1 := y7 b l _ v (ztk_lt c7 hv) hL (hm
   b hbv).1 (c1.symm ▸ hbp) c5; rw [c2, A5]; ex Ah ⟨zsa (zss.mpr haL) (zss.mpr hbp), zsa (zss.mpr s1) (zss.mpr (zmal _
   c4))⟩); E(rw [← c1, c2, A5]; ex f4 l _ v (ztk_lt c7 hv) Lt (Bu (B.drop (DZ l)) ++ Rt) hL (hm a hav).1 (hm b hbv).1
   haL ((c2 ▸ Bp).mp has |>.resolve_right c4) (fun hh => hna by(sp [rightWingFeathers, c4, hh])) (zmar _ hbR) (c1.symm
   ▸ hbp) c5)); R(hv hvl : DZ l ≤ v := CP c7; ob ⟨hv', c1, c2, hm⟩ := sR hvl; let v' := v - DZ l; hv c6 : v' ∉
   rightWingFeathers a r (B.drop (DZ l)) := fun hh => hna (by(sp [rightWingFeathers, (hm a hav).2]; ex Ai ⟨v', hh,
   by(rw [CD, CN hvl])⟩)); bc c3 : b ∈ (Bu (B.take (DZ l))); E(hv p2 := k5 a r _ v' hv' hR (hm a hav).1 (c2.symm ▸ has)
   c6; rw [c1, ← A5]; ex Ai ⟨zsa (zss.mpr (zmar _ c3)) (zss.mpr p2), zsa (zss.mpr has) (zss.mpr hbR)⟩); E(rw [c1, ← A5,
   ← c2]; ex f4 r _ v' hv' (Lt ++ Bu (B.take (DZ l))) Rt hR (hm a hav).1 (hm b hbv).1 (zmal _ haL) (c2.symm ▸ has) c6
   hbR ((c1 ▸ Bp).mp hbp |>.resolve_left c3) (fun hh => hnb by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(rw [CD, CN
   hvl])⟩)))))
private theorem w9 [C4 α] {a b : α} (c6 : a ≠ b) : ∀ (t : BTree) (B : LL α) (v : ℕ) (hv : v < C5 B) (Rt : List α), C5 B
 = DZ t → a ∈ B[v] → b ∈ B[v] → a ∈ (Bu (B.take v)) → a ∈ (B.drop (v + 1)).flatten → v ∉ treeDoveFeathers a t B → v ∉
 treeHawkFeathers a t B → b ∈ (Bu (B.take v)) → b ∈ Rt → v ∉ leftWingFeathers b t B → AreNested a b (Bu (B.take v)) (Bu
 (B.drop (v + 1)) ++ Rt)
 | .leaf, _, v, hv, _, h, _, _, hp, _, _, _, _, _, _ => by(rL at h; have : v = 0 := Ch (h ▸ hv); sb this; simp at hp)
 | .bin l r, B, v, hv, Rt, h, hav, hbv, hap, has, hda, hha, hbp, hbR, hnb => by(sK at h; ob ⟨hL, hR, sL, sR⟩ := k3 hv h;
  bc d0 : v < DZ l; R(R(ob ⟨c1, c2, hm⟩ := sL d0; hv c7 : v ∉ leftWingFeathers b l (B.take (DZ l)) := fun hh => hnb
   by(sp [leftWingFeathers, (hm b hbv).2, hh]); rw [← c1, c2, A5]; bc c4 : a ∈ (Bu (B.drop (DZ l))); E(ex v6 c6 l _ v
   (ztk_lt d0 hv) (Bu (B.drop (DZ l)) ++ Rt) hL (hm a hav).1 (hm b hbv).1 (c1.symm ▸ hap) (c1.symm ▸ hbp) (fun hh =>
   hda by(sp [treeDoveFeathers, (hm a hav).2, c4, hh])) c7 (zmal _ c4) (zmar _ hbR)); E(ex w9 c6 l _ v (ztk_lt d0 hv)
   (Bu (B.drop (DZ l)) ++ Rt) hL (hm a hav).1 (hm b hbv).1 (c1.symm ▸ hap) ((c2 ▸ Bp).mp has |>.resolve_right c4) (fun
   hh => hda by(sp [treeDoveFeathers, (hm a hav).2, c4, hh])) (fun hh => hha by(sp [treeHawkFeathers, (hm a hav).2, c4,
   hh])) (c1.symm ▸ hbp) (zmar _ hbR) c7))); R(hv hvl : DZ l ≤ v := CP d0; ob ⟨hv', c1, c2, hm⟩ := sR hvl;
  let v' := v - DZ l; bc c5 : a ∈ (Bu (B.take (DZ l))); E(hv c8 : v' ∉ rightWingFeathers a r (B.drop (DZ l)) := fun
   hh => hha (by(sp [treeHawkFeathers, c5, (hm a hav).2]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩)); bc c3 : b ∈ (Bu (B.take
   (DZ l))); E(hv p2 := k5 a r _ v' hv' hR (hm a hav).1 (c2.symm ▸ has) c8; rw [c1]; ex Ai ⟨zsa (zss.mpr c3) (zss.mpr
   p2), zsa (zss.mpr has) (zss.mpr hbR)⟩); E(rw [c1, ← c2]; ex f4 r _ v' hv' (Bu (B.take (DZ l))) Rt hR (hm a hav).1
   (hm b hbv).1 c5 (c2.symm ▸ has) c8 hbR ((c1 ▸ Bp).mp hbp |>.resolve_left c3) (fun hh => hnb (by(sp
   [leftWingFeathers, c3]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩))))); E(hv c9 := (c1 ▸ Bp).mp hap |>.resolve_left c5; bc c3
   : b ∈ (Bu (B.take (DZ l))); E(rw [c1]; ex Ai ⟨zsa (zss.mpr c3) (zss.mpr c9), zsa (zss.mpr has) (zss.mpr hbR)⟩); E(rw
   [c1, ← c2]; ex (w9 c6 r _ v' hv' Rt hR (hm a hav).1 (hm b hbv).1 c9 (c2.symm ▸ has) (fun hh => hda (by(sp
   [treeDoveFeathers, c5]; ex ⟨v', hh, by(rw [CD, CN hvl])⟩))) (fun hh => hha (by(sp [treeHawkFeathers, c5]; ex ⟨v',
   hh, by(rw [CD, CN hvl])⟩))) ((c1 ▸ Bp).mp hbp |>.resolve_left c3) hbR (fun hh => hnb (by(sp [leftWingFeathers, c3];
  ex ⟨v', hh, by(rw [CD, CN hvl])⟩)))).mono (zsar _ _) (BK _)))))
private theorem s3 [C4 α] {a b : α} (hab : a ≠ b) : ∀ (n : ℕ) (t : BTree), DZ t = n → ∀ (B : LL α) (v : ℕ) (hv : v < C5
 B), C5 B = DZ t → a ∈ B[v] → b ∈ B[v] → a ∈ (B.take v).flatten → a ∈ (Bu (B.drop (v + 1))) → b ∈ (Bu (B.take v)) → b ∈
 (Bu (B.drop (v + 1))) → v ∉ treeDoveFeathers a t B → v ∉ treeHawkFeathers a t B → v ∉ treeDoveFeathers b t B → v ∉
 treeHawkFeathers b t B → AreNested a b (Bu (B.take v)) (Bu (B.drop (v + 1))) := fun n =>
 Nat.strong_induction_on n fun n ih t htn B v hv h hav hbv hap has hbp hbs hda hha hdb hhb => by
  hv stepL : ∀ (l r : BTree) (B : LL α) (v : ℕ) (hv : v < C5 B), (DZ l) + DZ r = n → C5 B = DZ l + DZ r → v < DZ l → a
   ∈ B[v] → b ∈ B[v] → a ∈ (Bu (B.take v)) → a ∈ (Bu (B.drop (v + 1))) → b ∈ (Bu (B.take v)) → b ∈ (Bu (B.drop (v +
   1))) → v ∉ treeDoveFeathers a (.bin l r) B → v ∉ treeHawkFeathers a (.bin l r) B → v ∉ treeDoveFeathers b (.bin l r)
   B → v ∉ treeHawkFeathers b (.bin l r) B → AreNested a b (Bu (B.take v)) (Bu (B.drop (v + 1))) :=
   fun l r B v hv hlr h hvL hav hbv hap has hbp hbs hda hha hdb hhb => by
    ob ⟨hL, _, sL, _⟩ := k3 hv h; ob ⟨htk, hdr, hm⟩ := sL hvL; rw [← htk, hdr]; bc haR : a ∈ (Bu (B.drop (DZ l))) <;>
     bc hbR : b ∈ (Bu (B.drop (DZ l)))
    · R(ex v6 hab l _ v (ztk_lt hvL hv) _ hL (hm a hav).1 (hm b hbv).1 (htk.symm ▸ hap) (htk.symm ▸ hbp) (fun hh => hda
       by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR,
       hh])) haR hbR)
    · ex (w9 hab.symm l _ v (ztk_lt hvL hv) _ hL (hm b hbv).1 (hm a hav).1 (htk.symm ▸ hbp) ((hdr ▸ Bp).mp hbs
       |>.resolve_right hbR) (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR, hh])) (fun hh => hhb by(sp
       [treeHawkFeathers, (hm b hbv).2, hbR, hh])) (htk.symm ▸ hap) haR (fun hh => hda by(sp [treeDoveFeathers, (hm a
       hav).2, haR, hh]))).symm
    · R(ex w9 hab l _ v (ztk_lt hvL hv) _ hL (hm a hav).1 (hm b hbv).1 (htk.symm ▸ hap) ((hdr ▸ Bp).mp has
       |>.resolve_right haR) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun hh => hha by(sp
       [treeHawkFeathers, (hm a hav).2, haR, hh])) (htk.symm ▸ hbp) hbR (fun hh => hdb by(sp [treeDoveFeathers, (hm b
       hbv).2, hbR, hh])))
    · R(hv hl_lt : DZ l < n := hlr ▸ Nat.lt_add_of_pos_right r.lc_pos; ex (ih (DZ l) hl_lt l rfl _ v (ztk_lt hvL hv) hL
       (hm a hav).1 (hm b hbv).1 (htk.symm ▸ hap) ((hdr ▸ Bp).mp has |>.resolve_right haR) (htk.symm ▸ hbp) ((hdr ▸
       Bp).mp hbs |>.resolve_right hbR) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun hh => hha
       by(sp [treeHawkFeathers, (hm a hav).2, haR, hh])) (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR,
       hh])) (fun hh => hhb by(sp [treeHawkFeathers, (hm b hbv).2, hbR, hh]))).mono (BK _) (zsal _ _))
  cases t with | leaf => R(rL at h; have : v = 0 := Ch (h ▸ hv); sb this; simp at hap) | bin l r => E(sK at h htn;
  bc hvL : v < DZ l; R(ex stepL l r B v hv htn h hvL hav hbv hap has hbp hbs hda hha hdb hhb); R(hv hr := y0 B; hv hvn
   : DZ l ≤ v := CP hvL; hv hv_sum : v < DZ l + DZ r := h ▸ hv; let v' := DZ l + DZ r - 1 - v; hv hv' : v' < C5 (Db
   B) := by(rw [hr.1, h]; ex zs1 hv_sum); hv s1 := w7 (B := B) (l := v + 1) (r := v') (h ▸ zs4 hv_sum); hv s2 := w7
   (B := B) (l := v) (r := v' + 1) (h ▸ by(rw [zs3 hv_sum, CZ hv_sum.le])); hv hrc : DZ (BTree.bin r.rev l.rev) = DZ l
   + DZ r := by(rw [BTree.leafCount, Da, Da, CD]); hv hlc : DZ (BTree.bin l r) = DZ l + DZ r := rfl; hv mB : ∀ x ∈
   B[v], x ∈ (Db B)[v']'hv' := fun x hx => by(rw [hr.2.2.2 v' (h ▸ zs1 hv_sum), Bh]; simpa [v', h, zs2 hv_sum]
   using hx); hv hth : ∀ x, v ∉ treeDoveFeathers x (.bin l r) B → v' ∉ treeHawkFeathers x (.bin r.rev l.rev) (Db
   B) := fun x hdx hx => by(hv h1 := (y1 x (.bin r.rev l.rev) (Db B) (hr.1.trans h |>.trans hrc.symm)).2.2 v' (hrc ▸
   zs1 hv_sum); hv hrr : BTree.rev (.bin r.rev l.rev) = .bin l r := by(sp [BTree.rev]); rw [hrr, hr.2.1] at h1; rw
   [hrc, zs2 hv_sum] at h1; ex hdx (h1.mpr hx)); hv htd : ∀ x, v ∉ treeHawkFeathers x (.bin l r) B → v' ∉
   treeDoveFeathers x (.bin r.rev l.rev) (Db B) := fun x hhx hx => hhx ((y1 x (.bin l r) B (h.trans hlc.symm)).2.2 v
   (hlc ▸ hv_sum) |>.mp hx); hv hres := stepL r.rev l.rev (Db B) v' hv' (by(rw [Da, Da, CD]; ex htn)) (by(rw [hr.1, h,
   Da, Da, CD])) (by(rw [Da]; ex zs_right_lt hvn r.lc_pos)) (mB a hav) (mB b hbv) by(rw [s1.1, (y0 _).2.2.1, Bh]; ex
   has) by(rw [s2.2, (y0 _).2.2.1, Bh]; ex hap) by(rw [s1.1, (y0 _).2.2.1, Bh]; ex hbs) by(rw [s2.2, (y0 _).2.2.1, Bh];
  ex hbp) (htd a hha) (hth a hda) (htd b hhb) (hth b hdb); rw [s1.1, s2.2, (y0 _).2.2.1, (y0 _).2.2.1] at hres; ex
   AreNested.of_reverse hres))
/-- Pettie (2015) Lemma 4.3: non-wingtip, non-feather leaf `v` containing `a ≠ b` implies `AreNested a b`. -/
theorem btree_lemma43_nested [C4 α] {a b : α} (hab : a ≠ b) : ∀ (t : BTree) (B : LL α) (v : ℕ) (hv : v < C5 B), C5 B =
 DZ t → a ∈ B[v] → b ∈ B[v] → a ∈ (Bu (B.take v)) → a ∈ (B.drop (v + 1)).flatten → b ∈ (Bu (B.take v)) → b ∈ (Bu
 (B.drop (v + 1))) → v ∉ treeDoveFeathers a t B → v ∉ treeHawkFeathers a t B → v ∉ treeDoveFeathers b t B → v ∉
 treeHawkFeathers b t B → AreNested a b (Bu (B.take v)) (B.drop (v + 1)).flatten := fun t => s3 hab (DZ t) t rfl
/-- Substitute a list of child binary trees `subs` into the leaves of `tHat` left-to-right. -/
def composeTree : BTree → List BTree → BTree
 | .leaf, ts => ts.headD .leaf | .bin l r, ts => .bin (composeTree l (ts.take (DZ l))) (composeTree r (ts.drop (DZ l)))
private theorem x9 : ∀ (tHat : BTree) (subs : List BTree), subs.length = DZ tHat → (composeTree tHat subs).leafCount =
 (subs.map DZ).sum
 | .leaf, [t], _ => by(sp [composeTree]) | .leaf, [], h => by(sp [BTree.leafCount] at h)
 | .leaf, _ :: _ :: _, h => by(sp [BTree.leafCount] at h)
 | .bin l r, subs, h => by(sK at h; so [composeTree, BTree.leafCount, x9 l (subs.take (DZ l)) (btk h), x9 r (subs.drop
  (DZ l)) (bdp h)]; (conv_rhs => rw [← AY (DZ l) subs, DJ, List.sum_append]))
private theorem o6 {β : Type*} (c1 : BTree) (c2 : List BTree) (G : LL β) (hs : C5 c2 = DZ c1) (hG : (C5 G) = DZ c1) (hm
 : ∀ q (hq : q < DZ c1), DZ (c2[q]'(hs.symm ▸ hq)) = (G[q]'(hG.symm ▸ hq)).length) : DZ (composeTree c1 c2) = C5 (Bu
 G) := by(rw [x9 c1 c2 hs, Ar]; cg1; apply Bc by(sp [hs, hG]); intro q h1 _; sp [hm q by(sp [hs] at h1; ex h1)])
private theorem m6 : ∀ (c2 : BTree) (c1 : List BTree), C5 c1 = DZ c2 → (composeTree c2 c1).rev = composeTree c2.rev
 (c1.reverse.map BTree.rev)
 | .leaf, [_], _ => by(sp [composeTree, BTree.rev]) | .leaf, [], h => by(sp [BTree.leafCount] at h)
 | .leaf, _ :: _ :: _, h => by(sp [BTree.leafCount] at h)
 | .bin l r, c1, h => by(sK at h; hv hL := btk h; hv hR := bdp h; hv h1 : c1 = c1.take (DZ l) ++ c1.drop (DZ l) :=
  (AY _ _).symm; hv s1 : c1.reverse.take (DZ r) = (c1.drop (DZ l)).reverse := by((conv_lhs => rw [h1, B3]); rw
   [List.take_append_of_le_length by(rw [As]; ex hR.symm.le), AM by(rw [As]; ex hR.le)]); hv s2 : c1.reverse.drop (DZ
   r) = (c1.take (DZ l)).reverse := by((conv_lhs => rw [h1, B3]); rw [DN, DL by(rw [As]; ex hR.le), Bl, show (DZ r) -
   (c1.drop (DZ l)).reverse.length = 0 from by(rw [As, hR, Nat.sub_self]), List.drop_zero]); so [composeTree,
   BTree.rev, Da, ← Bi, ← Bs, s1, s2, m6 l _ hL, m6 r _ hR])
private theorem v2 {β : Type*} (L : List β) {k q : ℕ} (hq : q < C5 L) (hk : k ≤ q) : (L.drop k)[q - k]'(zdp_lt hk hq) =
 L[q]'hq := by(rw [lgd]; sp [CN hk])
private theorem t2 (a : α) (l r : BTree) (c1 : List BTree) (G : LLL α) (hs : C5 c1 = (DZ l) + DZ r) (hG : C5 G = DZ l +
 DZ r) (hm : ∀ q (h : q < DZ l + DZ r), (DZ (c1[q]'(hs.symm ▸ h))) = C5 (G[q]'(hG.symm ▸ h))) : C5 (c1.take (DZ l)) =
 DZ l ∧ (c1.drop (DZ l)).length = DZ r ∧ C5 (G.take (DZ l)) = DZ l ∧ C5 (G.drop (DZ l)) = (DZ r) ∧ (∀ q (h : q < DZ l),
 DZ ((c1.take (DZ l))[q]'((btk hs).symm ▸ h)) = ((G.take (DZ l))[q]'((btk hG).symm ▸ h)).length) ∧ (∀ q (h : q < DZ r),
 DZ ((c1.drop (DZ l))[q]'((bdp hs).symm ▸ h)) = (C5 ((G.drop (DZ l))[q]'((bdp hG).symm ▸ h)))) ∧ G.flatten.take (DZ
 (composeTree l (c1.take (DZ l)))) = (Bu (G.take (DZ l))) ∧ G.flatten.drop (DZ (composeTree l (c1.take (DZ l)))) =
 (G.drop (DZ l)).flatten ∧ (a ∈ (G.take (DZ l)).flatten.flatten ↔ a ∈ (Bu ((G.map Bu).take (DZ l)))) ∧ (a ∈ (G.drop (DZ
 l)).flatten.flatten ↔ a ∈ (Bu ((G.map Bu).drop (DZ l)))) := by(hv sL := btk hs; hv sR := bdp hs; hv gL := btk hG;
 hv gR := bdp hG; hv mL : ∀ q (h : q < DZ l), DZ ((c1.take (DZ l))[q]'(sL.symm ▸ h)) = (C5 ((G.take (DZ l))[q]'(gL.symm
 ▸ h))) := fun q h => by(so [lgt]; ex hm q (zll h)); hv mR : ∀ q (h : q < DZ r), DZ ((c1.drop (DZ l))[q]'(sR.symm ▸ h))
 = (C5 ((G.drop (DZ l))[q]'(gR.symm ▸ h))) := fun q h => by(so [lgd]; ex hm (DZ l + q) (CR h _)); hv lc := o6 l
 (c1.take (DZ l)) (G.take (DZ l)) sL gL mL; hv fl : Bu G = Bu (G.take (DZ l)) ++ Bu (G.drop (DZ l)) := by(rw [← Az,
 AY]); ex ⟨sL, sR, gL, gR, mL, mR, by(rw [lc, fl, List.take_left]), by(rw [lc, fl, List.drop_left]), by(rw [← Bi, g6]),
 by(rw [← Bs, g6])⟩)
private theorem g3 [C4 α] (a : α) (G : LLL α) (k q : ℕ) (hk : k ≤ C5 G) : (Dc a (G.map Bu) = some q → q < k → Dc a
 ((G.take k).map Bu) = some q ∧ a ∈ (Bu ((G.map Bu).take k))) ∧ (Dc a (G.map Bu) = some q → k ≤ q → Dc a ((G.drop
 k).map Bu) = some (q - k) ∧ a ∉ (Bu ((G.map Bu).take k))) ∧ (Dd a (G.map Bu) = some q → q < k → Dd a ((G.take k).map
 Bu) = some q ∧ a ∉ (Bu ((G.map Bu).drop k))) ∧ (Dd a (G.map Bu) = some q → k ≤ q → Dd a ((G.drop k).map Bu) = some (q
 - k) ∧ a ∈ (Bu ((G.map Bu).drop k))) := by(rf ⟨fun hf hqk => ?_, fun hf hkq => ?_, fun hl hqk => ?_, fun hl hkq =>
 ?_⟩; R(R(ob ⟨hq, ha, hp⟩ := (x0 a _ q).mp hf; ex ⟨(x0 a _ q).mpr ⟨by(rw [Bm]; ex ztk_lt hqk (Bm Bu ▸ hq)), by(rw [Ba,
 lgt]; ex Ba Bu ▸ ha), by(rwa [Bi, List.take_take, Nat.min_eq_left hqk.le])⟩, k9 hq hqk ha⟩)); R(R(ob ⟨hq, ha,
 hp⟩ := (x0 a _ q).mp hf; hv hn : a ∉ (Bu ((G.map Bu).take k)) := fun h => hp ((a5 (List.take_sublist _ _)).subset
 by(rwa [show (G.map Bu).take k = ((G.map Bu).take q).take k from by(rw [List.take_take, Nat.min_eq_left hkq])] at h));
rf ⟨(x0 a _ (q - k)).mpr ⟨by(rw [Bm]; ex zdp_lt hkq (Bm Bu ▸ hq)), by(simpa [Ba, lgd, CN hkq] using ha), fun h => hp
 by(rw [t9 (Bm Bu ▸ hk) hkq, ← Bs]; ex zmar _ h)⟩, hn⟩)); R(ob ⟨hq, ha, hs⟩ := (x1 a _ q).mp hl; hv hn : a ∉ (Bu
 ((G.map Bu).drop k)) := fun h => hs ((a5 (List.drop_sublist _ _)).subset by(rwa [show (G.map Bu).drop k = ((G.map
 Bu).drop (q + 1)).drop (k - (q + 1)) from by(rw [List.drop_drop, CN hqk])] at h)); rf ⟨(x1 a _ q).mpr ⟨by(rw [Bm]; ex
 ztk_lt hqk (Bm Bu ▸ hq)), by(rw [Ba, lgt]; ex Ba Bu ▸ ha), fun h => hs by(rw [t8 (Bm Bu ▸ hk) hqk, ← Bi]; ex zmal _
 h)⟩, hn⟩); R(R(ob ⟨hq, ha, hs⟩ := (x1 a _ q).mp hl; ex ⟨(x1 a _ (q - k)).mpr ⟨by(rw [Bm]; ex zdp_lt hkq (Bm Bu ▸ hq)),
 by(simpa [Ba, lgd, CN hkq] using ha), by(rwa [Bs, List.drop_drop, ← CF, CN hkq])⟩, k7 hq hkq ha⟩)))
private theorem m5 [C4 α] (a : α) : ∀ (c2 : BTree) (c1 : List BTree) (G : LLL α) (qf : ℕ) (hq : qf < C5 G) (hs : C5 c1
 = DZ c2) (hG : C5 G = DZ c2), (∀ q (h : q < (DZ c2)), DZ (c1[q]'(hs.symm ▸ h)) = C5 (G[q]'(hG.symm ▸ h))) → Dc a
 (G.map Bu) = some qf → (leftWingFeathers a (composeTree c2 c1) (Bu G)).length = C5 (leftWingFeathers a c2 (G.map Bu))
 + (leftWingFeathers a (c1[qf]'(hs.symm ▸ hG ▸ hq)) G[qf]).length
 | .leaf, c1, G, qf, hq, hs, hG, _, _ => by(have : qf = 0 := Ch (by(rL at hG; ex hG ▸ hq)); sb this;
  match c1, G, hs, hG with | [_], [_], _, _ => sp [composeTree, leftWingFeathers])
 | .bin l r, c1, G, qf, hq, hs, hG, hm, hfst => by
  sK at hs hG; ob ⟨sL, sR, gL, gR, mL, mR, c6, d2, c4, c3⟩ := t2 a l r c1 G hs hG hm; hv sh := g3 a G (DZ l) qf (hG ▸
   CG _ _); so [composeTree, leftWingFeathers, c6, d2]; bc c7 : qf < DZ l
  · ob ⟨d1, c5⟩ := sh.1 hfst c7; hv ih := m5 a l (c1.take (DZ l)) (G.take (DZ l)) qf (by(rw [gL]; ex c7)) sL gL mL d1;
    so [lgt, Bi] at ih; sor [c4.mpr c5, c5, B9]
    hv ho : (match Dd a (Bu (G.drop (DZ l))) with
       | some k => [DZ (composeTree l (c1.take (DZ l))) + k] | none => []).length =
     (C5 (match Dd a ((G.map Bu).drop (DZ l)) with | some k => [l.leafCount + k] | none => [])) := by
     bc hR : a ∈ (G.drop (DZ l)).flatten.flatten; E(ob ⟨k1, c9⟩ := (x3 a _).mpr hR; ob ⟨k2, c8⟩ := (x3 a _).mpr (c3.mp
      hR); sp [c9, c8]); E(hv h1 := lIo_none hR; hv h2 : Dd a ((G.map Bu).drop (DZ l)) = none := lIo_none fun hm => hR
      (c3.mpr hm); sp [h1, h2])
    rw [ih, ho, Ce]
  · R(hv hql : DZ l ≤ qf := CP c7; ob ⟨d0, c5⟩ := sh.2.1 hfst hql; hv ih := m5 a r _ _ (qf - DZ l) (gR ▸ Ci hql (hG ▸
     hq)) sR gR mR d0; sor [show a ∉ (G.take (DZ l)).flatten.flatten from fun h => c5 (c4.mp h), c5, Bm, Bs] at ih ⊢;
     rw [v2 c1 (hs.symm ▸ hG ▸ hq) hql, v2 G hq hql] at ih; ex ih)
private theorem b6 [C4 α] (a : α) (c1 : BTree) (c2 : List BTree) (G : LLL α) (ql : ℕ) (hq : ql < C5 G) (hs : C5 c2 = DZ
 c1) (hG : C5 G = DZ c1) (hm : ∀ q (h : q < (DZ c1)), DZ (c2[q]'(hs.symm ▸ h)) = C5 (G[q]'(hG.symm ▸ h))) (c4 : Dd a
 (G.map Bu) = some ql) : (rightWingFeathers a (composeTree c1 c2) (Bu G)).length = C5 (rightWingFeathers a c1 (G.map
 Bu)) + (rightWingFeathers a (c2[ql]'(hs.symm ▸ hG ▸ hq)) G[ql]).length := by
 let sR := c2.reverse.map BTree.rev; let GR := G.reverse.map Db
 hv c5 : Bu GR = Db (Bu G) := by
  suffices ∀ H : LLL α, Bu (H.reverse.map Db) = Db (Bu H) from this G
  it H; induction H with | nil => rfl | cons g gs ih => E(so [List.reverse_cons, DJ, List.map_singleton, Az, A4,
   List.flatten_nil, Bk, ih]; unfold revBlocks; sp [B3])
 hv c3 : GR.map Bu = Db (G.map Bu) := by(ds [GR]; unfold revBlocks; rw [A0, ← List.map_reverse, A0]; ex Ay (List.map
  · G.reverse) (funext fun g => (y0 g).2.2.1))
 hv hl' : ql < DZ c1 := hG ▸ hq; hv h1 := m5 a c1.rev sR GR (C5 G - 1 - ql) (by(rw [Bm, As]; ex zs1 hq)) (by(rw [Bm,
  As, hs, Da])) (by(rw [Bm, As, hG, Da])) (fun q hq' => by(so [sR, GR, Ba, Ap, Da, (y0 _).1]; rw [Da] at hq'; so [hs,
  hG]; ex hm (DZ c1 - 1 - q) (zs1 hq'))) by(rw [c3, (r7 a _).1, c4]; simp); rw [← m6 c1 c2 hs, c5, c3, (y1 a
  (composeTree c1 c2) (Bu G) (o6 c1 c2 G hs hG hm).symm).1.1, (y1 a c1 (G.map List.flatten) (by(sp [hG]))).1.1, show
  sR[G.length - 1 - ql]'(by(rw [Bm, As, hs, hG]; ex zs1 hl')) = (c2[ql]'(hs.symm ▸ hG ▸ hq)).rev from by(dsimp only
  [sR]; rw [Ba, Ap]; cg1; so [hs, hG, zs2 hl']), show GR[G.length - 1 - ql]'(by(rw [Bm, As]; ex zs1 (hG ▸ hl'))) = Db
  G[ql] from by(sp [GR, Ba, Ap, hG, zs2 hl']), (y1 a _ G[ql] (hm ql hl').symm).1.1] at h1; ex h1
private theorem g5 [C4 α] (a : α) : ∀ (tHat : BTree) (subs : List BTree) (G : LLL α) (hs : subs.length = DZ tHat) (hG :
 C5 G = DZ tHat), (∀ q (h : q < DZ tHat), (subs[q]'(hs.symm ▸ h)).leafCount = C5 (G[q]'(hG.symm ▸ h))) → (∀ (q₀ : ℕ)
 (hq₀ : q₀ < C5 G), (∀ (q : ℕ) (hq : q < C5 G), a ∈ (Bu G[q]) → q = q₀) → C5 (treeDoveFeathers a (composeTree tHat
 subs) (Bu G)) = (treeDoveFeathers a (subs[q₀]'(hs.symm ▸ hG ▸ hq₀)) G[q₀]).length ∧ C5 (treeHawkFeathers a
 (composeTree tHat subs) (Bu G)) = (treeHawkFeathers a (subs[q₀]'(hs.symm ▸ hG ▸ hq₀)) G[q₀]).length) ∧ (∀ (qf ql : ℕ)
 (hf : qf < C5 G) (hl : ql < C5 G), qf < ql → Dc a (G.map Bu) = some qf → Dd a (G.map Bu) = some ql → C5
 (treeDoveFeathers a (composeTree tHat subs) (Bu G)) = C5 (treeDoveFeathers a tHat (G.map Bu)) + (leftWingFeathers a
 (subs[qf]'(hs.symm ▸ hG ▸ hf)) G[qf]).length ∧ C5 (treeHawkFeathers a (composeTree tHat subs) (Bu G)) =
 (treeHawkFeathers a tHat (G.map Bu)).length + C5 (rightWingFeathers a (subs[ql]'(hs.symm ▸ hG ▸ hl)) G[ql]))
 | .leaf, subs, G, hs, hG, _ => ⟨fun q₀ hq₀ _ => by
      have : q₀ = 0 := Ch (by(rL at hG; ex hG ▸ hq₀)); sb this
      match subs, G, hs, hG with | [_], [_], _, _ => sp [composeTree],
      fun qf ql hf hl hlt _ _ => by(rL at hG; hv h1 := Ch (hG ▸ hf); hv h2 := Ch (hG ▸ hl); rw [h1, h2] at hlt; eK hlt
       (D3 0))⟩
 | .bin l r, subs, G, hs, hG, hm => by
  sK at hs hG; ob ⟨sL, sR, gL, gR, mL, mR, tkf, drf, memL, memR⟩ := t2 a l r subs G hs hG hm; hv iL := g5 a l _ _ sL gL
   mL; hv iR := g5 a r _ _ sR gR mR; hv hnoL : ∀ q₀, DZ l ≤ q₀ → (∀ (q : ℕ) (hq : q < C5 G), a ∈ (Bu G[q]) → q = q₀) →
   a ∉ (G.take (DZ l)).flatten.flatten := fun q₀ hql hu h => by(rw [memL, ← Bi] at h; rc A6 h
   with ⟨b, hb, hab⟩; ob ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; so [Bm, BV] at hk; so [Ba, lgt] at hab; hv hkL : k <
   DZ l := BE hk (Nat.min_le_left _ _); eK ((hu k (hG ▸ BE hkL (CG _ _)) hab) ▸ hql) (CK hkL)); hv hnoR : ∀ q₀, q₀ < DZ
    l → (∀ (q : ℕ) (hq : q < C5 G), a ∈ (Bu G[q]) → q = q₀) → a ∉ (G.drop (DZ l)).flatten.flatten := fun q₀ hqL hu h
   => by(rw [memR, ← Bs] at h; rc A6 h with ⟨b, hb, hab⟩; ob ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; so [Ba, lgd]
   at hab; rw [Bm, BY] at hk; hv heq := hu (DZ l + k) (hG ▸ CR (gR ▸ BY ▸ hk) (DZ l)) hab; eK (Ca (CG (DZ l) k) (heq ▸
    hqL)) (D3 _)); cn
  · intro q₀ hq₀ hu; so [composeTree, treeDoveFeathers, treeHawkFeathers, tkf, drf]; bc hqL : q₀ < DZ l;
     E(hv haR := hnoR q₀ hqL hu; hv hsub := iL.1 q₀ (by(rw [gL]; ex hqL)) fun q hq haq => hu q (hG ▸ BE (gL ▸ hq) (CG _
     _)) (by(rw [lgt] at haq; ex haq)); so [lgt] at hsub; bc haL : a ∈ (G.take (DZ l)).flatten.flatten; E(sor [haL,
     haR, and_false]; ex hsub); E(hv h0 : a ∉ G[q₀].flatten := fun h => haL (memL.mpr (k9 (B := G.map Bu) (Bm Bu ▸ hq₀)
     hqL (by(rw [Ba]; ex h)))); hv hr := v7 a (composeTree r (subs.drop (DZ l))) _ haR; hv hq := v7 a
     (subs[q₀]'(hs.symm ▸ hG ▸ hq₀)) _ h0; sor [haL, haR, Bm, hr.1, hr.2, hq.1, hq.2, and_self])); E(R(hv hql : DZ l ≤
     q₀ := CP hqL; hv haL := hnoL q₀ hql hu; hv hsub := iR.1 (q₀ - DZ l) (gR ▸ Ci hql (hG ▸ hq₀)) fun q hq haq => by(so
     [lgd] at haq; rw [eq_comm, Nat.sub_eq_iff_eq_add hql, CD]; ex (hu (DZ l + q) (hG ▸ CR (gR ▸ hq) (DZ l))
     haq).symm); rw [v2 subs (hs.symm ▸ hG ▸ hq₀) hql, v2 G hq₀ hql] at hsub; sor [haL, false_and, Bm]; ex hsub))
  · it qf ql hf hl hlt hfst hlst; hv sh1 := g3 a G (DZ l) qf (hG ▸ CG _ _); hv sh2 := g3 a G (DZ l) ql (hG ▸ CG _ _);
     so [composeTree, treeDoveFeathers, treeHawkFeathers, tkf, drf]; bc hfl : qf < DZ l <;> bc hll : ql < DZ l
    · R(ob ⟨hfL, haL⟩ := sh1.1 hfst hfl; ob ⟨hlL, haR⟩ := sh2.2.2.1 hlst hll; hv hsub := iL.2 qf ql (by(rw [gL]; ex
       hfl)) (by(rw [gL]; ex hll)) hlt hfL hlL; so [lgt, Bi] at hsub; sor [memL.mpr haL, haL, show a ∉ (G.drop (DZ
       l)).flatten.flatten from fun h => haR (memR.mp h), haR, and_false]; ex hsub)
    · R(hv hlL : DZ l ≤ ql := CP hll; ob ⟨hfL, haL⟩ := sh1.1 hfst hfl; ob ⟨hlR, haR⟩ := sh2.2.2.2 hlst hlL; hv h1 := m5
       a l (subs.take (DZ l)) (G.take (DZ l)) qf (by(rw [gL]; ex hfl)) sL gL mL hfL; hv h2 := b6 a r (subs.drop (DZ l))
       (G.drop (DZ l)) (ql - DZ l) (by(rw [gR]; ex Ci hlL (hG ▸ hl))) sR gR mR hlR; so [lgt, Bi] at h1; so [Bs] at h2;
      rw [v2 subs (hs.symm ▸ hG ▸ hl) hlL, v2 G hl hlL] at h2; sor [memL.mpr haL, memR.mpr haR, haL, haR, and_self,
       Bm]; ex ⟨h1, h2⟩)
    · eK (Nat.lt_trans hlt hll) hfl
    · R(hv hfL : DZ l ≤ qf := CP hfl; hv hlL : DZ l ≤ ql := CP hll; ob ⟨hfR, haL⟩ := sh1.2.1 hfst hfL; ob ⟨hlR,
       _⟩ := sh2.2.2.2 hlst hlL; hv hsub := iR.2 (qf - DZ l) (ql - DZ l) (gR ▸ Ci hfL (hG ▸ hf)) (gR ▸ Ci hlL (hG ▸
       hl)) (Nat.sub_lt_sub_right hfL hlt) hfR hlR; so [Bs] at hsub; rw [v2 subs (hs.symm ▸ hG ▸ hf) hfL, v2 G hf hfL,
       v2 subs (hs.symm ▸ hG ▸ hl) hlL, v2 G hl hlL] at hsub; sor [show a ∉ (G.take (DZ l)).flatten.flatten from fun
       h => haL (memL.mp h), haL, false_and, Bm]; ex hsub)
/-- Total dove feathers of symbols in `S` under tree `t` on block list `B`. -/
def totalDoveFeathers [C4 α] (t : BTree) (S : Finset α) (B : LL α) : ℕ := ∑ a ∈ S, C5 (treeDoveFeathers a t B)
/-- Total hawk feathers of symbols in `S` under tree `t` on block list `B`. -/
def totalHawkFeathers [C4 α] (t : BTree) (S : Finset α) (B : LL α) : ℕ := ∑ a ∈ S, C5 (treeHawkFeathers a t B)
/-- Total feathers (dove + hawk) of symbols in `S` under tree `t` on block list `B`. -/
def totalFeathers [C4 α] (t : BTree) (S : Finset α) (B : LL α) : ℕ := totalDoveFeathers t S B + totalHawkFeathers t S B
/-- Global symbols whose first superblock is `q`. -/
def supFstSet [C4 α] (G : LLL α) (S : Finset α) (q : Fin (C5 G)) : Finset α := S.filter fun x => x ∈ (Bu G[q.1]) ∧ !BH
 G q x && BJ G q x
/-- Global symbols whose last superblock is `q`. -/
def supLstSet [C4 α] (G : LLL α) (S : Finset α) (q : Fin (C5 G)) : Finset α := S.filter fun x => x ∈ (Bu G[q.1]) ∧ BH G
 q x && !BJ G q x
private theorem w0 [C4 α] (G : LLL α) (S : Finset α) : ∀ a ∈ BF G S, ∃ qf ql : Fin (C5 G), qf < ql ∧ Dc a (G.map Bu) =
 some qf.val ∧ Dd a (G.map Bu) = some ql.val ∧ a ∈ supFstSet G S qf ∧ a ∈ supLstSet G S ql := fun a ha => by(rc Aj ha
   with ⟨c9, q₁,
 q₂, h12, c2, d2⟩; hv hi : a ∈ (Bu (G.map Bu)) := Af ⟨G[q₁.val].flatten, List.mem_map.mpr ⟨G[q₁.val], zgm _, rfl⟩, c2⟩;
 ob ⟨kf, c6⟩ := (x6 a _).mpr hi; ob ⟨kl, c5⟩ := (x3 a _).mpr hi; ob ⟨d1, c8, c4⟩ := (x0 a _ kf).mp c6; ob ⟨d0, c7,
  c3⟩ := (x1 a _ kl).mp c5; hv hle : kf ≤ q₁.val := by(bn h; ex c4 (k9 (by(rw [Bm]; ex q₁.isLt)) (DO h) by(rw [Ba]; ex
  c2))); hv hge : q₂.val ≤ kl := by(bn h; ex c3 (k7 (by(rw [Bm]; ex q₂.isLt)) (DO h) by(rw [Ba]; ex d2)));
 let qf : Fin (C5 G) := ⟨kf, by(simpa [Bm] using d1)⟩; let ql : Fin (C5 G) := ⟨kl, by(simpa [Bm] using d0)⟩; hv c1 : qf
  < ql := BE (Ca hle h12) hge; rf ⟨qf, ql, c1, c6, c5, ?_, ?_⟩; R(so [supFstSet, BI, Bd, DH, hasPrevSup, hasNextSup,
  BN, AJ, not_exists, not_and]; ex ⟨c9, by(simpa [qf, Ba] using c8), fun q' hlt hx => c4 (k9 (by(rw [Bm]; ex q'.isLt))
  hlt by(rw [Ba]; ex hx)), ql, c1, by(simpa [ql, Ba] using c7)⟩); R(so [supLstSet, BI, Bd, DH, hasPrevSup, hasNextSup,
  BN, AJ, not_exists, not_and]; ex ⟨c9, by(simpa [ql, Ba] using c7), ⟨qf, c1, by(simpa [qf, Ba] using c8)⟩, fun q' hgt
  hx => c3 (k7 (by(rw [Bm]; ex q'.isLt)) hgt by(rw [Ba]; ex hx))⟩))
private theorem o8 [C4 α] (G : LLL α) (S : Finset α) : Set.PairwiseDisjoint (↑(fsu : Finset (Fin (C5 G)))) (supFstSet G
 S) ∧ Set.PairwiseDisjoint (↑(fsu : Finset (Fin (C5 G)))) (supLstSet G S) ∧ (fsu : Finset (Fin (C5 G))).biUnion
 (supFstSet G S) = BF G S ∧
  (fsu : Finset (Fin (C5 G))).biUnion (supLstSet G S) = BF G S := by
 rf ⟨fun q₁ _ q₂ _ hne => AG fun x h1 h2 => by(so [supFstSet, BI, Bd, DH, hasPrevSup, AJ, not_exists, not_and] at h1 h2;
  rc lt_or_gt_of_ne (BS hne) with c1 | c2; { ex h2.2.2.1 q₁ c1 h1.2.1 }; { ex h1.2.2.1 q₂ c2 h2.2.1 }),
    fun q₁ _ q₂ _ hne => AG fun x h1 h2 => by
      so [supLstSet, BI, Bd, DH, hasNextSup, AJ, not_exists, not_and] at h1 h2
      rc lt_or_gt_of_ne (BS hne) with c1 | c2; { ex h1.2.2.2 q₂ c1 h2.2.1 }; { ex h2.2.2.2 q₁ c2 h1.2.1 },
    ?_, ?_⟩
 E(ext x; so [Finset.mem_biUnion, Bn, true_and]; cn; E(rintro ⟨q, hx⟩; so [supFstSet, BI, Bd, hasNextSup, BN] at hx;
  rc hx.2.2.2 with ⟨q₂, c1, c5⟩; ex AZ ⟨hx.1, q, q₂, c1, hx.2.1, c5⟩); E(it hx; ob ⟨qf, _, _, _, _, c4, _⟩ := w0 G S x
  hx; ex ⟨qf, c4⟩)); E(ext x; so [Finset.mem_biUnion, Bn, true_and]; cn; E(rintro ⟨q, hx⟩; so [supLstSet, BI, Bd,
  hasPrevSup, BN] at hx; rc hx.2.2.1 with ⟨q₁, c1, c6⟩; ex AZ ⟨hx.1, q₁, q, c1, c6, hx.2.1⟩); E(it hx; ob ⟨_, ql, _, _,
  _, _, c3⟩ := w0 G S x hx; ex ⟨ql, c3⟩))
private theorem x8 [C4 α] (G : LLL α) (S : Finset α) (hS : G.flatten.flatten.toFinset ⊆ S) : (∀ q, (Ao G
 q).flatten.toFinset ⊆ supFstSet G S q ∧ (Aq G q).flatten.toFinset ⊆ supLstSet G S q) ∧ (∑ q : Fin (C5 G), #(supFstSet
 G S q)) = #(BF G S) ∧ (∑ q : Fin (C5 G), (supLstSet G S q).card) = #(BF G S) := by(ob ⟨c4, c2, c3, c1⟩ := o8 G S; rf
 ⟨fun q => ⟨?_, ?_⟩, by(rw [← c3, Finset.card_biUnion c4]), by(rw [← c1, Finset.card_biUnion c2])⟩ <;> intro x hx <;>
 so [List.mem_toFinset, supFst, supLst, BC, List.mem_filter] at hx <;> ex AZ ⟨hS (AW (g6 G ▸ Af ⟨Bu G[q.1],
 List.mem_map.mpr ⟨G[q.1], zgm _, rfl⟩, hx.1⟩)), hx.1, hx.2⟩)
private theorem q8 [C4 α] (A : Finset α) : ∀ L : List α, (∑ a ∈ A, L.count a) ≤ C5 L
 | [] => bS
 | x :: xs => by(so [List.count_cons, BX, AT]; hv h1 : (∑ a ∈ A, if x == a then 1 else 0) ≤ 1 := by(bc hx : x ∈ A;
  R(rw [Ac x (fun a _ h => by(sp [beq_iff_eq, h.symm])) (fun h => Ck hx h)]; simp); R(rw [Finset.sum_eq_zero fun a
   ha => by(sp [beq_iff_eq, show x ≠ a from fun h => hx (h ▸ ha)])]; ex Cn 1)); ex CB (q8 A xs) h1)
/-- Unified binary-tree feather composition bounds (Pettie 2015 Recurrences 5.1 & 7.6) for dove and hawk feathers. -/
theorem composeTree_totalFeathers_bounds [C4 α] (tHat : BTree) (subs : List BTree) (G : LLL α) (S : Finset α) (hB : Br
 (Bu G)) (hs : subs.length = DZ tHat) (hG : C5 G = (DZ tHat)) (hmatch : ∀ (q : ℕ) (h : q < DZ tHat), DZ
 (subs[q]'(hs.symm ▸ h)) = (G[q]'(hG.symm ▸ h)).length) : let T := composeTree tHat subs
 (totalDoveFeathers T S (Bu G) ≤ (∑ q : Fin (C5 G), totalDoveFeathers (subs[q.1]'(hs.symm ▸ hG ▸ q.isLt)) (C9 G S q)
  (Al G q)) + totalDoveFeathers tHat (BF G S) (Bv G S) + (CS G).flatten.length) ∧ (totalHawkFeathers T S (Bu G) ≤ (∑ q
  : Fin (C5 G), totalHawkFeathers (subs[q.1]'(hs.symm ▸ hG ▸ q.isLt)) (C9 G S q) (Al G q)) + totalHawkFeathers tHat (BF
  G S) (Bv G S) + C5 (Bu (CT G))) ∧ (totalDoveFeathers T S (Bu G) ≤ (∑ q : Fin (C5 G), totalDoveFeathers
  (subs[q.1]'(hs.symm ▸ hG ▸ q.isLt)) (C9 G S q) (Al G q)) + totalDoveFeathers tHat (BF G S) (Bv G S) + (∑ q : Fin (C5
  G), totalDoveFeathers (subs[q.1]'(hs.symm ▸ hG ▸ q.isLt)) (supFstSet G S q) (Ao G q)) + #(BF G S)) ∧
  (totalHawkFeathers T S (Bu G) ≤ (∑ q : Fin (C5 G), totalHawkFeathers (subs[q.1]'(hs.symm ▸ hG ▸ q.isLt)) (C9 G S q)
  (Al G q)) + totalHawkFeathers tHat (BF G S) (Bv G S) + (∑ q : Fin (C5 G), totalHawkFeathers (subs[q.1]'(hs.symm ▸ hG
  ▸ q.isLt)) (supLstSet G S q) (Aq G q)) + #(BF G S)) := by
 it T; let c1 : Fin (C5 G) → BTree := fun q => subs[q.1]'(hs.symm ▸ hG ▸ q.isLt); hv e2 : ∀ q : Fin (C5 G), Br
  G[q.1] := fun q b hb => hB b (Af ⟨G[q.1], zgm q.isLt, hb⟩);
  hv c6 : ∀ a ∈ BF G S, treeDoveFeathers a tHat (G.map Bu) = treeDoveFeathers a
  tHat (Bv G S) ∧ treeHawkFeathers a tHat (G.map Bu) = treeHawkFeathers a tHat (Bv G S) := fun a ha => by(hv hc := v5 a
   tHat (B₁ := G.map Bu) (B₂ := Bv G S) by(sp [hG]) by(sp [supHatBlocks, hG]) fun _ _ _ => by(sp [supHatBlocks, ha]);
   ex ⟨hc.2.2.1, hc.2.2.2⟩); hv c5 : ∀ (q : Fin (C5 G)) a, a ∈ C9 G S q → ∀ q' : Fin (C5 G), a ∈ (Bu G[q'.val]) → q' =
   q := fun q a ha q' ha' => by(so [supLocSet, BI, Bd, DH, hasPrevSup, hasNextSup, AJ, not_exists, not_and] at ha; bn
   c4; rc
  lt_or_gt_of_ne (BS c4) with c3 | c7; { ex ha.2.2.1 q' c3 ha' }; { ex ha.2.2.2 q' c7 ha' })
 hv c2 : ∀ (q : Fin (C5 G)) a, (a ∈ C9 G S q → treeDoveFeathers a (c1 q) G[q.1] = treeDoveFeathers a (c1 q) (Al G q) ∧
  treeHawkFeathers a (c1 q) G[q.1] = treeHawkFeathers a (c1 q) (Al G q)) ∧ (a ∈ supFstSet G S q → treeDoveFeathers a
  (c1 q) G[q.1] = treeDoveFeathers a (c1 q) (Ao G q)) ∧ (a ∈ supLstSet G S q → treeHawkFeathers a (c1 q) G[q.1] =
  treeHawkFeathers a (c1 q) (Aq G q)) := fun q a => let hm := (hmatch q.1 (hG ▸ q.isLt)).symm
  ⟨fun ha => by(hv hc := v5 a (c1 q) (B₁ := G[q.1]) (B₂ := Al G q) hm (by(simpa [supLoc] using hm)) fun _ _ _ => by(sp
   [supLoc, (Aj ha).2.2]); ex ⟨hc.2.2.1, hc.2.2.2⟩), fun ha => (v5 a (c1 q) (B₁ := G[q.1]) (B₂ := Ao G q) hm (by(simpa
   [supFst] using hm)) fun _ _ _ => by(sp [supFst, (Aj ha).2.2])).2.2.1, fun ha => (v5 a (c1 q) (B₁ := G[q.1])
   (B₂ := Aq G q) hm (by(simpa [supLst] using hm)) fun _ _ _ => by(sp [supLst, (Aj ha).2.2])).2.2.2⟩
 hv d2 : ∀ f : α → ℕ, (∀ a ∈ S, a ∉ (Bu (Bu G)) → f a = 0) → (∑ a ∈ S, f a) = (∑ q : Fin (C5 G), ∑ a ∈ C9 G S q, f a) +
  ∑ a ∈ BF G S, f a := fun f hf0 => by(hv e9 : Set.PairwiseDisjoint (↑(fsu : Finset (Fin (C5 G)))) (C9 G S) := fun q₁ _
  q₂ _ c4 => AG fun x h1 h2 => c4 (c5 q₁ x h1 q₂ (Aj h2).2.1).symm; hv e8 : Disjoint ((fsu : Finset (Fin (C5
  G))).biUnion (C9 G S)) (BF G S) := AG fun x h1 h2 => by(rc Finset.mem_biUnion.mp h1 with ⟨q, _, d6⟩; rc (Aj h2).2 with
  ⟨q₁, q₂, e3, d3, e7⟩; rw [c5 q x d6 q₁ d3, c5 q x d6 q₂ e7] at e3; ex lt_irrefl _ e3); rw [← Finset.sum_biUnion e9, ←
   Finset.sum_union e8]; symm; rf Finset.sum_subset (Finset.union_subset (Finset.biUnion_subset.mpr fun q _ =>
   Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun a haS hN => hf0 a haS fun hi => hN ?_; rw [← g6] at hi;
  rc A6 hi with ⟨b, hb, f1⟩; ob ⟨q1, d3, rfl⟩ := List.getElem_of_mem hb; hv hq1' : q1 < C5 G := by(smu d3); hv d1 : a ∈
   (Bu G[q1]) := by(smu f1); bc d0 : ∃ q2 : Fin (C5 G), q2 ≠ ⟨q1, hq1'⟩ ∧ a ∈ (Bu G[q2.val]); E(rc d0 with ⟨q2, _, d7⟩;
   apply Finset.mem_union_right; rc lt_or_gt_of_ne (BS ‹_›) with c3 | c7; ex AZ ⟨haS, q2, ⟨q1, hq1'⟩, c3, d7, d1⟩;
   ex AZ ⟨haS, ⟨q1, hq1'⟩, q2, c7, d1, d7⟩); E(push Not at d0; apply Finset.mem_union_left; rf AU ⟨⟨q1, hq1'⟩, Bn _,
    ?_⟩; so [supLocSet, BI, Bd, DH, hasPrevSup, hasNextSup, AJ, not_exists, not_and]; ex ⟨haS, d1, fun q' c3 h => d0 q'
    (Fin.ne_of_lt c3) h, fun q' c7 h => d0 q' (Fin.ne_of_gt c7) h⟩)); ob ⟨e1, d9, e0, d8⟩ := o8 G S; hv c8 : ∀ (tf wf :
    α → BTree → LL α → List ℕ) (Wset : Fin (C5 G) → Finset α) (Wsub : Fin (C5 G) → LL α) (Wblks : LL α),
    Set.PairwiseDisjoint (↑(fsu : Finset (Fin (C5 G)))) Wset → (fsu : Finset (Fin (C5 G))).biUnion Wset = BF G S → (∀
    a, a ∉ (Bu (Bu G)) → tf a T (Bu G) = []) → (∀ q a, a ∈ C9 G S q → C5 (tf a T (Bu G)) = C5 (tf a (c1 q) (Al G q))) →
    (∀ q a, a ∈ Wset q → (tf a T (Bu G)).length = C5 (tf a tHat (Bv G S)) + C5 (wf a (c1 q) G[q.1])) → (C5 (Bu Wblks) =
    ∑ q : Fin (C5 G), C5 (Bu (Wsub q))) → (∀ q a, a ∈ Wset q → C5 (wf a (c1 q) G[q.1]) ≤ (Wsub q).flatten.count a ∧ (C5
    (wf a (c1 q) G[q.1])) ≤ C5 (tf a (c1 q) (Wsub q)) + 1) → ((∑ a ∈ S, C5 (tf a T (Bu G))) ≤ (∑ q : Fin (C5 G), ∑ a ∈
    C9 G S q, C5 (tf a (c1 q) (Al G q))) + (∑ a ∈ BF G S, C5 (tf a tHat (Bv G S))) + C5 (Bu Wblks)) ∧ ((∑ a ∈ S, C5 (tf
    a T (Bu G))) ≤ (∑ q : Fin (C5 G), ∑ a ∈ C9 G S q, (tf a (c1 q) (Al G q)).length) + (∑ a ∈ BF G S, C5 (tf a tHat (Bv
    G S))) + (∑ q : Fin (C5 G), ∑ a ∈ Wset q, (tf a (c1 q) (Wsub q)).length) + #(BF G S)) := fun tf wf Wset Wsub Wblks
    hWd hWe hnil hloc hgl hWlen hWbd => by(hv e4 : (∑ a ∈ S, C5 (tf a T (Bu G))) = (∑ q : Fin (C5 G), ∑ a ∈ C9 G S q,
    C5 (tf a (c1 q) (Al G q))) + (∑ a ∈ BF G S, C5 (tf a tHat (Bv G S))) + ∑ q : Fin (C5 G), ∑ a ∈ Wset q, C5 (wf a (c1
    q) G[q.1]) := by(rw [d2 _ (fun a _ ha => by(sp [hnil a ha])), CF]; cg1; ex Bf rfl fun q _ => Bf rfl fun a ha =>
    hloc q a ha; E(rw [← hWe, Finset.sum_biUnion hWd, Finset.sum_biUnion hWd, ← AT]; ex Bf rfl fun q _ => by(rw [← AT];
   ex Bf rfl fun a ha => hgl q a ha))); hv hocc : (∑ q : Fin (C5 G), ∑ a ∈ Wset q, C5 (wf a (c1 q) G[q.1])) ≤ C5 (Bu
    Wblks) := by(rw [hWlen]; ex zfsl fun q _ => zlt (zfsl fun a ha => (hWbd q a ha).1) (q8 _ _)); hv htgt : (∑ q : Fin
    (C5 G), ∑ a ∈ Wset q, C5 (wf a (c1 q) G[q.1])) ≤ (∑ q : Fin (C5 G), ∑ a ∈ Wset q, (tf a (c1 q) (Wsub q)).length) +
    #(BF G S) := by(rw [show (BF G S).card = ∑ q : Fin (C5 G), (Wset
  q).card by rw [← hWe, Finset.card_biUnion hWd], ← AT]; ex zfsl fun q _ => by(rw [Finset.card_eq_sum_ones, ← AT];
  ex zfsl fun a ha => (hWbd q a ha).2)); rw [e4]; ex ⟨zal hocc _, by(hv hh := zal (zal htgt (∑ a ∈ BF G S, C5 (tf a
   tHat (Bv G S)))) (∑ q : Fin (C5 G), ∑ a ∈ C9 G S q, C5 (tf a (c1 q) (Al G q))); rw [CF]; ex zlt hh (CX (by(ac))))⟩)
 hv hD := c8 treeDoveFeathers leftWingFeathers (supFstSet G S) (Ao G) (CS G) e1 e0 (fun a ha => (v7 a T _ ha).1) (fun q
  a ha => by(rw [((g5 a tHat subs G hs hG hmatch).1 q.1 q.isLt (fun q' hq' ha' => Ay Fin.val (c5 q a ha ⟨q', hq'⟩
  ha'))).1, ((c2 q a).1 ha).1])) (fun q a ha => by(hv c9 : a ∈ BF G S := e0 ▸ AU ⟨q, Bn _, ha⟩; ob ⟨qf, ql, c3, d5, d4,
  e6, _⟩ := w0 G S a c9; have : qf = q := by(bn c4; ex Finset.disjoint_left.mp (e1 (Bn qf) (Bn q) c4) e6 ha); sb this;
 rw [((g5 a tHat subs G hs hG hmatch).2 qf.val ql.val qf.isLt ql.isLt c3 d5 d4).1, (c6 a c9).1])) by(unfold
  supFstBlocks; rw [BB, B5, s5]) (fun q a ha => ⟨by(hv h1 := k0 a (c1 q) G[q.1] (hmatch q.1 (hG ▸ q.isLt)).symm; rw [f9
  a (e2 q)] at h1; hv hc : (Ao G q).flatten.count a = G[q.1].flatten.count a := by(rw [supFst, BC, BG]; sp [(Aj
  ha).2.2]); rw [← hc] at h1; ex zlt h1 (CM _ _)), by(rw [← (c2 q a).2.1 ha]; ex f8 a _ _)⟩);
  hv hH := c8 treeHawkFeathers rightWingFeathers (supLstSet G S) (Aq G) (CT G) d9 d8 (fun a ha => (v7 a T _ ha).2) (fun
   q a ha => by(rw [((g5 a tHat subs G hs hG hmatch).1 q.1 q.isLt (fun q' hq' ha' => Ay Fin.val (c5 q a ha ⟨q', hq'⟩
   ha'))).2, ((c2 q a).1 ha).2])) (fun q a ha => by(hv c9 : a ∈ BF G S := d8 ▸ AU ⟨q, Bn _, ha⟩; ob ⟨qf, ql, c3, d5,
   d4, _, e5⟩ := w0 G S a c9; have : ql = q := by(bn c4; ex Finset.disjoint_left.mp (d9 (Bn ql) (Bn q) c4) e5 ha); sb
   this; rw [((g5 a tHat subs G hs hG hmatch).2 qf.val ql.val qf.isLt ql.isLt c3 d5 d4).2, (c6 a c9).2])) by(unfold
   supLstBlocks; rw [BB, B5, s5]) (fun q a ha => ⟨by(hv h1 := a8 a (c1 q) G[q.1] (hmatch q.1 (hG ▸ q.isLt)).symm; rw
   [f9 a (e2 q)] at h1; hv hc : (Aq G q).flatten.count a = G[q.1].flatten.count a := by(rw [supLst, BC, BG]; sp [(Aj
   ha).2.2]); rw [← hc] at h1; ex zlt h1 (CM _ _)), by(rw [← (c2 q a).2.2 ha]; ex a6 a _ _ (hmatch q.1 (hG ▸
   q.isLt)).symm)⟩); ex ⟨hD.1, hH.1, hD.2, hH.2⟩
private def v4 [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) (q : Fin (C5 G)) (x : α) : Bool := BH G q x && BJ G q x
 && (decide (q.1 ∈ treeDoveFeathers x tHat (Bv G S)) || decide (q.1 ∈ treeHawkFeathers x tHat (Bv G S)))
private def y4 [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) (q : Fin (C5 G)) (x : α) : Bool := BH G q x && BJ G q x
 && !(decide (q.1 ∈ treeDoveFeathers x tHat (Bv G S)) || decide (q.1 ∈ treeHawkFeathers x tHat (Bv G S)))
/-- Middle-block occurrences that are feathers of `tHat` in superblock `q`. -/
def supMidFeatherBlocks [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) : List (List (Fin (C5 G) × α)) := (Bt (C5
 G)).flatMap fun q => (G[q.1].map (List.filter (v4 tHat G S q))).map (List.map (q, ·))
/-- Middle-block occurrences that are non-feather ("good") in superblock `q`. -/
def supMidGoodBlocks [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) : List (List (Fin (C5 G) × α)) := (Bt (C5
 G)).flatMap fun q => (G[q.1].map (List.filter (y4 tHat G S q))).map (List.map (q, ·))
/-- Tagged alphabet `(q, a)` of middle feather occurrences in `G`. -/
def supMidFeatherSet [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) : Finset (Fin (C5 G) × α) := (fsu : Finset (Fin
 (C5 G))).biUnion fun q => (S.filter fun x => x ∈ (Bu G[q.1]) ∧ v4 tHat G S q x = true).map ⟨fun x => (q, x), fun _ _
 h => (Prod.mk.inj h).2⟩
/-- Tagged alphabet `(q, a)` of middle non-feather ("good") occurrences in `G`. -/
def supMidGoodSet [C4 α] (tHat : BTree) (G : LLL α) (S : Finset α) : Finset (Fin (C5 G) × α) := (fsu : Finset (Fin (C5
 G))).biUnion fun q => (S.filter fun x => x ∈ (Bu G[q.1]) ∧ y4 tHat G S q x = true).map ⟨fun x => (q, x), fun _ _ h =>
 (Prod.mk.inj h).2⟩
private theorem s0 {a b : α} {P M S : List α} {k : ℕ} (hn : AreNested a b P S) (hM : (aw a b (2 * k)).Sublist M) : (aw
 a b (2 * k + 3)).Sublist (P ++ M ++ S) ∨ (aw b a (2 * k + 3)).Sublist (P ++ M ++ S) := by(hv hev : aw a b (2 * k + 1)
 = aw a b
 (2 * k) ++ [a] := by(rw [altWord_snoc (2 * k) a b]; simp); rc hn with ⟨hP, hS⟩ | ⟨hP, hS⟩; E(left; rw [show aw a b (2 *
 k + 3) = [a, b] ++ (aw a b (2 * k) ++ [a]) from by(rw [← hev]; rfl)]; simpa [A5] using zsa hP (zsa hM ((AR b
  [a]).trans hS))); R(R(right; rw [show aw b a (2 * k + 3) = [b] ++ aw a b (2 * k) ++ [a, b] from by(hv h2 : altWord a
  b (2 * k + 2) = altWord a b (2 * k) ++ [a, b] := by(rw [altWord_snoc (2 * k + 1) a b, hev]; sp [A5]); change b ::
  altWord a b (2 * k + 2) = _; rw [h2]; simp)]; ex zsa (zsa ((zsal [b] [a]).trans hP) hM) hS)))
/-- Pettie (2015) Recurrence 5.2: odd-order `5`-way superblock split into `(s-2)` feathers and `(s-3)` non-feathers. -/
theorem pettie_odd_order_superblock_decomposition [C4 α] {k : ℕ} (hk : 1 ≤ k) (tHat : BTree) (G : LLL α) (S : Finset α)
 (hG : C5 G = DZ tHat) (hB : Br (Bu G)) (hAlt : CA (2 * k + 3) (Bu (Bu G))) (hS : G.flatten.flatten.toFinset ⊆ S) :
 let s := 2 * k + 3
 C5 (Bu (CU G)) = C5 (Bu (supMidFeatherBlocks tHat G S)) + (supMidGoodBlocks tHat G S).flatten.length ∧ (Br
  (supMidFeatherBlocks tHat G S) ∧ CA (s - 2) (supMidFeatherBlocks tHat G S).flatten ∧ C5 (supMidFeatherBlocks tHat G
  S) = C5 (Bu G) ∧ (supMidFeatherBlocks tHat G S).flatten.toFinset ⊆ supMidFeatherSet tHat G S ∧ #(supMidFeatherSet
  tHat G S) ≤ totalFeathers tHat (BF G S) (Bv G S)) ∧ (Br (supMidGoodBlocks tHat G S) ∧ CA (s - 3) (supMidGoodBlocks
  tHat G S).flatten ∧ C5 (supMidGoodBlocks tHat G S) = C5 (Bu G) ∧ (supMidGoodBlocks tHat G S).flatten.toFinset ⊆
  supMidGoodSet tHat G S ∧ #(supMidGoodSet tHat G S) ≤ C5 (Bu (Bv G S))) := by
 it s; hv hs4 : 4 ≤ s := zlt (zbl : 4 ≤ 2 * 1 + 3) (zar (zml 2 hk) 3); hv c4 := AA (zlt (zbl : 3 ≤ 4) hs4) G S hB hAlt
  hS; hv c1 := c4.2.2.2.2.2.2.2.1; hv hmid_card := c4.2.2.2.2.2.2.2.2.2.2; hv c3 : ∀ (q : Fin (C5 G)) (L : List α), C5
  (L.filter (fun x => BH G q x && BJ G q x)) = (L.filter (v4 tHat G S q)).length + C5 (L.filter (y4 tHat G S q)) ∧
  (L.filter (v4 tHat G S q)).Sublist (L.filter (fun x => BH G q x && BJ G q x)) := fun q L => by
  induction L with | nil => ex ⟨rfl, BK []⟩ | cons x xs ih =>
   so [BQ, v4, y4]; bc h1 : BH G q x = true <;> bc h2 : BJ G q x = true <;>
    bc h3 : (decide (q.1 ∈ treeDoveFeathers x tHat (Bv G S)) || decide (q.1 ∈ treeHawkFeathers x tHat (Bv G S))) = true
   · sp [h1, h2, h3, ih.1, ih.2, DF]; rw [Ce]
   · sp [h1, h2, h3, ih.1, ih.2, DF, CF]
   all_goals sp [h1, h2, h3, ih.1, ih.2, DF]
 hv d8 : C5 (Bu (CU G)) = C5 (Bu (supMidFeatherBlocks tHat G S)) + (supMidGoodBlocks tHat G
  S).flatten.length := by(unfold supMidTaggedBlocks supMidFeatherBlocks supMidGoodBlocks; so [BB, B5, map_map_flatten,
  Bm, supMid, BC, s5, ← AT]; ex Bf rfl fun q _ => (c3 q _).1); hv c9 : (supMidFeatherBlocks tHat G S).flatten.Sublist
  (Bu (CU G)) := by(unfold supMidFeatherBlocks supMidTaggedBlocks; so [BB, map_map_flatten, supMid, BC]; suffices ∀ L :
  List (Fin (C5 G)), (L.flatMap fun q => (G[q.1].flatten.filter (v4 tHat G S q)).map (q, ·)).Sublist (L.flatMap fun
  q => (G[q.1].flatten.filter (fun x => BH G q x && BJ G q x)).map (q,
  ·)) from this _; it L; induction L with | nil => ex BK [] | cons q qs ih => ex zsa ((c3 q _).2.map _) ih); hv d5 : ∀
  pred : Fin (C5 G) → α → Bool, Br ((Bt (C5 G)).flatMap fun q => (G[q.1].map (List.filter (pred q))).map (List.map (q,
  ·))) := fun pred b hb => by(rc A7 hb with ⟨q, _, h1⟩; rc Bj h1 with ⟨c, hc, rfl⟩; rc Bj hc with ⟨d, hd, rfl⟩; ex ((hB
  d (Af ⟨G[q.1], zgm q.isLt, hd⟩)).filter _).map fun _ _ h => (Bw h).2); hv e3 : ∀ pred : Fin (C5 G) → α → Bool, ((Bt
   (C5 G)).flatMap fun q => (G[q.1].map (List.filter (pred q))).map (List.map (q, ·))).flatten.toFinset ⊆ (fsu : Finset
   (Fin (C5 G))).biUnion fun q => (S.filter fun x => x ∈ (Bu G[q.1]) ∧ pred q x = true).map ⟨fun x => (q, x), fun _ _
   h => (Bw h).2⟩ := fun pred p hp => by(so [List.mem_toFinset, BB, List.mem_flatMap, map_map_flatten, List.mem_map, BC,
  List.mem_filter] at hp; rc hp with ⟨q, _, x, ⟨hx, c5⟩, rfl⟩; ex AU ⟨q, Bn _, D7 ⟨x, AZ ⟨hS (AW (g6 G ▸ Af ⟨Bu G[q.1],
  List.mem_map.mpr ⟨G[q.1], zgm _, rfl⟩, hx⟩)), hx, c5⟩, rfl⟩⟩); hv h8 : #(supMidFeatherSet tHat G S) ≤ totalFeathers
   tHat (BF G S) (Bv G S) := by(let e4 : Fin (C5 G) × α ↪ α × ℕ := ⟨fun p => (p.2, p.1.val), fun _ _ h => Prod.ext (DX
   (Bw h).2) (Bw
  h).1⟩; hv e7 : (supMidFeatherSet tHat G S).map e4 ⊆ (BF G S).biUnion fun a => (treeDoveFeathers a tHat (Bv G S) ++
   treeHawkFeathers a tHat (Bv G
  S)).toFinset.map ⟨fun i => (a, i), fun _ _ h => (Bw h).2⟩ := fun p hp => by(rc Finset.mem_map.mp hp with ⟨⟨q, x⟩, c6,
  rfl⟩; rc Finset.mem_biUnion.mp c6 with ⟨q', _, hxq'⟩; rc Finset.mem_map.mp hxq' with ⟨y, hy, he⟩; rc Bw he with ⟨rfl,
  rfl⟩; rc Aj hy with ⟨e5, _, c5⟩; so [v4, Bd, Bool.or_eq_true, hasPrevSup, hasNextSup, BN] at c5; rc c5 with ⟨⟨⟨q1, d4,
  d2⟩, ⟨q2, d3, c7⟩⟩, h0⟩; ex AU ⟨y, AZ ⟨e5, q1, q2, lt_trans d4 d3, d2, c7⟩, D7 ⟨q'.val, AW (List.mem_append.mpr h0),
   rfl⟩⟩); rw [← Bq e4]; hv hs1 := (zfcl e7).trans AP; rf hs1.trans ((zfsl fun a _ => ?_).trans (by(rw [AT]; ex
   le_rfl))); rw [Bq, ← B9]; ex List.toFinset_card_le _); hv h7 : #(supMidGoodSet tHat G S) ≤ C5 (Bu (Bv G S)) := by(rf
  zlt (zfcl (t := supMidTaggedSet G S) fun p hp => ?_) (zlt (CE _ _) hmid_card); rc Finset.mem_biUnion.mp hp with ⟨q, _,
  e9⟩; rc Finset.mem_map.mp e9 with ⟨x, hx, rfl⟩; rc Aj hx with ⟨d6, c6, c5⟩; so [y4, Bd] at c5; ex AU ⟨q, Bn _, D7 ⟨x,
  AZ ⟨d6, by(rw [supMid, BC, List.mem_filter]; ex ⟨c6, (Bd _ _).mpr c5.1⟩)⟩, rfl⟩⟩); hv j5 : CA (s - 3) (Bu
   (supMidGoodBlocks tHat G S)) := by(it p1 p2 f2 d7; hv c8 : ∀ (u : Fin (C5 G) × α) (q : Fin (C5 G)), u ∈ ((G[q.1].map
   (List.filter (y4 tHat G S
  q))).map (List.map (q, ·))).flatten → q = u.1 := fun u q hm => by(rw [map_map_flatten, List.mem_map] at hm; rc hm with
  ⟨_, _, he⟩; ex (Bw he).1); hv hs2 : s - 3 + 2 = 2 * (k + 1) := by(ds [s]; rw [B6, nma, nmo]); hv hs3 : 3 ≤ (s - 3) +
   2 := hs2 ▸ zlt (zbl : 3 ≤ 4) (zml 2 (zar hk 1)); ob ⟨e8, e1⟩ := unique_slice_altWord_sublist (m := C5 G) hs3
   (H := fun q => Bu ((G[q.1].map (List.filter (y4 tHat G S q))).map (List.map (q, ·)))) (c8 p1) (c8 p2) by(simpa
   [supMidGoodBlocks, BB] using d7); hv d9 : p1.2 ≠ p2.2 := fun he => f2 (Prod.ext e8 he); let q := p1.1;
   let a := p1.2; let b := p2.2; rw [map_map_flatten] at e1; hv d0 : (aw a b (2 * (k + 1))).Sublist
   (G[q.1].flatten.filter (y4 tHat G S q)) := by(hv hm := List.Sublist.map Prod.snd e1; rw [a2, A0, show (Prod.snd ∘
   fun x : α => (q, x)) = id from funext fun _ => rfl, List.map_id, BC] at hm; rwa [hs2] at hm); hv c2 : ∀ x ∈ [a, b],
   x ∈ (Bu G[q.1]) ∧ x ∈ (Bu ((G.map Bu).take q.1)) ∧ x ∈ ((G.map Bu).drop (q.1 + 1)).flatten ∧ q.1 ∉ treeDoveFeathers
   x tHat (G.map Bu) ∧ q.1 ∉ treeHawkFeathers x tHat (G.map Bu) :=
  fun x hx => by(hv e6 : x ∈ G[q.1].flatten.filter (y4 tHat G S q) := d0.subset by(rw [nma, nmo]; rc A3 hx with rfl |
  c7; { spA }; { rw [AX c7]; spA }); rc Ax e6 with ⟨c6, e0⟩; so [y4, Bd, DH, Bool.or_eq_false_iff, hasPrevSup,
  hasNextSup, BN, AJ] at e0; rc e0 with ⟨⟨⟨q1, d4, d2⟩, ⟨q2, d3, c7⟩⟩, d5, f1⟩; hv d6 : x ∈ BF G S := AZ ⟨hS (AW (g6 G ▸
  Af ⟨Bu G[q.1], List.mem_map.mpr ⟨G[q.1], zgm _, rfl⟩, c6⟩)), q1, q2, lt_trans d4 d3, d2, c7⟩; hv hc := v5 x tHat
   (B₁ := G.map Bu) (B₂ := Bv G S) by(sp [hG]) by(sp [supHatBlocks, hG]) fun _ _ _ => by(sp [supHatBlocks, d6]); ex
   ⟨c6, k9 (by(rw [Bm]; ex q1.isLt)) d4 by(rw [Ba]; ex d2), k7 (by(rw [Bm]; ex q2.isLt)) d3 by(rw [Ba]; ex c7),
   hc.2.2.1.symm ▸ d5, hc.2.2.2.symm ▸ f1⟩); ob ⟨j3, j4, j2, h6, g2⟩ := c2 a B7; ob ⟨j0, j1, h9, h5, g1⟩ := c2 b (Ae a
   B7); hv d1 := btree_lemma43_nested d9 tHat (G.map Bu) q.1 (by(rw [Bm]; ex q.isLt)) by(sp [hG]) by(rw [Ba]; ex j3)
   by(rw [Ba]; ex j0) j4 j2 j1 h9 h6 g2 h5 g1; hv e2 : Bu ((G.map Bu).take q.1) ++ Bu G[q.1] ++ Bu ((G.map Bu).drop
   (q.1 + 1)) = Bu (Bu G) := by(hv h3 : G.map Bu = (G.map Bu).take q.1 ++ ((G.map Bu)[q.1]'bS :: (G.map Bu).drop (q.1 +
   1)) := by(rw [← AF]; ex (AY q.1 _).symm); hv h4 := Ay Bu h3; so [Az, A4, Ba, g6] at h4; rw [h4, A5]); rc s0 d1
  (d0.trans At) with hb | hb; ex hAlt a b d9 (e2 ▸ hb); ex hAlt b a d9.symm (e2 ▸ hb)); ex ⟨d8, ⟨d5 _, c1.sublist c9,
  flatMap_finRange_length_eq G _ (fun _ => bS), e3 _, h8⟩, ⟨d5 _, j5, flatMap_finRange_length_eq G _ (fun _ => bS), e3
   _, h7⟩⟩
private theorem g7 {G : LLL α} (A C M : ℕ) {f cF : Fin (C5 G) → ℕ} (hf : ∀ q : Fin (C5 G), f q ≤ A * (cF q + C * (C5
 G[q.1] - 1))) (hs : (∑ q : Fin (C5 G), (C5 G[q.1] - 1)) ≤ M) : (∑ q : Fin (C5 G), f q) ≤ A * ((∑ q : Fin (C5 G), cF q)
 + C * M) := by(hv h1 := zfsl fun q (_ : q ∈ fsu) => (by(hv h := hf q; rw [nma, ← nms] at h; ex h): f q ≤ A * cF q + A
 * C * (C5 G[q.1] - 1)); rw [AT, nat_sum_mul_left, nat_sum_mul_left] at h1; rw [nma A, ← nms]; ex zlt h1 (zal (zml _
 hs) _))
/-- Balanced power-of-`2` split binary tree on `m` leaves (`1 ≤ m ≤ 2 ^ j`). -/
def balBTree : ℕ → ℕ → BTree
 | 0, _ => .leaf | j + 1, m => if m ≤ 2 ^ j then balBTree j m else .bin (balBTree j (2 ^ j)) (balBTree j (m - 2 ^ j))
private theorem v9 : ∀ (j m : ℕ), 1 ≤ m → m ≤ 2 ^ j → DZ (balBTree j m) = m
 | 0, m, h1, h2 => by(rw [balBTree, BTree.leafCount]; rw [Nat.pow_zero] at h2; ex (CV h2 h1).symm)
 | j + 1, m, h1, h2 => by(so [balBTree]; bc h : m ≤ 2 ^ j; R(sor [h]; ex v9 j m h1 h); R(sor [h, BTree.leafCount];
 hv hp : 1 ≤ 2 ^ j := zop j 2 (zbt); hv h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by(rw [BL, Nat.mul_two]); rw [v9 j (2 ^ j)
  hp (le_refl _), v9 j (m - 2 ^ j) (Cs (DO h)) (Cy (h2j ▸ h2)), CN (Nat.le_of_not_ge h)]))
private def x5 (W m : ℕ) : List ℕ := Be (m / W) W ++ if m % W = 0 then [] else [m % W]
private theorem q7 {β : Type*} {W : ℕ} (hW : 1 ≤ W) : ∀ (k : ℕ) (L : List β), C5 L ≤ k * W → let G := y5 W k L
 (Bu G) = L ∧ G.map C5 = x5 W (C5 L) ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ (1 ≤ C5 L → 1 ≤ C5 G ∧ W * (C5 G - 1) ≤
  C5 L - 1)
 | 0, L, h => by(rw [Nat.zero_mul] at h; have : L = [] := AC (Cg h); sb this; sp [y5, x5])
 | _ + 1, [], _ => by(sp [y5, x5])
 | k + 1, x :: xs, h => by(set L := x :: xs with hLd; hv c4 : 1 ≤ C5 L := by(sp [hLd]); bc c1 : C5 L ≤ W; E(hv hG : y5 W
  (k + 1) L = [L] := by(rw [hLd]; change L.take W :: y5 W k (L.drop W) = [L]; rw [AM c1, DL c1]; cases k <;> rfl);
  dsimp only; rw [hG]; rf ⟨bS, ?_, fun g hg => by(simp at hg; sb hg; ex ⟨c4, c1⟩), fun _ => ⟨bS, bS⟩⟩; unfold x5; bc c2
   : C5 L = W; E(sp [c2, Nat.div_self hW, Nat.mod_self]); E(hv hlt : C5 L < W := CJ c1 c2; rw [Nat.div_eq_of_lt hlt,
   Nat.mod_eq_of_lt hlt]; sp [CW c4])); E(R(hv hWle : W ≤ C5 L := DO c1 |>.le; hv hd : C5 (L.drop W) = C5 L - W := BY;
  hv ih := q7 hW k (L.drop W) (by(rw [hd]; ex Cy (Nat.succ_mul k W ▸ h))); hv hG : y5 W (k + 1) L = L.take W :: y5 W k
   (L.drop W) := by(rw [hLd]; rfl); dsimp only; rw [hG]; rf ⟨by(sp [ih.1, AY]), ?_, ?_, fun _ => ?_⟩; E(so [BT, AO
   hWle, ih.2.1, hd, x5, Nat.div_eq_sub_div hW hWle, Nat.mod_eq_sub_mod hWle, List.replicate_succ, BU]); E(it g hg;
   rc A3 hg
  with rfl | hg'; E(rw [AO hWle]; ex ⟨hW, le_refl W⟩); E(ex ih.2.2.1 g hg')); E(R(ob ⟨hpos, c3⟩ := ih.2.2.2 (by(rw [hd];
  ex Cs (CQ c1))); rf ⟨bS, ?_⟩; rw [BX, B6]; rw [hd] at c3; rw [← CH hpos, CD _ 1, nma, nmo]; hv c3' : W + W * (C5 (y5
   W k (L.drop W)) - 1) ≤ W + (C5 L - W - 1) := zal c3 W; rw [Nat.sub_right_comm (C5 L) W 1, CN (CI (CQ c1))] at c3';
   ex c3')))))
private theorem y3 {β : Type*} {W : ℕ} (hW : 1 ≤ W) (L : List β) : let G := cL W L
 (Bu G) = L ∧ G.map C5 = x5 W (C5 L) ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ (1 ≤ C5 L → 1 ≤ C5 G ∧ W * (C5 G - 1) ≤
  C5 L - 1) := q7 hW (C5 L) L (zrm (C5 L) hW)
private theorem a1 {β : Type*} {W Q : ℕ} (hW : 1 ≤ W) (L : List β) (hle : C5 L ≤ W * Q) : C5 (cL W L) ≤ Q := by(bc hL :
 C5 L = 0; R(have : L = [] := AC hL; sb this; sp [chunkList, y5]); R(ob ⟨hpos, hWle⟩ := (y3 hW L).2.2.2 (Cd hL); hv hlt
 : W * (C5 (cL W L) - 1) < W * Q := Ca hWle (BE (Nat.sub_lt (Cd hL) Nat.one_pos) hle); rw [← CH hpos]; ex
 Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)))
/-- Parameterized Ackermann derivation tree `ackTree c i j m` depending only on `(c, i, j, m)`. -/
def ackTree (c : ℕ) : ℕ → ℕ → ℕ → BTree
 | 0, j, m => balBTree (c * (j + 1)) m | _ + 1, 0, m => balBTree c m
 | i + 1, j + 1, m =>
  let w := ackP (i + 1) j; let W := w ^ c; if m ≤ W then ackTree c (i + 1) j m
  else let lens := x5 W m; composeTree (ackTree c i (w - 1) lens.length) (lens.map (ackTree c (i + 1) j))
private theorem f0 {c : ℕ} (hc : 1 ≤ c) : ∀ (i j m : ℕ), 1 ≤ m → m ≤ (ackP i j) ^ c → DZ (ackTree c i j m) = m
 | 0, j, m, h1, h2 => by(so [ackTree]; apply v9 (c * (j + 1)) m h1; rw [C8, ← Nat.pow_mul, BP] at h2; ex h2)
 | _ + 1, 0, m, h1, h2 => by(so [ackTree]; apply v9 c m h1; simpa [ackP_succ_zero] using h2)
 | i + 1, j + 1, m, h1, h2 => by(so [ackTree]; let w := ackP (i + 1) j; let W := w ^ c; hv hw2 : 2 ≤ w := C3 (i + 1) j;
  hv c3 : 1 ≤ W := zop c w (BE (zbt : 0 < 2) hw2); bc c1 : m ≤ W; E(change DZ (if m ≤ W then ackTree c (i + 1) j m else
   _) = m; sor [c1]; ex f0 hc (i + 1) j m h1 c1); E(change DZ (if m ≤ W then ackTree c (i + 1) j m else _) = m; sor
   [c1]; hv hp := y3 c3 (Be m ()); hv c2 : C5 (cL W (Be m ())) = C5 (x5 W m) := by(smu Ay C5 hp.2.1); hv hQ : (x5 W
   m).length ≤ (ackP i (w - 1)) ^ c := by(rw [← c2]; apply a1 c3 _; so [DS]; simpa [BW, BO, w, W] using h2); hv c4 : 1
   ≤ C5 (x5 W m) := by(rw [← c2]; ex (hp.2.2.2 by(rw [DS]; ex h1)).1); rw [x9 _ _ by(rw [Bm, f0 hc i (w - 1) _ c4 hQ]),
   A0]; hv c5 : (x5 W m).map (DZ ∘ ackTree c (i + 1) j) = x5 W m := by((conv_rhs => rw [← List.map_id (x5 W m)]); rf
   List.map_congr_left fun l hl
  => ?_; hv hm : l ∈ (cL W (Be m ())).map C5 := by(rw [hp.2.1]; smu hl); rc Bj hm with ⟨g, hg, rfl⟩; ob ⟨g1, g2⟩ :=
  hp.2.2.1 g hg; ex f0 hc (i + 1) j g.length g1 g2); rw [c5]; hv hs := Ay List.sum hp.2.1; rw [← Ar, hp.1] at hs; smu
   hs.symm))
private theorem s9 [C4 α] (B : LL α) (S : Finset α) (c1 : B ≠ []) (hle : C5 B ≤ 2) : totalDoveFeathers (balBTree 1 (C5
 B)) S B = 0 ∧ totalHawkFeathers (balBTree 1 (C5 B)) S B = 0 := by(hv hp := zlp c1; hv hc : C5 B = 1 ∨ C5 B =
 2 := hle.eq_or_lt.elim Or.inr fun hlt => Or.inl (CV
 (D5 hlt) hp); rc hc with h | h <;> sp [h, balBTree, totalDoveFeathers, totalHawkFeathers, treeDoveFeathers,
 treeHawkFeathers, leftWingFeathers, rightWingFeathers])
private theorem x7 : ∀ n : ℕ, 2 * C7 n 2 = n * (n - 1)
 | 0 => rfl | 1 => rfl
 | n + 2 => by(hv ih := x7 (n + 1); rw [B6] at ih; rw [Am (n + 1) 1, Ak, nma, ih, rf0 n + 2 - 1 = n + 1, BP 2 (n + 1),
  ← nma, CD 2 n, BP])
private theorem m1 (j k : ℕ) (hk : 1 ≤ k) : j ^ k + j ^ (k - 1) ≤ (j + 1) ^ k := by(ob ⟨k',
 rfl⟩ := Nat.exists_eq_succ_of_ne_zero (CW hk); rw [rf0 k'.succ - 1 = k', BL j k', BL (j + 1) k', ← Nat.mul_succ]; ex
 zmr (j + 1) (zpl (CL j) k'))
private theorem o9 [C4 α] {j s : ℕ} (hs : 4 ≤ s) (B : LL α) (S : Finset α) (hB : Br B) (d4 : CA s (Bu B)) (hS :
 B.flatten.toFinset ⊆ S) (c9 : ¬ (C5 B) ≤ 2 ^ j) (hlen : C5 B ≤ 2 ^ (j + 1)) : let C₀ := B.take (2 ^ j);
 let C₁ := B.drop (2 ^ j); let G : LLL α := [C₀, C₁]
 let t0 := balBTree j C₀.length; let t1 := balBTree j C₁.length; let q0 : Fin (C5 G) := ⟨0, zbt⟩;
 let q1 : Fin (C5 G) := ⟨1, zbt⟩
 C₀.length = 2 ^ j ∧ C₁.length = C5 B - 2 ^ j ∧ 1 ≤ C₁.length ∧ C₁.length ≤ 2 ^ j ∧ C5 (Al G q0) = C₀.length ∧ (C5 (Al
  G q1)) = C₁.length ∧ C5 (Ao G q0) = C₀.length ∧ C5 (Aq G q1) = C₁.length ∧ #(BF G S) + (C9 G S q0).card + #(C9 G S
  q1) ≤ #S ∧ ((Al G q0) ≠ [] ∧ Br (Al G q0) ∧ CA s (Bu (Al G q0)) ∧ (Al G q0).flatten.toFinset ⊆ C9 G S q0) ∧ ((Al G
  q1) ≠ [] ∧ Br (Al G q1) ∧ CA s (Bu (Al G q1)) ∧ (Al G q1).flatten.toFinset ⊆ C9 G S q1) ∧ ((Ao G q0) ≠ [] ∧ Br (Ao G
  q0) ∧ CA (s - 1) (Bu (Ao G q0)) ∧ (Ao G q0).flatten.toFinset ⊆ BF G S ∧ (Ao G q0).flatten.toFinset ⊆ supFstSet G S
  q0) ∧ ((Aq G q1) ≠ [] ∧ Br (Aq G q1) ∧ CA (s - 1) (Bu (Aq G q1)) ∧ (Aq G q1).flatten.toFinset ⊆ BF G S ∧ (Aq G
  q1).flatten.toFinset ⊆ supLstSet G S q1) ∧ #(supFstSet G S q0) = #(BF G S) ∧ #(supLstSet G S q1) = #(BF G S) ∧
  (totalDoveFeathers (balBTree (j + 1) (C5 B)) S B ≤ totalDoveFeathers t0 (C9 G S q0) (Al G q0) + totalDoveFeathers t1
  (C9 G S q1) (Al G q1) + C5 (Bu (Ao G q0)) ∧ totalHawkFeathers (balBTree (j + 1) (C5 B)) S B ≤ totalHawkFeathers t0
  (C9 G S q0) (Al G q0) + totalHawkFeathers t1 (C9 G S q1) (Al G q1) + (Aq G q1).flatten.length ∧ totalDoveFeathers
  (balBTree (j + 1) (C5 B)) S B ≤ totalDoveFeathers t0 (C9 G S q0) (Al G q0) + totalDoveFeathers t1 (C9 G S q1) (Al G
  q1) + totalDoveFeathers t0 (supFstSet G S q0) (Ao G q0) + #(BF G S) ∧ totalHawkFeathers (balBTree (j + 1) (C5 B)) S B
  ≤ totalHawkFeathers t0 (C9 G S q0) (Al G q0) + totalHawkFeathers t1 (C9 G S q1) (Al G q1) + totalHawkFeathers t1
  (supLstSet G S q1) (Aq G q1) + #(BF G S)) := by
 let C₀ := B.take (2 ^ j); let C₁ := B.drop (2 ^ j); let G : LLL α := [C₀, C₁]; let t0 := balBTree j
  C₀.length; let t1 := balBTree j C₁.length; let q0 : Fin (C5 G) := ⟨0, zbt⟩; let q1 : Fin (C5 G) := ⟨1, zbt⟩; hv hjlt
   : 2 ^ j < C5 B := CQ c9
 hv c7 : Bu G = B := by(dsimp only [G, C₀, C₁]; rw [A4, A4, List.flatten_nil, Bk, AY]); hv d9 : C₀.length = 2 ^ j := AO
  hjlt.le; hv d7 : C₁.length = C5 B - 2 ^ j := BY; hv hp : 1 ≤ 2 ^ j := zop j 2 (zbt); hv c3 : C₁.length ≤ 2 ^
  j := by(rw [d7]; ex Cy (by(rw [BL, Nat.mul_two] at hlen; ex hlen)));
  hv d3 : balBTree (j + 1) (C5 B) = composeTree (.bin .leaf .leaf) [t0, t1] := by(unfold balBTree; rw
   [ite_eq_right_iff.mpr fun h => Ck h c9]; dsimp only [t0, t1, composeTree, BTree.leafCount, List.take, List.drop,
   List.headD]; rw [d9, d7]); hv hm : ∀ (q : ℕ) (h : q < DZ (BTree.bin .leaf .leaf)), (DZ (([t0, t1] : List
   BTree)[q]'by(sK at h; ex h))) = (C5 (G[q]'by(so [G, BTree.leafCount] at h; ex h))) :=
  fun q h => by(sK at h; rc (D5 h).eq_or_lt with hq1 | hq0; R(sb hq1; ex v9 j C₁.length (d7 ▸ Cs hjlt) c3); R(have : q =
  0 := Ch hq0; subst this; ex v9 j C₀.length (d9 ▸ hp) (d9 ▸ le_refl _))); hv c1 := AA (zlt (zbl) hs) G S (c7.symm ▸
   hB) (c7 ▸ d4) (c7 ▸ hS); hv d1 := x8 G S (c7 ▸ hS); hv c6 := composeTree_totalFeathers_bounds (.bin .leaf .leaf)
   [t0, t1] G S (c7.symm ▸ hB) rfl rfl hm; rw [← d3, c7] at c6; dsimp only at c6; hv d2 : totalDoveFeathers (.bin .leaf
   .leaf) (BF G S) (Bv G S) = 0 ∧ totalHawkFeathers (.bin .leaf .leaf) (BF G S) (Bv G S) = 0 := by(sp
   [totalDoveFeathers, totalHawkFeathers, treeDoveFeathers, treeHawkFeathers, leftWingFeathers, rightWingFeathers]);
   hv hnq1 : ∀ x, ¬ BJ G q1 x = true := fun x h => by(so
  [hasNextSup, BN] at h; rc h with ⟨qb, hqb, _⟩; eK (Ca hqb qb.isLt) (D3 _)); hv hnq0 : ∀ x, ¬ BH G q0 x = true :=
  fun x h => by(so [hasPrevSup, BN] at h; rc h with ⟨qa, hqa, _⟩; ex Cb _ hqa); hv c5 : Bu (CS G) = Bu (Ao G q0) :=
  by(unfold supFstBlocks; rw [BB, (rfl : Bt (C5 G) = [q0, q1])]; hv hn : Bu (Ao G q1) = [] := by(rw [supFst, BC,
   List.filter_eq_nil_iff]; it x hx; so [Bd]; it h1; ex hnq1 x h1.2); change (Bu (Ao G q0)) ++ (Bu (Ao G q1) ++ []) =
   _; rw [hn, Bk, Bk]); hv c4 : Bu (CT G) = Bu (Aq G q1) := by(unfold supLstBlocks; rw [BB, (rfl : Bt (C5 G) = [q0,
   q1])]; hv hn : Bu (Aq G q0) = [] := by(rw [supLst, BC, List.filter_eq_nil_iff]; it x hx; so [Bd]; it h1; ex hnq0 x
   h1.1); change (Bu (Aq G q0)) ++ (Bu (Aq G q1) ++ []) = _; rw [hn, Bl, Bk]); hv d0 : supFstSet G S q1 =
   ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by(so [supFstSet, BI, Bd] at hx; ex hnq1 x hx.2.2.2); hv c8 :
   supLstSet G S q0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by(so [supLstSet, BI, Bd] at hx; ex hnq0 x
   hx.2.2.1);
 hv c2 : ∀ f : Fin (C5 G) → ℕ, (∑ q : Fin (C5 G), f q) = f q0 + f q1 := fun f => by(hv hu : (fsu : Finset (Fin (C5 G)))
  = {q0, q1} := by(ext ⟨k, hk⟩; so [Bn, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, q0, q1, true_iff];
  so [G] at hk; rc (D5 hk).eq_or_lt with rfl | h0; ex Or.inr rfl; ex Or.inl (Ch h0)); rw [hu, Finset.sum_pair (zfn (zbt)
  (zbt) rfl)]); hv d6 := d1.2.1; hv d5 := d1.2.2; hv d8 := c1.2.2.1; rw [c2] at d6 d5 d8; rw [d0, Finset.card_empty,
   Cr] at d6; rw [c8, Finset.card_empty, Cl] at d5; hv e1 := c6.1; hv e2 := c6.2.1; hv e3 := c6.2.2.1;
   hv e4 := c6.2.2.2;
 rw [c2, d2.1, c5] at e1; rw [c2, d2.2, c4] at e2; rw [c2, c2, d2.1, d0, show totalDoveFeathers _ ∅ _ = 0
  from Finset.sum_empty] at e3; rw [c2, c2, d2.2, c8, show totalHawkFeathers _ ∅ _ = 0 from Finset.sum_empty] at e4;
  dsimp only [q0, q1, List.getElem_cons_zero, List.getElem_cons_succ] at e1 e2 e3 e4; hv hC1p : 1 ≤ C₁.length := d7 ▸
  Cs hjlt; hv hCard : #(BF G S) + #(C9 G S q0) + #(C9 G S q1) ≤ #S := by(dsimp only [G, q0, q1, C₀, C₁] at d8 ⊢; rw
  [CF]; ex d8); ex ⟨d9, d7, hC1p, c3, Bm _, Bm _, Bm _, Bm _, hCard, ⟨znn (by(ds [supLoc, G, q0]; rw [Bm, d9]; ex hp)),
  (c1.2.1 q0).1, (c1.2.1 q0).2.1, (c1.2.1 q0).2.2.2⟩, ⟨znn (by(ds [supLoc, G, q1]; rw [Bm, BY]; ex Cs hjlt)), (c1.2.1
  q1).1, (c1.2.1 q1).2.1, (c1.2.1 q1).2.2.2⟩, ⟨znn (by(ds [supFst, G, q0]; rw [Bm, d9]; ex hp)), fun b hb =>
  c1.2.2.2.1.1 b (Ag ⟨q0, DP q0, hb⟩), by(simpa [c5, G, q0, C₀] using c1.2.2.2.1.2.1), by(simpa [c5, G, q0, C₀]
  using c1.2.2.2.1.2.2.2), (d1.1 q0).1⟩, ⟨znn (by(ds [supLst, G, q1]; rw [Bm, BY]; ex Cs hjlt)), fun b hb =>
  c1.2.2.2.2.1.1 b (Ag ⟨q1, DP q1, hb⟩), by(simpa [c4, G, q1, C₁] using c1.2.2.2.2.1.2.1), by(simpa [c4, G, q1, C₁]
  using c1.2.2.2.2.1.2.2.2), (d1.1 q1).2⟩, d6, d5, ⟨by(simpa [G, q0, q1, t0, t1, C₀, C₁, Cr] using e1), by(simpa [G,
  q0, q1, t0, t1, C₀, C₁, Cr] using e2), by(simpa [G, q0, q1, t0, t1, C₀, C₁, Cr] using e3), by(simpa [G, q0, q1, t0,
  t1, C₀, C₁, Cl] using e4)⟩⟩
private theorem g9_step {T T0 T1 F loc0 loc1 gs S j0 j1 jp b0 b1 bF bm : ℕ} (he : T ≤ T0 + T1 + F) (h0 : T0 ≤ loc0 + j0
 * b0) (h1 : T1 ≤ loc1 + j0 * b1) (hf : F ≤ gs + j1 * bF) (hl : loc0 + loc1 + gs ≤ S) (hFb : bF ≤ b0 + b1) (hj : (j0 +
 j1) * (b0 + b1) ≤ jp * bm) : T ≤ S + jp * bm := by(rf zlt he (zlt (CB (CB h0 h1) hf) ?_); hv hre : loc0 + j0 * b0 +
 (loc1 + j0 * b1) + (gs + j1 * bF) = (loc0 + loc1 + gs) + (j0 * b0 + j0 * b1 + j1 * bF) := by(ac); rw [hre, ← nma j0 b0
 b1]; ex CB hl (zlt (zal (zml j1 hFb) _) (nam j0 j1 (b0 + b1) ▸ hj)))
private theorem hb_split_sum {B : List α} {k : ℕ} (hk : k < C5 B) (hk1 : 1 ≤ k) : (C5 (B.take k)) - 1 + (C5 (B.drop k)
 - 1) ≤ C5 B - 1 := by(rw [AO hk.le, BY]; hv hp2 : 1 ≤ C5 B - k := Cs hk; rw [← Nat.sub_add_comm hk1, ← D1 hp2 k, CN
 hk.le, CY]; ex Nat.sub_le_sub_left (zbl) (C5 B))
private theorem g9 : ∀ (j : ℕ), 1 ≤ j → ∀ (s : ℕ), 4 ≤ s → ∀ {α : Type*} [C4 α] (B : LL α) (S : Finset α), B ≠ [] → Br
 B → CA s (Bu B) → B.flatten.toFinset ⊆ S → C5 B ≤ 2 ^ j → totalDoveFeathers (balBTree j (C5 B)) S B ≤ 2 ^ (s - 2) * #S
 + j ^ (s - 2) * (C5 B - 1) ∧ totalHawkFeathers (balBTree j (C5 B)) S B ≤ 2 ^ (s - 2) * #S + j ^ (s - 2) * (C5 B - 1)
 | 0, h => Ck h (znle rfl)
 | j + 1, _ => by(bc c8 : j = 0; R(R(sb c8; intro s _ α _ B S hne _ _ _ hle; ob ⟨d, h⟩ := s9 B S hne (Co 2 ▸ hle);
 rw [d, h]; ex ⟨Cn _, Cn _⟩)); R(hv hj1 : 1 ≤ j := Cd c8; hv ih := g9 j hj1; intro s hs α _ B S hne hB halt hS hlen;
  bc hh : C5 B ≤ 2 ^ j; E(R(sor [balBTree, hh]; ob ⟨hd, hk⟩ := ih s hs B S hne hB halt hS hh; hv hm := zpl (CL j) (s -
  2); ex ⟨zlt hd (zal (zmr _ hm) _), zlt hk (zal (zmr _ hm) _)⟩)); E(ob ⟨c6, _, _, c1, c4, c3, c5, hl1', _, p0, p1, pf,
  pl, _, _, e1, e2, _⟩ := o9 hs B S hB halt hS hh hlen; hv hs2 : 2 ≤ s - 1 := CI (zlt (zbl) hs); hv l0 := ih s hs _ _
  p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 (c4 ▸ c6.le); hv l1 := ih s hs _ _ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 (c3 ▸ c1); hv fb := AE
  (s - 1) hs2 j hj1 _ _ pf.1 pf.2.1 pf.2.2.1 pf.2.2.2.1 (c5 ▸ c6.le); hv lb := AE (s - 1) hs2 j hj1 _ _ pl.1 pl.2.1
  pl.2.2.1 pl.2.2.2.1 (hl1' ▸ c1); rw [c4] at l0; rw [c3] at l1; rw [c5, CY, CY] at fb; rw [hl1', CY, CY] at lb;
  hv c2 := m1 j (s - 2) (CI (zlt (zbl) hs)); rw [CY] at c2; hv c7 := zmm c2 (hb_split_sum (CQ hh) (zop j 2 (zbt)));
  hv hnl : 2 ^ (s - 2) * #(C9 [B.take (2 ^ j), B.drop (2 ^ j)] S ⟨0, zbt⟩) + 2 ^ (s - 2) * #(C9 [B.take (2 ^ j), B.drop
  (2 ^ j)] S ⟨1, zbt⟩) + 2 ^ (s - 2) * #(BF [B.take (2 ^ j), B.drop (2 ^ j)] S) ≤ 2 ^ (s - 2) * #S := by(rw [← nma, ←
  nma]; apply zml _; ex zlt (CX (by(ac))) (o9 hs B S hB halt hS hh hlen).2.2.2.2.2.2.2.2.1); ex ⟨g9_step e1 l0.1 l1.1
  fb hnl (CG _ _) c7, g9_step e2 l0.2 l1.2 lb hnl (CE _ _) c7⟩)))
private theorem a0_step {T H T0 H0 T1 H1 F L loc0 loc1 gs S j3 j2 jp b0 b1 bm : ℕ} (he1 : T ≤ T0 + T1 + F + gs) (he2 :
 H ≤ H0 + H1 + L + gs) (hl0 : T0 + H0 ≤ 10 * loc0 + j3 * b0) (hl1 : T1 + H1 ≤ 10 * loc1 + j3 * b1) (hfd : F ≤ 4 * gs +
 j2 * b0) (hlh : L ≤ 4 * gs + j2 * b1) (hsum : gs + loc0 + loc1 ≤ S) (hml : (j3 + j2) * (b0 + b1) ≤ jp * bm) : T + H ≤
 10 * S + jp * bm := by(hv hs1 : T + H ≤ (T0 + H0) + (T1 + H1) + (F + L) + (gs + gs) := zlt (CB he1 he2) (CX (by(ac)));
hv hs2 := CB (CB (CB hl0 hl1) (CB hfd hlh)) (le_refl (gs + gs)); rw [show 10 * loc0 + j3 * b0 + (10 * loc1 + j3 * b1) +
 (4 * gs + j2 * b0 + (4 * gs + j2 * b1)) + (gs + gs) = 10 * (gs + loc0 + loc1) + (j3 + j2) * (b0 + b1) from by(rwf (10
 : ℕ) => 4 + 4 + 1 + 1; so [nma, nam, nom]; ac_rfl)] at hs2; ex zlt hs1 (zlt hs2 (CB (zml 10 hsum) hml)))
private theorem a0 {α : Type*} [C4 α] : ∀ (j : ℕ), 1 ≤ j → ∀ (B : LL α) (S : Finset α), B ≠ [] → Br B → CA 5 (Bu B) →
 B.flatten.toFinset ⊆ S → C5 B ≤ 2 ^ j → totalFeathers (balBTree j (C5 B)) S B ≤ 10 * #S + j ^ 3 * (C5 B - 1)
 | 0, h, _, _, _, _, _, _, _ => Ck h (znle rfl)
 | j + 1, _, B, S, hne, hB, halt, hS, hlen => by(bc hj0 : j = 0; R(sb hj0; ob ⟨d, h⟩ := s9 B S hne (Co 2 ▸ hlen); unfold
  totalFeathers; rw [d, h]; ex Cn _); R(hv hj1 : 1 ≤ j := Cd hj0; hv ih := a0 (α := α) j hj1; hv ih4 := g9 j hj1 4
   (zbl) (α := α); bc hh : C5 B ≤ 2 ^ j; E(sor [balBTree, hh]; ex zlt (ih B S hne hB halt hS hh) (zal (zmr _ (zpl (CL
   j) 3)) _)); E(ob ⟨hC0, _, _, hC1le, hl0, hl1, hf0, hl1', hal, p0, p1, pf, pl, d6, d5, _, _, e3, e4⟩ := o9 (zbl) B S
   hB halt hS hh hlen; hv l0 := ih _ _ p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 (hl0 ▸ hC0.le); hv l1 := ih _ _ p1.1 p1.2.1
   p1.2.2.1 p1.2.2.2 (hl1 ▸ hC1le); hv fd := (ih4 _ _ pf.1 pf.2.1 pf.2.2.1 pf.2.2.2.2 (hf0 ▸ hC0.le)).1; hv lh := (ih4
   _ _ pl.1 pl.2.1 pl.2.2.1 pl.2.2.2.2 (hl1' ▸ hC1le)).2; rw [hl0] at l0; rw [hl1] at l1; rw [hf0, d6] at fd; rw [hl1',
   d5] at lh; unfold totalFeathers at l0 l1 ⊢; ex a0_step e3 e4 l0 l1 fd lh hal (zmm (m1 j 3 (zbl)) (hb_split_sum (CQ
   hh) (zop j 2 (zbt)))))))
/-- Pettie (2015) Lemma 5.3 length multiplier `μ_{s, i}` (`0`-indexed `i`, `ip = i + 1`). -/
def muP (s i : ℕ) : ℕ := let ip := i + 1; if s ≤ 1 then 1 else if s = 2 then 2 else if s = 3 then if i = 0 then 4 else
 3 * ip else let t := (s - 2) / 2
  if s % 2 = 0 then 2 ^ C7 (ip + t + 3) t - 3 * (2 * (ip + t + 1)) ^ t
  else 3 * 2 ^ t * (ip + t + 1) ^ (t + 1) * 2 ^ C7 (ip + t + 3) t
/-- Pettie (2015) Lemma 5.3 feather multiplier `ν_{s, i}` (`0`-indexed `i`, odd `s ≥ 5`). -/
def nuP (s i : ℕ) : ℕ := let ip := i + 1; let t := (s - 2) / 2; 4 * 2 ^ C7 (ip + t + 3) t
private theorem x4 : ∀ n : ℕ, n ≤ 2 ^ n | 0 => Cn 1 | n + 1 => by(rw [BL, Nat.mul_two]; ex CB (x4 n) (zop n 2 (zbt)))
private theorem u7 : ∀ (n k : ℕ), 2 ≤ k → k + 2 ≤ n → C7 n 2 ≤ C7 n k
 | 0, _, _, h => Ck h (CK (zbt)) | _ + 1, 0, h, _ | _ + 1, 1, h, _ => Ck h (CK (zbt)) | _ + 1, 2, _, _ => le_refl _
 | n + 1, k + 3, _, hkn => by
  hv hle4 : k + 4 ≤ n := Cw hkn; hv hk3 : k + 3 ≤ n - 1 := CI hle4; bc ht : k + 3 = n - 1
  · R(hv hle : k + 3 ≤ n + 1 := zlt hk3 (zlt (CM _ _) (CL _)); hv h1n : 1 ≤ n := zlt (zbl : 1 ≤ 4) (zlt (CE 4 k) hle4);
    hv hn2 : n + 1 - (n - 1) = 2 := by(nth_rw 1 [← CH h1n]; rw [CF, DC]); rw [← Nat.choose_symm hle, ht, hn2])
  · hv hs : ∀ m, k + 4 ≤ m → C7 m 1 ≤ C7 m (k + 3) := fun m => by(induction m with
   | zero => it hm; eK hm (CK (zbt))
   | succ m ih => ex fun hm => if h1 : k + 3 = m then by(rw [h1, Nat.choose_succ_self_right m, Ak]) else by(hv hk4m :
    k + 4 ≤ m := CJ (Cw hm) h1; rw [Am m (k + 2), Ak, rf0 (k + 2).succ = k + 3, CD m 1]; ex CB (Nat.choose_pos (zlt (CG
     (k + 2) 2) hk4m)) (by(hv hi2 := ih hk4m; rw [Ak] at hi2; ex hi2)))); hv hres := hs n hle4; rw [Ak] at hres; rw [Am
     n (k + 2), Am n 1, Ak, rf0 Nat.succ 1 = 2, rf0 (k + 2).succ = k + 3, CD n]; ex CB (u7 n (k + 2) (CE 2 k) hle4) hres
private theorem f3_base (ip : ℕ) (hip : 2 ≤ ip) : 2 + 3 + 2 * (ip + 2) ≤ C7 (ip + 2 + 2) 2 := by(ob ⟨m,
 rfl⟩ := Nat.exists_eq_add_of_le hip; hv hc := x7 (m + 6); rwf m + 6 - 1 => m + 5 at hc; rf CO ?_ (CC 1); rw [rfa 2 + m
 + 2 + 2 = m + 6, show 2 + 3 + 2 * (2 + m + 2) = 2 * m + 13 from by(rw [nma, nma]; rw [show 2 + 3 + (2 * 2 + 2 * m + 2
 * 2) = 2 * m + 13 from by(rwf (13 : ℕ) => 2 + 3 + (2 * 2 + 2 * 2); ac_rfl)]), hc]; rw [show 2 * (2 * m + 13) = 4 * m +
 26 from by(rw [nma, ← nms])]; rw [show (m + 6) * (m + 5) = (4 * m + 26) + (m * m + 7 * m + 4) from by(rw [nam, nma,
 nma, show (4 * m + 26) + (m * m + 7 * m + 4) = m * m + (4 + 7) * m + (26 + 4) from by(acr0), rf0 4 + 7 = 5 + 6, rf0 26
 + 4 = 6 * 5, nam 5 6 m]; ac_rfl)]; ex CG _ _)
private theorem f3 : ∀ (t : ℕ), 2 ≤ t → ∀ (ip : ℕ), 2 ≤ ip → t + 3 + t * (ip + t) ≤ C7 (ip + t + 2) t
 | 0, h, _, _ | 1, h, _, _ => Ck h (CK (zbt)) | 2, _, ip, hip => f3_base ip hip
 | t + 3, _, ip, hip => by(let a := t + 2; let b := ip + a; hv ih := f3 a (zbl : 2 ≤ a) ip hip; hv h2 := u7 (b + 2) (a +
  1) (zbl) (by(rw [show a + 3 = 3 + a from CD a 3, show b + 2 = (ip + 2) + a from by(ds [b]; ac_rfl)]; ex zar (zlt (zbl
   : 3 ≤ 4) (zar hip 2)) a)); hv h3 : 3 * (b + 1) ≤ C7 (b + 2) 2 := by(rf CO ?_ (CC 1); rw [x7 (b + 2), rf0 b + 2 - 1 =
   b + 1, ← nms]; ex zmr _ (zlt (zbl : 6 ≤ 2 + (0 + 2) + 2) (zar (CB hip (zar (Cn t) 2)) 2))); hv h4 : a + 1 ≤ 2 * (b +
   1) := by(rw [ntm]; ex zlt (CE (a + 1) ip) (by(rw [show ip + (a + 1) = b + 1 from by(ds [b]; ac_rfl)]; ex CG _ _)));
  hv hgoal : (a + 1) + 3 + (a + 1) * (b + 1) ≤ (a + 3 + a * b) + 3 * (b + 1) := by(rw [Nat.succ_mul a, Nat.mul_succ a,
   show 3 * (b + 1) = 2 * (b + 1) + (b + 1) from Nat.succ_mul 2 _]; rwac a + 1 + 3 + (a * b + a + (b + 1)) => (a + 3 +
   a * b) + (a + 1 + (b + 1)); ex zal (zar h4 _) _); rw [show ip + (t + 3) + 2 = (b + 2) + 1 from by(ds [b, a];
   ac_rfl), Am]; ex zlt hgoal (CB ih (zlt h3 h2)))
private theorem m0 (n t : ℕ) : 4 * (2 * n) ^ t ≤ 2 ^ (t + 2 + t * n) := by(hv hn : n ^ t ≤ 2 ^ (t * n) := by(rw [BP,
 Nat.pow_mul]; ex zpl (x4 n) t); rw [BO, BP (2 ^ t), ← nms, rf0 4 = 2 ^ 2, nms (2 ^ 2), BP (n ^ t) (2 ^ t), ← nms, ←
 Bx, CD 2 t, Bx 2 (t + 2) (t * n)]; ex zml _ hn)
private theorem pow2_sub_lin : ∀ m : ℕ, 2 ≤ m → 6 * (m + 2) ≤ 2 ^ (m + 3)
 | 0, h => Ck h (znle rfl) | 1, h => Ck h (znle rfl) | 2, _ => zbl
 | m + 3, _ => by(hv ih := pow2_sub_lin (m + 2) (zbl); rw [rf0 m + 3 + 3 = (m + 2 + 3) + 1, BL, Nat.mul_two, rf0 m + 3 +
  2 = (m + 2 + 2) + 1, Nat.mul_succ]; ex CB ih (zlt (zbl : 6 ≤ 2 ^ 5) (zpr (zbt) (zlt (CE 5 m) (CX (by(ac)))))))
private theorem pow2_ge_8mul : ∀ ip : ℕ, 2 ≤ ip → 8 * (ip + 1) ≤ 2 ^ (ip + 3)
 | 0, h => Ck h (znle rfl) | 1, h => Ck h (znle rfl) | 2, _ => zbl
 | ip + 3, _ => by(hv ih := pow2_ge_8mul (ip + 2) (zbl); rw [rf0 ip + 3 + 3 = (ip + 2 + 3) + 1, BL, Nat.mul_two, rf0
  ip + 3 + 1 = (ip + 2 + 1) + 1, Nat.mul_succ]; ex CB ih (zlt (zbl : 8 ≤ 2 ^ 5) (zpr (zbt) (zlt (CE 5 ip) (CX
   (by(ac)))))))
private theorem muP_even_dom (ip t : ℕ) (hip : 2 ≤ ip) (ht : 1 ≤ t) : 4 * (2 * (ip + t)) ^ t ≤ 2 ^ C7 (ip + t + 2)
 t := by(bc ht1 : t = 1; R(sb ht1; rw [Ak, Co, ← nms 4 2, rf0 4 * 2 = 8]; ex pow2_ge_8mul ip hip); R(hv ht2 : 2 ≤
 t := CJ ht (fun h => ht1 h.symm); ex zlt (m0 (ip + t) t) (zpr (zbt) (zlt (zar (CL (t + 2)) _) (f3 t ht2 ip hip)))))
private theorem muP_even_eq {s i : ℕ} (hs : 4 ≤ s) (hev : s % 2 = 0) : muP s i = 2 ^ C7 (i + 1 + (s - 2) / 2 + 3) ((s -
 2) / 2) - 3 * (2 * (i + 1 + (s - 2) / 2 + 1)) ^ ((s - 2) / 2) := by(hv h1 : ¬ s ≤ 1 := CK (BE (zbt) hs); hv h2 : s ≠
 2 := CW (BE (zbt) hs); hv h3 : s ≠ 3 := CW (BE (zbt) hs); sor [muP, h1, h2, h3, hev])
private theorem muP_odd_eq {s i : ℕ} (hs : 5 ≤ s) (hodd : s % 2 = 1) : muP s i = 3 * 2 ^ ((s - 2) / 2) * (i + 1 + (s -
 2) / 2 + 1) ^ ((s - 2) / 2 + 1) * 2 ^ C7 (i + 1 + (s - 2) / 2 + 3) ((s - 2) / 2) := by(hv h1 : ¬ s ≤ 1 := CK (BE (zbt)
 hs); hv h2 : s ≠ 2 := CW (BE (zbt) hs); hv h3 : s ≠ 3 := CW (BE (zbt) hs); hv h4 : s % 2 ≠ 0 := by(rw [hodd]; ex zneq
 rfl); sor [muP, h1, h2, h3, h4])
private theorem muP_four (i : ℕ) : muP 4 i = 2 ^ (i + 5) - 6 * (i + 3) := by(rw [muP_even_eq (zbl) rfl]; rw [rf0 (4 -
 2) / 2 = 1, Ak, Co, rfa i + 1 + 1 + 3 = i + 5, rfa i + 1 + 1 + 1 = i + 3, ← nms])
private theorem muP_five (i : ℕ) : muP 5 i = 6 * (i + 3) ^ 2 * 2 ^ (i + 5) := by(rw [muP_odd_eq (zbl) rfl]; rw [rf0 (5
 - 2) / 2 = 1, Ak, Co, rf0 1 + 1 = 2, rfa i + 1 + 1 + 3 = i + 5, rfa i + 1 + 1 + 1 = i + 3, rf0 3 * 2 = 6])
private theorem nuP_five (i : ℕ) : nuP 5 i = 4 * 2 ^ (i + 5) := by(unfold nuP; dsimp only; rw [rf0 (5 - 2) / 2 = 1, Ak,
 rfa i + 1 + 1 + 3 = i + 5])
private theorem even_sub2 {s : ℕ} (hs : 2 ≤ s) (hev : s % 2 = 0) : 2 * ((s - 2) / 2) = s - 2 := by(hv hm : (s - 2) % 2
 = 0 := by(hv h := Nat.mod_eq_sub_mod hs; rw [hev] at h; ex h.symm); hv hd := D0 (s - 2) 2; rw [hm, Cr] at hd; ex hd)
private theorem odd_sub2 {s : ℕ} (hs : 3 ≤ s) (hodd : s % 2 = 1) : 2 * ((s - 2) / 2) + 1 = s - 2 := by(hv hm : (s - 2)
 % 2 = 1 := by(hv h := Nat.mod_eq_sub_mod (zlt (zbl : 2 ≤ 3) hs); rw [hodd] at h; ex h.symm); hv hd := D0 (s - 2) 2; rw
 [hm] at hd; ex hd)
private theorem div2_two_mul_add_one (k : ℕ) : (2 * k + 1) / 2 = k := by(rw [CD, Nat.add_mul_div_left _ _ (zbt)]; ex Cl
 k)
private theorem odd_mod_one {s : ℕ} (h : s % 2 ≠ 0) : s % 2 = 1 := by(rc Nat.mod_two_eq_zero_or_one s with h0 | h1;
 eK h0 h; ex h1) private theorem div2_add2 (k : ℕ) : (2 * k + 2 - 2) / 2 = k := by(rw [B6, Nat.mul_div_right _ (CC 1)])
private theorem mod2_add2 (k : ℕ) : (2 * k + 2) % 2 = 0 := by(rw [Nat.add_mod, Nat.mul_mod_right])
private theorem parity_even {s : ℕ} (hs : 6 ≤ s) (hev : s % 2 = 0) : let t := (s - 2) / 2
 2 ≤ t ∧ s = 2 * t + 2 ∧ s - 1 = 2 * (t - 1) + 3 ∧ (s - 1) % 2 = 1 ∧ (s - 1 - 2) / 2 = t - 1 ∧
  s - 2 = 2 * (t - 1) + 2 ∧ (s - 2) % 2 = 0 ∧ (s - 2 - 2) / 2 = t - 1 := by
 let t := (s - 2) / 2; hv h2t := even_sub2 (zlt (zbl : 2 ≤ 6) hs) hev; hv ht2 : 2 ≤ t := DD (CC 1) |>.mpr (CI hs);
  hv hs_eq : s = 2 * t + 2 := (CH (zlt (zbl : 2 ≤ 6) hs)).symm.trans (by(rw [h2t])); hv ht_sub : 2 * (t - 1) + 2 = 2 *
  t := by(rw [Nat.mul_sub_left_distrib, CH (zml 2 (zlt (zbl : 1 ≤ 2) ht2))]); hv hsm1 : s - 1 = 2 * (t - 1) +
  3 := by(rw [hs_eq, ← ht_sub]; rfl); hv hsm2 : s - 2 = 2 * (t - 1) + 2 := by(rw [← h2t, ht_sub]); ex ⟨ht2, hs_eq,
  hsm1, by(rw [hsm1, show 2 * (t - 1) + 3 = 2 * ((t - 1) + 1) + 1 from by(rw [nma, CF]), Nat.mul_add_mod]), by(rw
  [hsm1]; ex div2_two_mul_add_one (t - 1)), hsm2, by(rw [hsm2]; ex mod2_add2 (t - 1)), by(nth_rw 1 [hsm2]; ex div2_add2
  (t - 1))⟩
private theorem parity_odd {s : ℕ} (hs : 7 ≤ s) (hodd : s % 2 = 1) : let t := (s - 2) / 2
 2 ≤ t ∧ s = 2 * t + 3 ∧ s - 1 = 2 * t + 2 ∧ (s - 1) % 2 = 0 ∧ (s - 1 - 2) / 2 = t ∧ s - 2 = 2 * (t - 1) + 3 ∧ (s - 2)
  % 2 = 1 ∧ (s - 2 - 2) / 2 = t - 1 ∧
  (s - 3) % 2 = 0 ∧ (s - 3 - 2) / 2 = t - 1 := by
 let t := (s - 2) / 2; hv h2t := odd_sub2 (zlt (zbl : 3 ≤ 7) hs) hodd; hv ht2 : 2 ≤ t := DD (CC 1) |>.mpr (CI (zlt (zbl
  : 6 ≤ 7) hs)); hv hs_eq : s = 2 * t + 3 := (CH (zlt (zbl : 2 ≤ 7) hs)).symm.trans (by(rw [← h2t, CF])); hv ht_sub : 2
  * (t - 1) + 2 = 2 * t := by(rw [Nat.mul_sub_left_distrib, CH (zml 2 (zlt (zbl : 1 ≤ 2) ht2))]); hv hsm1 : s - 1 = 2 *
  t + 2 := by(rw [hs_eq]; rfl); hv hsm2 : s - 2 = 2 * (t - 1) + 3 := by(rw [← h2t, ← ht_sub, CF]); hv hsm3 : s - 3 = 2
  * (t - 1) + 2 := by(rw [hs_eq, B6, ← ht_sub]); ex ⟨ht2, hs_eq, hsm1, by(rw [hsm1]; ex mod2_add2 t), by(rw [hsm1]; ex
  div2_add2 t), hsm2, by(rw [← h2t, Nat.mul_add_mod]), by(nth_rw 1 [hsm2]; ex div2_two_mul_add_one (t - 1)), by(rw
  [hsm3]; ex mod2_add2 (t - 1)), by(rw [hsm3]; ex div2_add2 (t - 1))⟩
private theorem p2m1 {t : ℕ} (h : 1 ≤ t) : 2 * 2 ^ (t - 1) = 2 ^ t := by(rw [BP, ← BL, B2, CH h])
private theorem k6_ch (t : ℕ) (ht : 1 ≤ t) : 2 * t + 2 ≤ C7 (t + 4) t := by(bc h : t = 1; R(rw [h]; ex zbl); R(hv ht2 :
 2 ≤ t := CJ ht (Ne.symm h); hv hb : 2 * t + 2 ≤ t + 3 + t * (t + 2) := by(rw [show 2 * t + 2 = (t + 2) + t from by(rw
 [ntm]; ac_rfl)]; ex CB (CG (t + 2) 1) (zrm t (CC (t + 1)))); hv hf := f3 t ht2 2 (zbl); rw [CD 2 t, CF t 2 2] at hf;
 ex zlt hb hf))
private theorem k6 : (∀ s : ℕ, 2 ≤ s → 2 ^ (s - 1) ≤ muP s 0) ∧ (∀ s : ℕ, 5 ≤ s → s % 2 = 1 → 2 ^ s ≤ nuP s 0) := by
 hv hcb : ∀ t, 2 ≤ t → t + 3 + t * (t + 2) ≤ C7 (t + 4) t := fun t ht => by(hv h := f3 t ht 2 (zbl); rw [CD 2 t, CF t 2
  2] at h; ex h); cn
 · it s hs; bc h2 : s = 2; E(sb h2; ex zbl); bc h3 : s = 3; E(sb h3; ex zbl); bc h4 : s = 4; E(sb h4; ex zbl); hv hs4 :
    4 ≤ s := CJ (CJ hs (Ne.symm h2)) (Ne.symm h3); hv hs5 : 5 ≤ s := CJ hs4 (Ne.symm h4); let t := (s - 2) / 2; bc hev
    : s % 2 = 0
   · hv h5ne : s ≠ 5 := fun h => by rw [h] at hev; eK hev (zneq rfl)
     hv hs6 : 6 ≤ s := CJ hs5 (Ne.symm h5ne); ob ⟨ht2, hs_eq, _, _, _, _, _, _⟩ := parity_even hs6 hev; rw [muP_even_eq
      hs4 hev]; rw [rfa 0 + 1 + t + 3 = t + 4, rfa 0 + 1 + t + 1 = t + 2]; rf CI ?_; hv hp : 2 ^ (s - 1) ≤ 2 * (2 * (t
      + 2)) ^ t := by(rw [show s - 1 = 2 * t + 1 from by(rw [hs_eq]; rfl), BL, BP _ 2, Nat.pow_mul]; ex zml 2 (zpl (zlt
      (zbl : 4 ≤ 2 * (0 + 2)) (zml 2 (CE 2 t))) t)); hv h5p : 2 ^ (s - 1) + 3 * (2 * (t + 2)) ^ t ≤ 2 * (4 * (2 * (t +
      2)) ^ t) := by(rw [← nms, rf0 2 * 4 = 2 + 6, nam]; ex CB hp (zmr _ (zbl : 3 ≤ 6))); hv hs1 : 2 * (4 * (2 * (t +
      2)) ^ t) ≤ 2 ^ C7 (t + 4) t := by(hv h1 := zml 2 (m0 (t + 2) t); rw [← nms, BP 2 (2 ^ (t + 2 + t * (t + 2))), ←
      BL, B2, rfa t + 2 + t * (t + 2) + 1 = (t + 2 + 1) + t * (t + 2), rf0 t + 2 + 1 = t + 3, nms 2 4] at h1; ex zlt h1
      (zpr (zbt) (hcb t ht2))); ex zlt h5p hs1
   · R(hv hodd := odd_mod_one hev; rw [muP_odd_eq hs5 hodd]; hv h2t := odd_sub2 (zlt (zbl : 3 ≤ 5) hs5) hodd; hv hs1 :
      s - 1 = 2 * t + 2 := by(rw [← CH (zlt (zbl : 2 ≤ 5) hs5), ← h2t]; rfl); hv ht1 : 1 ≤ t := DD (zbt) |>.mpr (CI
      (zlt (zbl) hs5)); hv hc := k6_ch t ht1; rwac 0 + 1 + t + 3 => t + 4; ex zlt (hs1 ▸ zpr (zbt) hc) (zlm _ (Bz (Bz
      (zbt) (By (zbt))) (By (zbt)))))
 · R(it s hs hodd; let t := (s - 2) / 2; hv h2t := odd_sub2 (zlt (zbl) hs) hodd; hv ht1 : 1 ≤ t := DD (zbt) |>.mpr (CI
    (zlt (zbl) hs)); hv hc := zlt (CL _) (k6_ch t ht1); unfold nuP; dsimp only; rwac 0 + 1 + t + 3 => t + 4; rw [show s
    = (2 * t + 1) + 2 from (CH (zlt (zbl) hs)).symm.trans (by(rw [← h2t])), Bx, BP, show (2 * t + 1 + 2 - 2) / 2 = t
    from by(rwf 2 * t + 1 + 2 - 2 => 2 * t + 1; ex div2_two_mul_add_one t)]; ex zml 4 (zpr (zbt) hc))
private theorem sq_succ (a : ℕ) : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by(rw [Cq, nam, nma, nma, nmo, nom, ← Cq, rfa a ^
 2 + a + (a + 1) = a ^ 2 + (a + a) + 1, ← ntm])
private theorem muP_c6 : ∀ (a k : ℕ), 1 ≤ a → (2 * a) ^ (k + 2) + 2 * (k + 2) * (2 * a) ^ (k + 1) + 2 ≤ (2 * (a + 1)) ^
 (k + 2)
 | a, 0, _ => by(rw [Cl, BO, BO, BO, Co, Co, sq_succ a, rf0 2 ^ 2 = 4, rf0 2 * 2 = 4, ← nms 4 2 a, rf0 4 * 2 = 8, nma 4,
  nma 4, ← nms 4 2 a, rf0 4 * 2 = 8, nmo, CF (4 * a ^ 2)]; ex zal (zbl : 2 ≤ 4) _)
 | a, k + 1, ha => by(hv ih := muP_c6 a k ha; hv h1 : (2 * (a + 1)) ^ (k + 3) = (2 * a + 2) * (2 * (a + 1)) ^ (k + 2) :=
  by(rw [BL, BP, nma 2 a 1]); hv hm := h1 ▸ zml (2 * a + 2) ih; let Q := (2 * a) ^ (k + 2); let P := (2 * a) ^ (k + 1);
  hv hQ : (2 * a) ^ (k + 3) = 2 * a * Q := by(rw [BL, BP]); hv hQP : Q = 2 * a * P := by(dsimp only [Q, P]; rw [BL,
   BP]); hv hexp : (2 * a + 2) * (Q + 2 * (k + 2) * P + 2) = 2 * a * Q + 2 * (k + 3) * Q + (4 * (k + 2) * P + 4 * a +
   4) := by(rw [nma, nma, nam (2 * a) 2, nam (2 * a) 2, nam (2 * a) 2, rfa 2 * a * (2 * (k + 2) * P) = 2 * (k + 2) * (2
   * a * P), ← hQP, show 2 * (k + 3) * Q = 2 * Q + 2 * (k + 2) * Q from by(rw [nma 2 (k + 2) 1, nam, CD]), show 2 * a *
   2 = 4 * a from by(rw [BP (2 * a) 2, ← nms]), show 2 * (2 * (k + 2) * P) = 4 * (k + 2) * P from by(rw [← nms 2 (2 *
   (k + 2)) P, ← nms 2 2 (k + 2)]), rf0 (2 * 2 : ℕ) = 4]; ac_rfl); rw [hexp, ← hQ] at hm; ex zlt (zal (zlt (zbl : 2 ≤
   4) (CE 4 _)) _) hm)
/-- Pettie (2015) Lemma B.4: universal even and odd happiness inequalities for `muP` and `nuP` (`s ≥ 4`, `i ≥ 1`). -/
theorem muP_nuP_happy {i : ℕ} (hi : 1 ≤ i) : (∀ s : ℕ, 4 ≤ s → s % 2 = 0 → 2 * muP (s - 1) i + muP (s - 2) i * muP s (i
 - 1) ≤ muP s i) ∧ (∀ s : ℕ, 5 ≤ s → s % 2 = 1 → 2 * muP (s - 1) i + muP (s - 2) i * nuP s (i - 1) + muP (s - 3) i *
 muP s (i - 1) ≤ muP s i ∧ nuP s (i - 1) + 2 * muP (s - 1) i ≤ nuP s i) := by(let ip := i + 1; hv d0 : 2 ≤ ip := DI hi;
hv c2 : (i - 1) + 1 = i := CH hi; hv hne0 : i ≠ 0 := CW hi; hv ht_add : ∀ a b : ℕ, 1 ≤ b → a + 1 + (b - 1) + 3 = a +
 1 + b + 2 := fun a b hb => by(cases b with | zero => eK hb (znle rfl) | succ b => rfl); hv hi3_add : ∀ b : ℕ, i + b +
 3 = ip + b + 2 := fun b => by(dsimp only [ip]; rw [CF i b 3, rf0 b + 3 = b + (1 + 2)]; ac_rfl); hv c4 : ∀ (a b : ℕ), 1
  ≤ b → 2 ^ C7 (a + b + 2) (b - 1) * 2 ^ C7 (a + b + 2) b = 2 ^ C7 (a + b + 3) b := fun a b hb => by(rw [← Bx]; cg1;
  hv c5 := Am (a + b + 2) (b - 1); rw [B2 (b - 1), CH hb, B2, rf0 a + b + 2 + 1 = a + b + 3] at c5; rw [c5]); cn;
  E(it s hs e3; bc d2 : s = 4; E(R(sb d2; rw [rf0 4 - 1 = 3, rf0 4 - 2 = 2, show muP 3 i = 3 * (i + 1) from by(sp [muP,
  hne0]), rf0 muP 2 i = 2, muP_four, muP_four]; rw [rf0 i - 1 + 5 = (i - 1 + 1) + 4, rf0 i - 1 + 3 = (i - 1 + 1) + 2,
  c2, show 2 * (3 * (i + 1)) = 6 * (i + 1) from by(rw [← nms]), Nat.mul_sub_left_distrib, show 2 * (6 * (i + 2)) = 12 *
  (i + 2) from by(rw [← nms]), show 2 ^ (i + 5) = 2 * 2 ^ (i + 4) from by(rw [BL, BP])]; hv h12 : 12 * (i + 2) ≤ 2 * 2
  ^ (i + 4) := by(have := pow2_sub_lin (i + 1) (DI hi); rw [rf0 i + 1 + 2 = i + 3, rf0 i + 1 + 3 = i + 4] at this; rw
  [show 12 * (i + 2) = 2 * (6 * (i + 2)) from by(rw [← nms])]; ex zml 2 (zlt (zml 6 (CL (i + 2))) this)); rf CI ?_; rw
  [rfa 6 * (i + 1) + (2 * 2 ^ (i + 4) - 12 * (i + 2)) + 6 * (i + 3) = (2 * 2 ^ (i + 4) - 12 * (i + 2)) + (6 * (i + 1) +
  6 * (i + 3)), show 6 * (i + 1) + 6 * (i + 3) = 12 * (i + 2) from by(rw [nma, nma, nma 12, rfa 6 * i + 6 * 1 + (6 * i
  + 6 * 3) = (6 * i + 6 * i) + (6 * 1 + 6 * 3), ← nam 6 6 i]), CH h12])); E(hv hs5 : 5 ≤ s := CJ hs (Ne.symm d2);
  hv hs6 : 6 ≤ s := CJ hs5 (fun h => by(rw [← h] at e3; eK e3 (zneq rfl))); ob ⟨c7, _, hsm1, hsm1m, hsm1d, hsm2, hsm2m,
  hsm2d⟩ := parity_even hs6 e3; let t := (s - 2) / 2; let A := ip + t; hv ht1 : 1 ≤ t := zlt (zbl : 1 ≤ 2) c7; rw
  [muP_even_eq hs e3, muP_odd_eq (CI hs6) hsm1m, muP_even_eq (CI hs6) hsm2m, muP_even_eq hs e3, hsm1d, hsm2d, c2]; rw
  [ht_add i t ht1, hi3_add t, show i + t + 1 = A from by(ds [ip, A]; ac_rfl), show i + 1 + ((s - 2) / 2 - 1) + 1 = A
  from by(ds [ip, t, A]; rw [CF (i + 1), CH ht1]), show ((s - 2) / 2 - 1) + 1 = t from CH ht1];
 let E1 := 2 ^ C7 (A + 2) (t - 1); let E2 := 2 ^ C7 (A + 2) t; let P1 := 3 * (2 * A) ^ (t - 1);
 let P2 := 3 * (2 * A) ^ t; let P3 := 3 * (2 * (A + 1)) ^ t; hv e9 : 2 * (3 * 2 ^ (t - 1) * A ^ t * E1) = P2 *
  E1 := by(ds [P2]; rw [BO, rfa 2 * (3 * 2 ^ (t - 1) * A ^ t * E1) = 3 * (2 * 2 ^ (t - 1)) * A ^ t * E1, p2m1 ht1, ←
  nms 3 (2 ^ t)]); hv e7 : P2 ≤ E2 := zlt (zmr _ (zbl : 3 ≤ 4)) (muP_even_dom ip t d0 ht1); hv ht1m : 1 ≤ t - 1 := CI
  c7; hv e8 : P1 ≤ E1 := by(hv hd := muP_even_dom (ip + 1) (t - 1) (Nat.le_succ_of_le d0) ht1m; rw [show ip + 1 + (t -
  1) = A from by(ds [A]; rw [CF, CD 1, CH ht1])] at hd; ex zlt (zmr _ (zbl : 3 ≤ 4)) hd); hv hkey : P3 ≤ P1 * (E2 -
  P2) := by(hv hl : (2 * (A + 1)) ^ (t - 1) ≤ 2 ^ (t - 1) * (2 * A) ^ (t - 1) := by(rw [← BO]; ex zpl (by(rw [nma 2 A
  1, ntm (2 * A)]; ex zal (zlt (zbl : 2 ≤ 2 * 4) (zml 2 (CB d0 c7))) _)) _); hv d3 : (2 * (A + 1)) ^ t ≤ (2 * A) ^ (t -
  1) * (2 ^ t * (A + 1)) := by((conv_lhs => arg 2; rw [show t = (t - 1) + 1 from (CH ht1).symm]); rw [BL, BP _ (2 * (A
  + 1)), ← p2m1 ht1]; ex zlt (zml (2 * (A + 1)) hl) (CX (by(ac)))); hv hs2 : 2 ^ t * (A + 1) + P2 ≤ E2 := by(hv h4 : 4
  ≤ A := CB d0 c7; hv hsq : A + 1 ≤ A ^ 2 := by(rw [Cq]; ex zlt (zal (zlt (zbl : 1 ≤ 4) h4) A) (zlt (CX (ntm A).symm)
  (zmr A (zlt (zbl : 2 ≤ 4) h4)))); hv h1 : 2 ^ t * (A + 1) ≤ (2 * A) ^ t := by(rw [BO]; ex zml _ (zlt hsq (zpr (BE
  (zbt : 0 < 4) h4) c7))); ex zlt (zar h1 P2) (by(rw [show (2 * A) ^ t + 3 * (2 * A) ^ t = 4 * (2 * A) ^ t from by(rw
  [rf0 4 = 1 + 3, nam, nom])]; ex muP_even_dom ip t d0 ht1))); ex zlt (zml 3 d3) (by(rw [← nms 3 ((2 * A) ^ (t - 1))];
 ex zml P1 (CI hs2)))); hv hid : P2 * E1 + (E1 - P1) * (E2 - P2) + P1 * (E2 - P2) = E1 * E2 := by(rw [CF, ← nam, CH e8,
  BP P2 E1, ← nma, CZ e7]); rw [e9]; rf CI (zlt (zal hkey _) ?_); rw [hid, rf0 i + 1 + (s - 2) / 2 + 3 = A + 3]; ex (c4
  ip t ht1).le)); E(R(it s hs hodd; let t := (s - 2) / 2; let A := ip + t; hv ht1 : 1 ≤ t := DD (CC 1) |>.mpr (CI (zlt
  (zbl : 4 ≤ 5) hs)); hv h2t := odd_sub2 (zlt (zbl : 3 ≤ 5) hs) hodd; hv hs1_eq : s - 1 = 2 * t + 2 := by(rw [← CH (zlt
  (zbl : 2 ≤ 5) hs), ← h2t]; rfl); hv e2 : muP (s - 1) i ≤ 2 ^ C7 (A + 3) t := by(rw [muP_even_eq (CI hs) (by(rw
  [hs1_eq]; ex mod2_add2 t) : (s - 1) % 2 = 0), (by(rw [hs1_eq]; ex div2_add2 t) : (s - 1 - 2) / 2 = t)]; ex CM _ _);
  hv d6 : nuP s (i - 1) + 2 * muP (s - 1) i ≤ nuP s i := by(hv e6 : C7 (i + t + 3) t + 1 ≤ C7 (A + 3)
  t := by(hv c5 := Am (i + t + 3) (t - 1); rw [B2 (t - 1), CH ht1] at c5; rw [show A + 3 = i + t + 3 + 1 from by(ds
  [ip, A]; ac_rfl), c5, CD]; ex zar (Nat.choose_pos (zlt (CM t 1) (zlt (CE t i) (CG _ 3)))) _); hv h2e : 2 * 2 ^ C7 (i
  + t + 3) t ≤ 2 ^ C7 (A + 3) t := by(rw [BP, ← BL]; ex zpr (zbt) e6); unfold nuP; rw [c2]; dsimp only; rf zlt (zal
  (zml 2 e2) _) ?_; rw [show 4 * 2 ^ C7 (i + t + 3) t + 2 * 2 ^ C7 (A + 3) t = 2 * (2 ^ C7 (A + 3) t + 2 * 2 ^ C7 (i +
  t + 3) t) from by(rw [nma, ← nms 2 2, rf0 2 * 2 = 4]; ac_rfl)]; ex zlt (zml 2 (zal h2e _)) (by(rw [← ntm, ← nms, rf0
  2 * 2 = 4]))); rf ⟨?_, d6⟩; bc d1 : s = 5; E(sb d1; rw [muP_four, show muP 3 i = 3 * (i + 1) from by(sp [muP, hne0]),
  rf0 muP 2 i = 2, nuP_five, muP_five, muP_five, rf0 i - 1 + 5 = (i - 1 + 1) + 4, rf0 i - 1 + 3 = (i - 1 + 1) + 2, c2];
 hv c9 : 2 ^ (i + 5) = 2 * 2 ^ (i + 4) := by(rw [BL, BP]); hv ha := zml 2 (CM (2 ^ (i + 5)) (6 * (i + 3))); hv hcoeff :
  4 + 12 * (i + 1) + 12 * (i + 2) ^ 2 ≤ 12 * (i + 3) ^ 2 := by(rw [rf0 i + 3 = (i + 2) + 1, sq_succ (i + 2), show 12 *
  ((i + 2) ^ 2 + 2 * (i + 2) + 1) = 12 * (i + 2) ^ 2 + (24 * (i + 2) + 12) from by(rw [nma, nma, ← nms 12 2, rf0 12 * 2
  = 24, nmo, CF])]; rwac 4 + 12 * (i + 1) + 12 * (i + 2) ^ 2 => 12 * (i + 2) ^ 2 + (12 * (i + 1) + 4); ex zal (CB (zlt
  (zml 12 (CL (i + 1))) (zmr (i + 2) (zbl : 12 ≤ 24))) (zbl : 4 ≤ 12)) _); hv hm := zmr (2 ^ (i + 4)) hcoeff; hv hs_lhs
  : 2 * (2 ^ (i + 5) - 6 * (i + 3)) + 3 * (i + 1) * (4 * 2 ^ (i + 4)) + 2 * (6 * (i + 2) ^ 2 * 2 ^ (i + 4)) ≤ (4 + 12 *
  (i + 1) + 12 * (i + 2) ^ 2) * 2 ^ (i + 4) := by(rw [nam, nam]; ex CB (CB (zlt ha (by(rw [c9, ← nms]))) (CX (by(rwf
  (12 : ℕ) => 3 * 4; ac_rfl)))) (CX (by(rwf (12 : ℕ) => 2 * 6; ac_rfl)))); ex zlt (zlt hs_lhs hm) (CX (show 12 * (i +
  3) ^ 2 * 2 ^ (i + 4) = 6 * (i + 3) ^ 2 * 2 ^ (i + 5) from by(rw [c9, rf0 (12 : ℕ) = 2 * 6]; ac_rfl)))); E(hv hs7 : 7
  ≤ s := CJ (CJ hs (Ne.symm d1)) (fun h => by(rw [← h] at hodd; eK hodd (zneq rfl))); ob ⟨c7, _, _, _, _, _, hsm2m,
  hsm2d, hsm3m, hsm3d⟩ := parity_odd hs7 hodd; let N1 := 2 ^ C7 (A + 2) (t - 1); let N2 := 2 ^ C7 (A + 2) t;
  let N3 := 2 ^ C7 (A + 3) t; let Q := 3 * 2 ^ t * A ^ (t + 1); hv e0 : muP (s - 3) i ≤ N1 := by(rw [muP_even_eq (CI
  hs7) hsm3m, hsm3d, ht_add i t ht1]; ex CM _ _); hv d8 : muP s i = 3 * 2 ^ t * (A + 1) ^ (t + 1) * N3 := muP_odd_eq hs
  hodd; hv e1 : muP (s - 2) i = 3 * 2 ^ (t - 1) * A ^ t * N1 := by(rw [muP_odd_eq (CI hs7) hsm2m, hsm2d, show i + 1 +
  ((s - 2) / 2 - 1) + 1 = A from by(ds [ip, t, A]; rw [CF, CH ht1]), CH ht1, ht_add i t ht1]); hv d7 : nuP s (i - 1) =
  4 * N2 := by(unfold nuP; rw [c2]; dsimp only; rw [hi3_add t]); hv d9 : muP s (i - 1) = Q * N2 := by(rw [muP_odd_eq hs
  hodd, c2, show i + (s - 2) / 2 + 1 = A from by(ds [ip, t, A]; ac_rfl), hi3_add t]); rw [d8, e1, d7, d9]; hv hp : N1 *
  N2 = N3 := c4 ip t ht1; hv c8 : 3 * 2 ^ (t - 1) * A ^ t * N1 * (4 * N2) = 6 * (2 * A) ^ t * N3 := by(rw [show 3 * 2 ^
  (t - 1) * A ^ t * N1 * (4 * N2) = 3 * (2 * 2 ^ (t - 1)) * (2 * A ^ t) * (N1 * N2) from by(rwf (4 : ℕ) => 2 * 2;
  ac_rfl), p2m1 ht1, hp, show 3 * 2 ^ t * (2 * A ^ t) * N3 = 6 * (2 ^ t * A ^ t) * N3 from by(rwf (6 : ℕ) => 3 * 2;
  ac_rfl), ← BO]); hv c3 : muP (s - 3) i * (Q * N2) ≤ Q * N3 := by(rw [show Q * N3 = N1 * (Q * N2) from by(rw [← hp];
  ac_rfl)]; ex zmr _ e0); hv c1 : 2 + 6 * (2 * A) ^ t + Q ≤ 3 * 2 ^ t * (A + 1) ^ (t + 1) := by(hv hb := muP_c6 A (t -
  1) (zlt (zbl : 1 ≤ 2) (zlt d0 (CG ip t))); rw [rf0 (t - 1) + 2 = (t - 1 + 1) + 1, CH ht1] at hb; hv h3b := zml 3 hb;
 rw [nma, nma, show 3 * (2 * A) ^ (t + 1) = 2 * Q from by(ds [Q]; rw [BO, BL 2 t]; ac_rfl), show 3 * (2 * (A + 1)) ^ (t
  + 1) = 2 * (3 * 2 ^ t * (A + 1) ^ (t + 1)) from by(rw [BO, BL 2 t]; ac_rfl)] at h3b; hv h12 : 2 * (6 * (2 * A) ^ t) ≤
  3 * (2 * (t + 1) * (2 * A) ^ t) := by(rw [rfa 2 * (6 * (2 * A) ^ t) = (6 * 2) * (2 * A) ^ t, show 3 * (2 * (t + 1) *
  (2 * A) ^ t) = (6 * (t + 1)) * (2 * A) ^ t from by(rwf (6 : ℕ) => 3 * 2; ac_rfl)]; ex zmr _ (zml 6 (DI ht1))); rf CO
  ?_ (zbt : 0 < 2); rw [nma, nma, rf0 2 * 2 = 4, rfa 4 + 2 * (6 * (2 * A) ^ t) + 2 * Q = 2 * Q + 2 * (6 * (2 * A) ^ t)
  + 4]; ex zlt (CB (zal h12 _) (zbl : 4 ≤ 3 * 2)) h3b); rw [c8]; hv hz := zmr N3 c1; rw [nam, nam] at hz; ex zlt (CB
  (CB (zml 2 e2) le_rfl) c3) hz))))
private theorem o7 : (∀ s i : ℕ, 2 ≤ s → muP s i ≤ muP s (i + 1)) ∧ (∀ s i : ℕ, 5 ≤ s → s % 2 = 1 → nuP s i ≤ nuP s (i
 + 1)) := by
 cn
 · it s i hs; bc h2 : s = 2; · sb h2; sp [muP]
   bc h3 : s = 3; · sb h3; cases i <;> sp [muP]
   hv c1 : ∀ r, 4 ≤ r → r % 2 = 0 → 1 ≤ muP r (i + 1) := fun r hr hrev => by(rw [muP_even_eq hr hrev]; let t := (r -
    2) / 2; let ip := i + 3; hv ht1 : 1 ≤ t := DD (CC 1) |>.mpr (CI hr); hv hdom := muP_even_dom ip t (zbl : 2 ≤ ip)
     ht1; hv h1p : 1 ≤ (2 * (ip + t)) ^ t := zop t _ (Bz (zbt) (BE (zbt : 0 < 2) (zlt (zbl : 2 ≤ ip) (CG ip t)))); rw
     [show i + 1 + 1 + (r - 2) / 2 + 3 = ip + t + 2 from by(ds [ip, t]; rwf (2 : ℕ) => 1 + 1; ac_rfl), show i + 1 + 1 +
     (r - 2) / 2 + 1 = ip + t from by(ds [ip, t]; rwf (3 : ℕ) => 1 + 1 + 1; ac_rfl)]; rf CI (zlt (zar h1p _) ?_); rw
     [show (2 * (ip + t)) ^ t + 3 * (2 * (ip + t)) ^ t = 4 * (2 * (ip + t)) ^ t from by(rw [rf0 4 = 1 + 3, nam, nom])];
    ex hdom); bc h4 : s = 4
   · R(sb h4; rw [muP_four, muP_four, rf0 i + 1 + 5 = (i + 5) + 1, rf0 i + 1 + 3 = i + 4, BL 2 (i + 5), Nat.mul_two (2
      ^ (i + 5))]; hv hp := pow2_sub_lin (i + 2) (CE 2 i); rw [rf0 i + 2 + 2 = i + 4, rf0 i + 2 + 3 = i + 5] at hp; ex
      CI (CB (CM _ _) hp))
   hv hs4 : 4 ≤ s := CJ (CJ hs (Ne.symm h2)) (Ne.symm h3); hv hs5 : 5 ≤ s := CJ hs4 (Ne.symm h4); bc c4 : s % 2 = 0;
    E(hv hs6 : 6 ≤ s := CJ hs5 (fun h => by(rw [← h] at c4; eK c4 (zneq rfl))); hv hh := (muP_nuP_happy (i := i + 1)
    (zbl)).1 s hs4 c4; rw [B6] at hh; ex zlt (zlm _ (c1 (s - 2) (CI hs6) (parity_even hs6 c4).2.2.2.2.2.2.1)) (zlt (CE
    _ _) hh)); E(hv hh := ((muP_nuP_happy (i := i + 1) (zbl)).2 s hs5 (odd_mod_one c4)).1; rw [B6] at hh; hv h1m : 1 ≤
    muP (s - 3) (i + 1) := by(bc h5 : s = 5; sb h5; ex zbl; hv hs7 : 7 ≤ s := CJ (CJ hs5 (Ne.symm h5)) (fun h => by(rw
    [← h] at c4; ex c4 rfl)); ex c1 (s - 3) (CI hs7) (parity_odd hs7 (odd_mod_one c4)).2.2.2.2.2.2.2.2.1); ex zlt (zlm
    _ h1m) (zlt (CE _ _) hh))
 · it s i hs c2; hv h := ((muP_nuP_happy (i := i + 1) (zbl)).2 s hs c2).2; rw [B6] at h; ex zlt (CG _ _) h
private theorem s4 {j k : ℕ} (hk : 1 ≤ k) : j ^ k + (j + 1) ^ (k - 1) ≤ (j + 1) ^ k := by(ob ⟨k',
 rfl⟩ := Nat.exists_eq_succ_of_ne_zero (CW hk); rw [rf0 k'.succ - 1 = k', BL j k', BP (j ^ k') j, BL (j + 1) k', BP ((j
 + 1) ^ k') (j + 1), nam j 1]; ex CB (zml j (zpl (CL j) k')) (by(rw [nom])))
private theorem o0 {s i : ℕ} (hs : 4 ≤ s) (hi : 1 ≤ i) : muP (s - 2) i ≤ muP (s - 1) i := by(hv hne0 : i ≠ 0 := CW hi;
bc h4 : s = 4; R(sb h4; rw [rf0 muP 2 i = 2, show muP 3 i = 3 * (i + 1) from by(sp [muP, hne0])]; ex zlt (zbl : 2 ≤ 3)
 (zrm 3 (CC i))); bc h5 : s = 5; R(sb h5; rw [show muP 3 i = 3 * (i + 1) from by(sp [muP, hne0]), muP_four]; rf CI ?_;
hv hp := pow2_sub_lin (i + 1) (DI hi); rw [rf0 i + 1 + 2 = i + 3, rf0 i + 1 + 3 = i + 4] at hp; hv h36 : 3 * (i + 1) ≤
 6 * (i + 3) := zmm (zbl : 3 ≤ 6) (zal (zbl : 1 ≤ 3) i); hv h2p : 6 * (i + 3) + 6 * (i + 3) ≤ 2 * 2 ^ (i + 4) := by(rw
 [← ntm]; ex zml 2 hp); ex zlt (zar h36 _) (zlt h2p (CX (by(rw [BP 2 (2 ^ (i + 4)), ← BL]))))); bc hev : s % 2 = 0;
 R(hv hs6 : 6 ≤ s := CJ (CJ hs (Ne.symm h4)) (fun h => by(rw [← h] at hev; eK hev (zneq rfl))); ob ⟨_, _, _, hsm1m,
 hsm1d, _, hsm2m, hsm2d⟩ := parity_even hs6 hev; rw [muP_even_eq (CI hs6) hsm2m, muP_odd_eq (CI hs6) hsm1m, hsm1d,
 hsm2d]; ex zlt (CM _ _) (zlm _ (Bz (Bz (CC _) (By (CC _))) (By (CC _))))); R(hv hodd := odd_mod_one hev; hv hs5 : 5 ≤
 s := CJ hs (Ne.symm h4); hv hs7 : 7 ≤ s := CJ (CJ hs5 (Ne.symm h5)) (fun h => by(rw [← h] at hodd; eK hodd (zneq
 rfl))); hv h := (muP_nuP_happy hi).1 (s - 1) (CI hs5) (parity_odd hs7 hodd).2.2.2.1; rw [CY] at h; ex zlt (zlm _ (CC
 1)) (zlt (CG _ _) h)))
private theorem f5 [C4 α] {c i j : ℕ} (hc : 1 ≤ c) (B : LL α) (S : Finset α) (hBne : B ≠ []) (hB : Br B) (hlen : C5 B ≤
 (ackP (i + 1) (j + 1)) ^ c) (hbig : ¬ (C5 B) ≤ (ackP (i + 1) j) ^ c) : let w := ackP (i + 1) j; let W := w ^ c;
 let G := cL W B
 let tHat := ackTree c i (w - 1) (C5 G); let subs := (G.map C5).map (ackTree c (i + 1) j)
 2 ≤ w ∧ 1 ≤ W ∧ Bu G = B ∧ G.map C5 = x5 W (C5 B) ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ 1 ≤ C5 G ∧ W * (C5 G - 1)
  ≤ C5 B - 1 ∧ C5 G ≤ (ackP i (w - 1)) ^ c ∧ (∑ q : Fin (C5 G), (C5 G[q.1] - 1)) ≤ (C5 B) - 1 ∧ DZ tHat = C5 G ∧
  subs.length = DZ tHat ∧ ackTree c (i + 1) (j + 1) (C5 B) = composeTree tHat subs ∧ (∀ (tH : BTree) (sb : List BTree),
  tH = tHat → sb = subs → (totalDoveFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G),
  totalDoveFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalDoveFeathers tH (BF G S) (Bv G S) +
  C5 (Bu (CS G))) ∧ (totalHawkFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalHawkFeathers
  (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalHawkFeathers tH (BF G S) (Bv G S) + (CT
  G).flatten.length) ∧ (totalDoveFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalDoveFeathers
  (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalDoveFeathers tH (BF G S) (Bv G S) + (∑ q : Fin (C5 G),
  totalDoveFeathers (ackTree c (i + 1) j (C5 G[q.1])) (supFstSet G S q) (Ao G q)) + #(BF G S)) ∧ (totalHawkFeathers
  (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalHawkFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G
  S q) (Al G q)) + totalHawkFeathers tH (BF G S) (Bv G S) + (∑ q : Fin (C5 G), totalHawkFeathers (ackTree c (i + 1) j
  (C5 G[q.1])) (supLstSet G S q) (Aq G q)) + #(BF G S))) := by
 let w := ackP (i + 1) j; let W := w ^ c; let G := cL W B; let tHat := ackTree c i (w - 1) (C5 G);
 let subs := (G.map C5).map (ackTree c (i + 1) j); hv hw2 : 2 ≤ w := C3 (i + 1) j; hv hWp : 1 ≤ W := zop c w (BE (zbt :
  0 < 2) hw2); ob ⟨hGf, hGm, hGe, hG4⟩ := y3 hWp B; ob ⟨hGp, hGW⟩ := hG4 (zlp hBne); hv hGle : C5 G ≤ (ackP i (w - 1))
  ^ c := a1 hWp B by(rw [BW, BO] at hlen; ex hlen); hv hsp : (∑ q : Fin (C5 G), (C5 G[q.1] - 1)) ≤ C5 B -
  1 := by(hv hsp0 := sum_superblock_length_pred_le G hGp (fun q => znn (hGe G[q.1] (zgm q.isLt)).1); rwa [hGf]
  at hsp0); hv hlc : (DZ tHat) = C5 G := f0 hc i (w - 1) (C5 G) hGp hGle; hv hsl : subs.length = DZ tHat := by(sp
  [subs, hlc]); hv hseq : ∀ (q : ℕ) (h : q < DZ tHat), subs[q]'(hsl.symm ▸ h) = ackTree c (i + 1) j (G[q]'(hlc.symm ▸
  h)).length := fun q h => by(sp [subs]); hv hm : ∀ (q : ℕ) (h : q < DZ tHat), (subs[q]'(hsl.symm ▸ h)).leafCount = C5
  (G[q]'(hlc.symm ▸ h)) := fun q h => by(rw [hseq q h]; ob ⟨g1, g2⟩ := hGe G[q] (zgm (hlc.symm ▸ h)); ex f0 hc (i + 1)
  j _ g1 g2); hv hteq : ackTree c (i + 1) (j + 1) (C5 B) = composeTree tHat subs := by(unfold ackTree; dsimp only; sor
  [show ¬ (C5 B) ≤ w ^ c from hbig, ← hGm, Bm, tHat, subs, w, W, G]);
  hv hfe := composeTree_totalFeathers_bounds tHat subs G S (hGf.symm ▸ hB) hsl hlc.symm hm; rw [← hteq, hGf] at hfe;
   dsimp only at hfe; rf ⟨hw2, hWp, hGf, hGm, hGe, hGp, hGW, hGle, hsp, hlc, hsl, hteq, fun tH sb ht hs => ?_⟩; sb ht;
  sb hs
 hv hsubf : ∀ (F : BTree → Fin (C5 G) → ℕ), (∑ q : Fin (C5 G), F (subs[q.1]'(hsl.symm ▸ hlc.symm ▸ q.isLt)) q) = ∑ q :
  Fin (C5 G), F (ackTree c (i + 1) j (C5 G[q.1])) q := fun F => Bf rfl fun q _ => by(rw [hseq q.1 (hlc.symm ▸
  q.isLt)]); let dL (t : BTree) (q : Fin (C5 G)) := totalDoveFeathers t (C9 G S q) (Al G q);
 let hL (t : BTree) (q : Fin (C5 G)) := totalHawkFeathers t (C9 G S q) (Al G q); ex ⟨by(simpa only [hsubf dL, dL]
  using hfe.1), by(simpa only [hsubf hL, hL] using hfe.2.1), by(simpa only [hsubf dL, hsubf fun t q =>
  totalDoveFeathers t (supFstSet G S q) (supFst G q), dL] using hfe.2.2.1), by(simpa only [hsubf hL, hsubf fun t q =>
  totalHawkFeathers t (supLstSet G S q) (supLst G q), hL] using hfe.2.2.2)⟩
/-- Order-`3` blocked upper bound (`Pettie Lemma B.2`) generalized to any `c ≥ 1`. -/
theorem ds3_blocked_ack_pow_bound.{u} {c : ℕ} (hc : 1 ≤ c) : ∀ (i j : ℕ) {α : Type u} [C4 α] (B : List (List α)) (S :
 Finset α), B ≠ [] → Br B → CA 3 (Bu B) → B.flatten.toFinset ⊆ S → C5 B ≤ (ackP i j) ^ c → C5 (Bu B) ≤ (2 * (i + 1) +
 2) * #S + (3 * (i + 1) - 2) * (c * (j + 1)) * (C5 B - 1) := by
 it i; induction i with
 | zero => E(intro j α _ B S hne hB ha hS hl; hv d9 : C5 B ≤ 2 ^ (c * (j + 1)) := by(rw [C8, ← Nat.pow_mul, BP] at hl;
 ex hl); smu AE 3 (zbl) (c * (j + 1)) (Bz hc (CC j)) B S hne hB ha hS d9)
 | succ i ihi => E(it j; induction j with
  | zero => E(intro α _ B S hne hB ha hS hl; hv h := AE 3 (zbl) c hc B S hne hB ha hS by(simpa [ackP_succ_zero] using
  hl); rw [rf0 3 - 1 = 2, rf0 3 - 2 = 1] at h; so [Nat.reducePow, Co] at h; hv hc1 : 4 ≤ 2 * (i + 1 + 1) + 2 := zlt
   (zbl : 4 ≤ 2 * 1 + 2) (zar (zml 2 (CC _)) 2); hv hc2 : 1 ≤ 3 * (i + 1 + 1) - 2 := CI (zml 3 (CE 1 (i + 1))); ex zlt
   h (CB (zmr _ hc1) (zmr _ (by(rw [nmo]; ex zlm c hc2)))))
  | succ j ihj => E(intro α _ B S hne hB ha hS hl; bc c9 : C5 B ≤ (ackP (i + 1) j) ^ c; R(ex zlt (ihj B S hne hB ha hS
  c9) (zal (zmr _ (zml _ (zml c (CG (j + 1) 1)))) _)); R(let w := ackP (i + 1) j; let W := w ^ c; let G := cL W B;
   let m1 := C5 B - 1; let A1 := 3 * (i + 1) - 2; let A2 := 3 * (i + 2) - 2; let K2 := 2 * (i + 2) + 2; ob ⟨hw2, _, c6,
   _, e3, e2, e4, c8, d4, _⟩ := f5 hc B S hne hB hl c9; ob ⟨d1, c2, hal, c5, c4, c3, c1⟩ := AA (zbl : 3 ≤ 3) G S
   (c6.symm ▸ hB) (c6.symm ▸ ha) (c6.symm ▸ hS); let gS := #(BF G S); hv d5 : (∑ q : Fin (C5 G), C5 (Bu (Al G q))) ≤ K2
   * (∑ q : Fin (C5 G), #(C9 G S q)) + A2 * (c * (j + 1)) * m1 := by(hv h1 := zfsl fun q (_ : q ∈ fsu) => (by(ob ⟨g1,
   g2⟩ := e3 G[q.1] (zgm q.isLt); hv hq := ihj _ _ (znn by(rw [(c2 q).2.2.1]; ex g1)) (c2 q).1 (c2 q).2.1 (c2 q).2.2.2
   by(rw [(c2 q).2.2.1]; ex g2); rwa [(c2 q).2.2.1] at hq) : C5 (Bu (Al G q)) ≤ K2 * #(C9 G S q) + A2 * (c * (j + 1)) *
   (C5 G[q.1] - 1)); rw [AT, nat_sum_mul_left, nat_sum_mul_left] at h1; ex zlt h1 (zal (zml _ d4) _)); hv c7 : ∀ (X :
   LL α), Br X → CA 2 (Bu X) → C5 X = C5 B → X.flatten.toFinset ⊆ BF G S → C5 (Bu X) ≤ 2 * gS + m1 := fun X h1 h2 h3
   h4 => by(bc d3 : (BF G S).Nonempty; R(hv h2s := ds2_blocked_length_le_sharp h1 h2 h4 d3 (znn by(rw [h3]; ex zlp
   hne)); rw [h3] at h2s; hv h1 : C5 B ≤ m1 + 2 := by(nth_rw 1 [← CH (zlp hne)]; ex zal (zbl) _); ex zlt h2s (Cy (by(rw
   [CF]; ex zal h1 _)))); R(rw [Finset.not_nonempty_iff_eq_empty.mp d3] at h4; rw [eq_nil_of_toFinset_subset_empty h4];
  simp)); hv e0 := c7 _ c5.1 c5.2.1 (c5.2.2.1.trans (Ay C5 c6)) c5.2.2.2; hv d8 := c7 _ c4.1 c4.2.1 (c4.2.2.1.trans (Ay
   C5 c6)) c4.2.2.2; hv d0 := ds1_blocked_length_le c1.1 c1.2.1 c1.2.2.2.1 (znn by(rw [c1.2.2.1, c6]; ex zlp hne)); rw
   [c1.2.2.1, c6] at d0; hv d2 := ihi (w - 1) _ _ (znn by(rw [c3.2.2.1]; ex e2)) c3.1 c3.2.1 c3.2.2.2 by(rw [c3.2.2.1];
  ex c8); hv hw0 : 0 < w := BE (zbt : 0 < 2) hw2; rw [c3.2.2.1, CH hw0] at d2; hv e1 : c * w * (C5 G - 1) ≤ c *
   m1 := by(have : w ≤ W := by(smu zpr hw0 hc); rw [nms]; ex zml c (zlt (zmr _ this) e4)); hv d7 := c1.2.2.2.2; rw [c6]
   at d1; hv h1 : A1 * (c * w) * (C5 G - 1) ≤ A1 * c * m1 := by(rw [nms A1 (c * w), nms A1 c]; ex zml _ e1); hv h3 : A1
   * c + 3 ≤ A2 * c := by(rw [show A2 = A1 + 3 from by(ds [A1, A2]; rw [Nat.mul_succ 3 (i + 1), ← Nat.sub_add_comm (zlt
   (zbl : 2 ≤ 3) (zml 3 (CC i)))]), nam]; ex zal (zrm 3 hc) _); hv h4 : (A2 * (c * (j + 1)) + (A1 * c + 3)) * m1 ≤ A2 *
   (c * (j + 2)) * m1 := zmr _ (zlt (zal h3 _) (by(rw [← nma A2, Nat.mul_succ c (j + 1)]))); hv d6 : K2 * (∑ q : Fin
   (C5 G), #(C9 G S q)) + K2 * gS ≤ K2 * #S := by(rw [← nma, CD ((∑ q : Fin (C5 G), #(C9 G S q)))]; ex zml _ hal);
   hv h5 : (2 * (i + 1) + 2) * gS + 2 * gS ≤ K2 * gS := by(rw [← nam, show K2 = 2 * (i + 1) + 2 + 2 from by(ds [K2]; rw
   [nma 2 (i + 1) 1])]); hv htail : C5 (Bu (CS G)) + C5 (Bu (CT G)) + C5 (Bu (CU G)) ≤ K2 * gS + (A1 * c + 3) *
   m1 := by(rf zlt (CB (CB e0 d8) d0) ?_; rw [show 2 * gS + m1 + (2 * gS + m1) + (#(supMidTaggedSet G S) + m1) = 2 * gS
   + (2 * gS + #(supMidTaggedSet G S)) + 3 * m1 from by(rw [show 3 * m1 = m1 + m1 + m1 from by(rw [rf0 3 = 1 + 1 + 1,
   nam, nam, nom])]; ac_rfl)]; rf zlt (CB (zal (zlt d7 (zlt d2 (zal h1 _))) _) le_rfl) ?_; rw [show 2 * gS + ((2 * (i +
   1) + 2) * gS + A1 * c * m1) + 3 * m1 = ((2 * (i + 1) + 2) * gS + 2 * gS) + (A1 * c + 3) * m1 from by(acr0)]; ex zar
   h5 _); ex zlt d1.le (le_eq_trans (by(ac)) (zlt (CB d5 htail) (le_eq_trans (by(rw [nam, nam]; acr0)) (CB d6 h4)))))))
private theorem g8 [C4 α] {s k N : ℕ} (c2 : 5 ≤ s) (hk : 1 ≤ k) (hN : 2 ^ s ≤ N) (B : LL α) (S : Finset α) (c3 : B ≠
 []) (hB : Br B) (ha : CA s (Bu B)) (hS : B.flatten.toFinset ⊆ S) (hl : C5 B ≤ 2 ^ k) : totalFeathers (balBTree k (C5
 B)) S B ≤ N * (#S + k ^ (s - 2) * (C5 B - 1)) := by(hv c1 := g9 k hk s (zlt (zbl : 4 ≤ 5) c2) B S c3 hB ha hS hl;
 hv c5 : 2 ≤ N := zlt (zbl : 2 ≤ 2 ^ 5) (zlt (zpr (zbt) c2) hN); hv c4 : 2 * 2 ^ (s - 2) ≤ 2 ^ s := by(hv hs2 : 2 ≤
 s := zlt (zbl : 2 ≤ 5) c2; have : 2 ^ s = 4 * 2 ^ (s - 2) := by(rw [← CH hs2, Bx, rf0 2 ^ 2 = 4, BP]; rfl); rw [this];
ex zmr _ (zbl : 2 ≤ 4)); unfold totalFeathers; rw [nma]; hv h3 : 2 * 2 ^ (s - 2) * #S ≤ N * #S := zmr S.card (zlt c4
 hN); hv h4 : 2 * (k ^ (s - 2) * (C5 B - 1)) ≤ N * (k ^ (s - 2) * (C5 B - 1)) := zmr _ c5; ex zlt (CB c1.1 c1.2)
 (le_eq_trans (by(rw [← ntm, nma, ← nms 2 (2 ^ (s - 2)) #S])) (CB h3 h4)))
private theorem le_add_comm {a b c : ℕ} (h : a + b ≤ c) : b + a ≤ c := CD b a ▸ h
private theorem comb2 {a b s1 s2 S m p1 x p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : b ≤ a) (hC : a * p1 + x ≤ a * p2) : a * (s1
 + p1 * m) + (b * s2 + x * m) ≤ a * (S + p2 * m) := by( rw [show a * (s1 + p1 * m) + (b * s2 + x * m) = (a * s1 + b *
 s2) + (a * p1 + x) * m from by( acr), nma a S (p2 * m), ← nms a p2 m]; ex CB (zlt (zal (zmr s2 hB) (a * s1)) (nma a s1
 s2 ▸ zml a hS)) (zmr m hC))
private theorem comb3a {a b1 b2 s1 s2 S m p1 x1 x2 p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : b1 + b2 ≤ a) (hC : a * p1 + b1 * x1
 + b2 * x2 ≤ a * p2) : a * (s1 + p1 * m) + b1 * (s2 + x1 * m) + b2 * (s2 + x2 * m) ≤ a * (S + p2 * m) := by( rw [CF (a
 * (s1 + p1 * m)), nma b1, nma b2, Nat.add_add_add_comm (b1 * s2) (b1 * (x1 * m)) (b2 * s2) (b2 * (x2 * m)), ← nam b1
 b2 s2, ← nms b1 x1 m, ← nms b2 x2 m, ← nam (b1 * x1) (b2 * x2) m]; rf comb2 hS hB ?_; rw [← CF]; ex hC)
private theorem comb4a {a b1 b2 b3 s1 s2 S m p1 x1 x2 x3 p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : b1 + b2 + b3 ≤ a) (hC : a *
 p1 + b1 * x1 + b2 * x2 + b3 * x3 ≤ a * p2) : a * (s1 + p1 * m) + b1 * (s2 + x1 * m) + b2 * (s2 + x2 * m) + b3 * (s2 +
 x3 * m) ≤ a * (S + p2 * m) := by( rw [CF (a * (s1 + p1 * m)), CF (a * (s1 + p1 * m)) _ (b3 * _), nma b1, nma b2, nma
 b3, show b1 * s2 + b1 * (x1 * m) + (b2 * s2 + b2 * (x2 * m)) + (b3 * s2 + b3 * (x3 * m)) = (b1 + b2 + b3) * s2 + (b1 *
 x1 + b2 * x2 + b3 * x3) * m from by(acr)]; rf comb2 hS hB ?_; rw [← CF, ← CF]; ex hC)
private theorem comb4z {a b1 b2 k s1 s2 S m p1 x1 x2 p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : b1 + 2 * (b2 + k) ≤ a) (hC : a *
 p1 + b1 * x1 + 2 * b2 * x2 ≤ a * p2) : a * (s1 + p1 * m) + b1 * (s2 + x1 * m) + b2 * (s2 + x2 * m) + b2 * (s2 + x2 *
 m) + 2 * k * s2 ≤ a * (S + p2 * m) := by( rw [show a * (s1 + p1 * m) + b1 * (s2 + x1 * m) + b2 * (s2 + x2 * m) + b2 *
 (s2 + x2 * m) + 2 * k * s2 = a * (s1 + p1 * m) + ((b1 + 2 * (b2 + k)) * s2 + (b1 * x1 + 2 * b2 * x2) * m) from by(
 acr)]; ex comb2 hS hB (by(rw [← CF]; ex hC)))
private theorem comb_nest4 {a d1 d2 d3 e1 e2 s1 s2 S m p1 y1 y2 y3 z p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : 2 * d1 + d2 * e1
 + d3 * e2 ≤ a) (hC : a * p1 + (2 * d1 * y1 + d2 * e1 * z + d2 * y2 + d3 * e2 * z + d3 * y3) ≤ a * p2) : a * (s1 + p1 *
 m) + d1 * (s2 + y1 * m) + d1 * (s2 + y1 * m) + (d2 * (e1 * (s2 + z * m) + y2 * m) + d3 * (e2 * (s2 + z * m) + y3 * m))
 ≤ a * (S + p2 * m) := by( rw [CF (a * (s1 + p1 * m)), CF (a * (s1 + p1 * m)), show d1 * (s2 + y1 * m) + d1 * (s2 + y1
 * m) + (d2 * (e1 * (s2 + z * m) + y2 * m) + d3 * (e2 * (s2 + z * m) + y3 * m)) = (2 * d1 + d2 * e1 + d3 * e2) * s2 +
 (2 * d1 * y1 + d2 * e1 * z + d2 * y2 + d3 * e2 * z + d3 * y3) * m from by( acr)]; ex comb2 hS hB hC)
private theorem comb_nest3 {a d1 d2 e1 s1 s2 S m p1 y1 y2 z p2 : ℕ} (hS : s1 + s2 ≤ S) (hB : 2 * d1 + d2 * e1 ≤ a) (hC
 : a * p1 + (2 * d1 * y1 + d2 * e1 * z + d2 * y2) ≤ a * p2) : a * (s1 + p1 * m) + d1 * (s2 + y1 * m) + d1 * (s2 + y1 *
 m) + d2 * (e1 * (s2 + z * m) + y2 * m) ≤ a * (S + p2 * m) := by( rw [show a * (s1 + p1 * m) + d1 * (s2 + y1 * m) + d1
 * (s2 + y1 * m) + d2 * (e1 * (s2 + z * m) + y2 * m) = a * (s1 + p1 * m) + ((2 * d1 + d2 * e1) * s2 + (2 * d1 * y1 + d2
 * e1 * z + d2 * y2) * m) from by( acr)]; ex comb2 hS hB hC)
private theorem hmc_comb {m0 m1 m2 m3 nu ms c j s : ℕ} (hs : 4 ≤ s) (hc : s - 2 ≤ c) (hm1 : m2 ≤ m1) (hm2 : m3 ≤ m2)
 (hm3z : m3 = 0 ∨ 5 ≤ s) (hpm : 2 * m1 + (m2 * nu + m3 * ms) ≤ m0) : 2 * m1 * (c * (j + 2)) ^ (s - 3) + m2 * nu * c ^
 (s - 2) + m2 * (c * (j + 2)) ^ (s - 4) + m3 * ms * c ^ (s - 2) + m3 * (c * (j + 2)) ^ (s - 5) ≤ m0 * (c ^ (s - 2) * (j
 + 2) ^ (s - 3)) := by
 let d := c * (j + 2); let A := 2 * m1 * d ^ (s - 3); let B := 2 * m1 * (c ^ (s - 2) * (j + 2) ^ (s - 3)); hv hs34 : s
  - 3 + 1 = s - 2 := by(rw [← CY s 2 1]; ex CH (CI (zlt (zbl : 1 + 2 ≤ 4) hs) : 1 ≤ s - 2)); hv hcj : d ^ (s - 3) * c =
  c ^ (s - 2) * (j + 2) ^ (s - 3) := by(rw [BO, ← hs34, BL, nms (c ^ (s - 3)), BP ((j + 2) ^ (s - 3)) c, ← nms]);
  hv hcj4 : d ^ (s - 4) * d = d ^ (s - 3) := by(rw [← CY s 3 1, ← BL, B2, CH (CI (zlt (zbl : 1 + 3 ≤ 4) hs) : 1 ≤ s -
  3)]); hv hc2 : 2 ≤ c := zlt (CI hs) hc; hv hD : A ≤ B := by(ds [A, B]; rw [← hcj]; ex zml _ (zrm _ (zlt (zbt : 0 < 2)
  hc2))); hv hmulc : ∀ k, k ≤ c → k * A ≤ B := fun k hk => by(ds [A, B]; rw [← hcj]; have := zml (2 * m1 * d ^ (s - 3))
  hk; rw [BP _ k, nms (2 * m1)] at this; ex this)
 hv h12 : A + (m2 * d ^ (s - 4) + m3 * d ^ (s - 5)) ≤ B := by(cases hm3z with
  | inl h0 => E(rw [h0, Nat.zero_mul, Cr]; rf CO ?_ (zbt : 0 < 2); rw [nma, ntm B]; hv hb : 2 * (m2 * d ^ (s - 4)) ≤
  A := by(ds [A]; rw [← hcj4, ← nms 2, BP (d ^ (s - 4)) d]; ex zmm (zml 2 hm1) (zlm (d ^ (s - 4)) (zlt (zbl : 1 ≤ 2 *
   2) (zmm hc2 (CE 2 j)) : 1 ≤ d))); ex CB (hmulc 2 hc2) (zlt hb hD))
  | inr hs5 => E(hv hc3 : 3 ≤ c := zlt (D2 hs5 2) hc; hv hs54 : s - 5 + 1 = s - 4 := by(rw [← CY s 4 1]; ex CH (CI (zlt
  (zbl : 1 + 4 ≤ 5) hs5) : 1 ≤ s - 4)); hv h45 : d ^ (s - 5) ≤ d ^ (s - 4) := by(rw [← hs54, BL]; ex zrm _ (Bz (zlt
   (zbt : 0 < 3) hc3) (CC (j + 1)))); hv hs2m := CB (zmr (d ^ (s - 4)) hm1) (zmm (zlt hm2 hm1) h45); rw [← ntm]
   at hs2m; hv hb := zmr (m1 * d ^ (s - 4)) (zlt (zbl : 6 ≤ 3 * 2) (zmm hc3 (CE 2 j))); rw [show d * (m1 * d ^ (s - 4))
   = m1 * d ^ (s - 3) from by(rw [← hcj4, BP m1]; ac_rfl)] at hb; hv h2 : 3 * (m2 * d ^ (s - 4) + m3 * d ^ (s - 5)) ≤
   A := by(ds [A]; rw [ntm m1, nam]; ex zlt (zlt (zml 3 hs2m) (by(rw [← nms 3 2]; ex hb))) (CG _ _)); rf CO ?_ (zbt : 0
   < 3); rw [nma]; ex zlt (CB (hmulc 3 hc3) (zlt h2 hD)) (by(rw [← ntm]; ex zmr _ (zbl : 2 ≤ 3)))))
 hv h3 := zml (m2 * nu + m3 * ms) (zrm (c ^ (s - 2)) (zop (s - 3) (j + 2) (CC (j + 1)))); hv h4 := zmr (c ^ (s - 2) *
  (j + 2) ^ (s - 3)) hpm; rw [nam] at h4; ex zlt (by(ds [A] at h12; rw [show 2 * m1 * d ^ (s - 3) + m2 * nu * c ^ (s -
  2) + m2 * d ^ (s - 4) + m3 * ms * c ^ (s - 2) + m3 * d ^ (s - 5) = (2 * m1 * d ^ (s - 3) + (m2 * d ^ (s - 4) + m3 * d
  ^ (s - 5))) + (m2 * nu + m3 * ms) * c ^ (s - 2) from by(acr0)]; ex CB h12 h3)) h4
private theorem odd_2k3 {s : ℕ} (hs : 5 ≤ s) (ho : s % 2 = 1) : ∃ k, s = 2 * k + 3 := ⟨(s - 2) / 2,
 by(hv h1 := odd_sub2 (zlt (zbl : 3 ≤ 5) hs) ho; hv h2 := CH (zlt (zbl : 2 ≤ 5) hs); rw [rf0 (3 : ℕ) = 1 + 2, ← CF, h1,
 h2])⟩
private theorem s8 [C4 α] {s c i j : ℕ} {B : LL α} {S : Finset α} {G : LLL α} {tHat : BTree} (hs5 : 5 ≤ s) (hodd : s %
 2 = 1) (hc : 1 ≤ c) (hcs : s - 2 ≤ c) (hB : Br B) (ha : CA s (Bu B)) (hS : B.flatten.toFinset ⊆ S) (hGf : Bu G = B)
 (hlc : DZ tHat = C5 G) (hsp : (∑ q : Fin (C5 G), (C5 G[q.1] - 1)) ≤ C5 B - 1) (hmg : (c * (j + 1)) ^ (s - 2) + c ^ (s
 - 2) * (j + 2) ^ (s - 3) ≤ (c * (j + 2)) ^ (s - 2)) (hl4 : C5 (Bu (Bu G)) ≤ (∑ q : Fin (C5 G), C5 (Bu (Al G q))) + C5
 (Bu (CS G)) + C5 (Bu (CT G)) + C5 (Bu (CU G))) (hal : #(BF G S) + (∑ q : Fin (C5 G), #(C9 G S q)) ≤ #S) (hsl : (∑ q :
 Fin (C5 G), C5 (Bu (Al G q))) ≤ muP s (i + 1) * ((∑ q : Fin (C5 G), #(C9 G S q)) + (c * (j + 1)) ^ (s - 2) * (C5 B -
 1))) (hfb : C5 (Bu (CS G)) ≤ muP (s - 1) (i + 1) * (#(BF G S) + (c * (j + 2)) ^ (s - 3) * (C5 B - 1))) (hlb : C5 (Bu
 (CT G)) ≤ muP (s - 1) (i + 1) * (#(BF G S) + (c * (j + 2)) ^ (s - 3) * (C5 B - 1))) (hhb : C5 (Bu (Bv G S)) ≤ muP s i
 * (#(BF G S) + c ^ (s - 2) * (C5 B - 1))) (hhf : totalFeathers tHat (BF G S) (Bv G S) ≤ nuP s i * (#(BF G S) + c ^ (s
 - 2) * (C5 B - 1))) (hfe1 : totalDoveFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G),
 totalDoveFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalDoveFeathers tHat (BF G S) (Bv G S) +
 C5 (Bu (CS G))) (hfe2 : totalHawkFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G),
 totalHawkFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalHawkFeathers tHat (BF G S) (Bv G S) +
 C5 (Bu (CT G))) (hlfe : ∀ q : Fin (C5 G), totalFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nuP s
 (i + 1) * ((C9 G S q).card + (c * (j + 1)) ^ (s - 2) * (C5 G[q.1] - 1))) (hfmb : C5 (Bu (supMidFeatherBlocks tHat G
 S)) ≤ muP (s - 2) (i + 1) * (#(supMidFeatherSet tHat G S) + (c * (j + 2)) ^ (s - 4) * (C5 B - 1))) (hgmb : C5 (Bu
 (supMidGoodBlocks tHat G S)) ≤ muP (s - 3) (i + 1) * (#(supMidGoodSet tHat G S) + (c * (j + 2)) ^ (s - 5) * (C5 B -
 1))) : C5 (Bu B) ≤ muP s (i + 1) * (#S + (c * (j + 2)) ^ (s - 2) * (C5 B - 1)) ∧ totalFeathers (ackTree c (i + 1) (j +
 1) (C5 B)) S B ≤ nuP s (i + 1) * (#S + (c * (j + 2)) ^ (s - 2) * (C5 B - 1)) := by(ob ⟨k, hke⟩ := odd_2k3 hs5 hodd;
 hv hs34 : s - 3 + 1 = s - 2 := by(rw [rf0 s - 3 = s - 2 - 1, CH (CI (zlt (zbl : 3 ≤ 5) hs5))]); hv hcj : (c * (j + 2))
 ^ (s - 3) * c = c ^ (s - 2) * (j + 2) ^ (s - 3) := by(rw [BO, ← hs34, BL, nms (c ^ (s - 3)), BP ((j + 2) ^ (s - 3)) c,
 ← nms]); ob ⟨hpm, hpn⟩ := (muP_nuP_happy (i := i + 1) (CC i)).2 s hs5 hodd; so [B6] at hpm hpn; hv hfeM :
 totalFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ nuP s (i + 1) * (#S + (c * (j + 2)) ^ (s - 2) * (C5 B -
 1)) := by(let C0 := (c * (j + 1)) ^ (s - 2); let C1 := c ^ (s - 2) * (j + 2) ^ (s - 3);
let C2 := (c * (j + 2)) ^ (s - 3); hv hlf := g7 (nuP s (i + 1)) C0 (C5 B - 1) hlfe hsp; hv h1 : nuP s i * c ^ (s - 2) ≤
 nuP s i * C1 := by(simpa [nms, C1] using zml (nuP s i * c ^ (s - 2)) (zop (s - 3) (j + 2) (CC (j + 1)))); hv h2 : 2 *
 muP (s - 1) (i + 1) * C2 ≤ 2 * muP (s - 1) (i + 1) * C1 := by(ds [C1, C2]; rw [← hcj]; ex zml _ (zrm _ hc)); hv hm :
 nuP s (i + 1) * C0 + nuP s i * c ^ (s - 2) + 2 * muP (s - 1) (i + 1) * C2 ≤ nuP s (i + 1) * (c * (j + 2)) ^ (s -
 2) := by(hv h0 := zml (nuP s (i + 1)) hmg; rw [nma] at h0; rf zlt (CB (zal h1 _) h2) ?_; rw [show nuP s (i + 1) * C0 +
 nuP s i * C1 + 2 * muP (s - 1) (i + 1) * C1 = nuP s (i + 1) * C0 + (nuP s i + 2 * muP (s - 1) (i + 1)) * C1
 from by(acr0)]; ex zlt (zal (zmr C1 hpn) _) h0); hv htf : totalFeathers (ackTree c (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q
 : Fin (C5 G), totalFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalFeathers tHat (BF G S) (Bv G
 S) + C5 (Bu (CS G)) + C5 (Bu (CT G)) := by(unfold totalFeathers; rw [AT]; ex zlt (CB hfe1 hfe2) (CX (by(ac)))); ex zlt
 htf (zlt (CB (CB (CB hlf hhf) hfb) hlb) (comb4a (le_add_comm hal) (by(rw [CF, ← ntm]; ex hpn)) (by(rw [show nuP s (i +
 1) * C0 + nuP s i * c ^ (s - 2) + muP (s - 1) (i + 1) * C2 + muP (s - 1) (i + 1) * C2 = nuP s (i + 1) * C0 + nuP s i *
 c ^ (s - 2) + 2 * muP (s - 1) (i + 1) * C2 from by(so [nam, ntm]; ac_rfl)]; ex hm))))); rf ⟨?_, hfeM⟩; hv hk1 : 1 ≤
 k := CO (Cc (hke ▸ hs5 : 2 * 1 + 3 ≤ 2 * k + 3)) (zbt); hv hod := pettie_odd_order_superblock_decomposition hk1 tHat G
 S hlc.symm (hGf.symm ▸ hB) (hke ▸ hGf.symm ▸ ha) (hGf.symm ▸ hS); rw [← hke] at hod; ob ⟨hmsp, hfd, hgd⟩ := hod;
 hv hs4 : 4 ≤ s := zlt (zbl : 4 ≤ 5) hs5; hv hm1 := o0 hs4 (CC i); hv hm2 := o0 (s := s - 1) (CI hs5) (CC i); rw [CY s
 1 1, CY s 1 2] at hm2; hv hpm' : 2 * muP (s - 1) (i + 1) + (muP (s - 2) (i + 1) * nuP s i + muP (s - 3) (i + 1) * muP
 s i) ≤ muP s (i + 1) := by(rw [← CF]; ex hpm); hv hmc := hmc_comb (j := j) (ms := muP s i) hs4 hcs hm1 hm2 (Or.inr
 hs5) hpm'; hv hfl : C5 (Bu (supMidFeatherBlocks tHat G S)) ≤ muP (s - 2) (i + 1) * (nuP s i * (#(BF G S) + c ^ (s - 2)
 * (C5 B - 1)) + (c * (j + 2)) ^ (s - 4) * (C5 B - 1)) := zlt hfmb (zml _ (zar (zlt hfd.2.2.2.2 hhf) _)); hv hgl : C5
 (Bu (supMidGoodBlocks tHat G S)) ≤ muP (s - 3) (i + 1) * (muP s i * (#(BF G S) + c ^ (s - 2) * (C5 B - 1)) + (c * (j +
 2)) ^ (s - 5) * (C5 B - 1)) := zlt hgmb (zml _ (zar (zlt hgd.2.2.2.2 hhb) _)); rw [hGf, hmsp] at hl4; rf zlt hl4 (zlt
 (CB (CB (CB hsl hfb) hlb) (CB hfl hgl)) (comb_nest4 (le_add_comm hal) hpm (zlt (zal hmc _) (by(rw [← nma]; ex zml _
 hmg))))))
/-- Pettie (2015) Lemma 5.3 (`doi:10.1145/2794075`): all-order blocked length and odd-order feather upper bounds. -/
theorem pettie_lemma5_3_blocked_bound.{u} : ∀ (s : ℕ), 2 ≤ s → ∀ (c : ℕ), 1 ≤ c → s - 2 ≤ c → ∀ (i j : ℕ) {α : Type u}
 [C4 α] (B : LL α) (S : Finset α), B ≠ [] → Br B → CA s (Bu B) → B.flatten.toFinset ⊆ S → C5 B ≤ (ackP i j) ^ c → C5
 (Bu B) ≤ muP s i * (#S + (c * (j + 1)) ^ (s - 2) * (C5 B - 1)) ∧ (5 ≤ s → s % 2 = 1 → totalFeathers (ackTree c i j (C5
 B)) S B ≤ nuP s i * (#S + (c * (j + 1)) ^ (s - 2) * (C5 B - 1))) := by
 it s; induction s using Nat.strongRecOn with
 | ind s ihs => E(it hs c hc hcs i; induction i with
  | zero => E(intro j α _ B S hne hB ha hS hl; hv hl2 : C5 B ≤ 2 ^ (c * (j + 1)) := by(rw [C8, ← Nat.pow_mul, BP] at hl;
  ex hl); hv hb := AE s hs (c * (j + 1)) (Bz hc (CC j)) B S hne hB ha hS hl2; hv hm0 := k6.1 s hs; hv hpm : 1 ≤ muP s
   0 := zlt (zop (s - 1) 2 (zbt)) hm0; rf ⟨by(rw [nma]; ex zlt hb (CB (zmr _ hm0) (zlm _ hpm))), fun hs5 hodd => by(so
   [ackTree]; ex g8 hs5 (Bz hc (CC j)) (k6.2 s hs5 hodd) B S hne hB ha hS hl2)⟩)
  | succ i ihi => E(it j; induction j with
   | zero => E(intro α _ B S hne hB ha hS hl; hv h0 := ihi 0 B S hne hB ha hS (zlt hl by(rw [ackP_succ_zero]; ex zpl (C3
    i 0) c)); rf ⟨zlt h0.1 (zmr _ (o7.1 s i hs)), fun hs5 hodd => ?_⟩; hv hmn : ∀ k, nuP s 0 ≤ nuP s k := fun k =>
    by(induction k with | zero => ex le_refl _ | succ k ik => ex zlt ik (o7.2 s k hs5 hodd)); so [ackTree, Cl, nmo];
    ex g8 hs5 hc (zlt (k6.2 s hs5 hodd) (hmn (i + 1))) B S hne hB ha hS by(simpa [ackP_succ_zero] using hl))
   | succ j ihj => E(intro α _ B S hne hB ha hS hl; bc hs2 : s = 2; R(R(sb hs2; sor [muP, show ¬ (2 : ℕ) ≤ 1 from znle
    rfl, Nat.sub_self, Nat.pow_zero, nom]; rf ⟨?_, fun h5 => Ck h5 (znle rfl)⟩; bc hSn : S.Nonempty;
     E(hv hs2b := ds2_blocked_length_le_sharp hB ha hS hSn hne; hv hb1 : C5 B ≤ 2 * (C5 B - 1) + 2 := by(rw [ntm];
     nth_rw 1 [← CH (zlp hne)]; rw [CF]; ex zal (zlt (zbl : 1 ≤ 2) (CE 2 _)) _); hv hb2 : 2 * #S + C5 B ≤ 2 * (#S + (C5
     B - 1)) + 2 := by(rw [nma, CF (2 * #S)]; ex zal hb1 _); ex zlt hs2b (Cy hb2)); E(rw
     [Finset.not_nonempty_iff_eq_empty.mp hSn] at hS; rw [eq_nil_of_toFinset_subset_empty hS]; simp))); R(bc hs3 : s =
     3; E(R(sb hs3; hv h3 := ds3_blocked_ack_pow_bound hc (i + 1) (j + 1) B S hne hB ha hS hl; rf ⟨?_, fun h5 => Ck h5
     (znle rfl)⟩; rw [show muP 3 (i + 1) = 3 * (i + 2) from by(sp [muP]), rf0 3 - 2 = 1, Co]; hv ha1 : 2 * (i + 2) + 2
     ≤ 3 * (i + 2) := by(rw [rf0 (3 : ℕ) = 2 + 1, nam 2 1 (i + 2), nom]; ex zal (CE 2 i) _); hv ha2 : 3 * (i + 2) - 2 ≤
     3 * (i + 2) := CM _ _; rw [nms (3 * (i + 2) - 2)] at h3; rw [nma]; ex zlt h3 (CB (zmr S.card ha1) (zmr _ ha2))));
    E(hv hs4 : 4 ≤ s := CJ (CJ hs (Ne.symm hs2)) (Ne.symm hs3); bc hsm : C5 B ≤ (ackP (i + 1) j) ^ c; E(R(hv hp := ihj
     B S hne hB ha hS hsm; hv hpl := zpl (zml c (CG (j + 1) 1)) (s - 2); rf ⟨zlt hp.1 (zml _ (zal (zmr _ hpl) _)), fun
     hs5 hodd => ?_⟩; unfold ackTree; dsimp only; sor [hsm]; ex zlt (hp.2 hs5 hodd) (zml _ (zal (zmr _ hpl) _))));
     E(let w := ackP (i + 1) j; let W := w ^ c; let G := cL W B; let tHat := ackTree c i (w - 1) (C5 G);
     let subs := (G.map C5).map (ackTree c (i + 1) j); ob ⟨hw2, _, hGf, _, hGe, hGp, hGW, hGle, hsp, hlc, _, _,
     hfe_fn⟩ := f5 hc B S hne hB hl hsm; ob ⟨hl4, hloc, hal, hfst, hlst, hhat, hmid⟩ := AA (zlt (zbl : 3 ≤ 4) hs4) G S
     (hGf.symm ▸ hB) (hGf.symm ▸ ha) (hGf.symm ▸ hS); hv hw0 : 0 < w := BE (zbt : 0 < 2) hw2; hv hcw : (c * w) ^ (s -
     2) * (C5 G - 1) ≤ c ^ (s - 2) * (C5 B - 1) := by(have : w ^ (s - 2) ≤ W := zpr hw0 hcs; rw [BO, nms]; ex zml _
     (zlt (zmr _ this) hGW)); hv hsubB : ∀ {β : Type u} [C4 β] (r : ℕ) (hr : 2 ≤ r) (hrlt : r < s) (X : LL β) (T :
     Finset β), Br X → CA r (Bu X) → C5 X = C5 (Bu G) → X.flatten.toFinset ⊆ T → C5 (Bu X) ≤ muP r (i + 1) * (#T + (c *
     (j + 2)) ^ (r - 2) * (C5 B - 1)) := fun r hr hrlt X T h1 h2 h3 h4 => by(hv hG : C5 X = C5 B := h3.trans (Ay C5
     hGf); hv h := (ihs r hrlt hr c hc (zlt (D2 hrlt.le 2) hcs) (i + 1) (j + 1) X T (znn by(rw [hG]; ex zlp hne)) h1 h2
     h4 by(rw [hG]; ex hl)).1; rw [hG] at h; ex h); hv hs_pos : 0 < s := BE (zbt : 0 < 4) hs4; hv hs1_2 : 2 ≤ s -
     1 := CI (zlt (zbl : 3 ≤ 4) hs4); hv hs1_lt : s - 1 < s := Nat.sub_lt hs_pos Nat.one_pos; hv hfb := hsubB (s - 1)
     hs1_2 hs1_lt _ _ hfst.1 hfst.2.1 hfst.2.2.1 hfst.2.2.2; hv hlb := hsubB (s - 1) hs1_2 hs1_lt _ _ hlst.1 hlst.2.1
     hlst.2.2.1 hlst.2.2.2; rw [CY s 1 2] at hfb hlb; hv hsl : (∑ q : Fin (C5 G), C5 (Bu (Al G q))) ≤ muP s (i + 1) *
     ((∑ q : Fin (C5 G), #(C9 G S q)) + (c * (j + 1)) ^ (s - 2) * (C5 B - 1)) := g7 (muP s (i + 1)) ((c * (j + 1)) ^ (s
     - 2)) (C5 B - 1) (fun q => by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm q.isLt); hv hq := (ihj _ _ (znn by(rw [(hloc
     q).2.2.1]; ex g1)) (hloc q).1 (hloc q).2.1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).1; rwa [(hloc q).2.2.1]
     at hq)) hsp; hv hhb2 := ihi (w - 1) _ _ (znn by(rw [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.1 hhat.2.2.2 by(rw
     [hhat.2.2.1]; ex hGle); hv hhb : C5 (Bu (Bv G S)) ≤ muP s i * (#(BF G S) + c ^ (s - 2) * (C5 B -
     1)) := by(hv h1 := hhb2.1; rw [hhat.2.2.1, CH hw0] at h1; ex zlt h1 (zml _ (zal hcw _))); hv hmg : (c * (j + 1)) ^
     (s - 2) + c ^ (s - 2) * (j + 2) ^ (s - 3) ≤ (c * (j + 2)) ^ (s - 2) := by(hv h1 := s4 (j := j + 1) (k := s - 2)
     (CI (zlt (zbl : 3 ≤ 4) hs4)); rw [CY s 2 1] at h1; rw [BO, BO, ← nma]; ex zml _ h1); bc hev : s % 2 = 0; E(R(rf
     ⟨?_, fun _ hodd => Ck (hev.symm.trans hodd) (zneq rfl)⟩; hv hs2_lt : s - 2 < s := Nat.sub_lt hs_pos (zbt);
     hv hmb := hsubB (s - 2) (CI hs4) hs2_lt _ _ hmid.1 hmid.2.1 hmid.2.2.1 hmid.2.2.2.1; rw [CY s 2 2] at hmb;
     hv hhp := (muP_nuP_happy (i := i + 1) (CC i)).1 s hs4 hev; so [B6] at hhp; hv hm1 := o0 hs4 (CC i); hv hmc : 2 *
     muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3) + muP (s - 2) (i + 1) * muP s i * c ^ (s - 2) + muP (s - 2) (i + 1)
     * (c * (j + 2)) ^ (s - 4) ≤ muP s (i + 1) * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by( hv h := hmc_comb (j := j)
     (ms := 0) hs4 hcs hm1 (Cn _) (Or.inl rfl) hhp; rw [Nat.zero_mul, Nat.zero_mul, Cr, Cr] at h; ex h); hv hml : C5
     (Bu (CU G)) ≤ muP (s - 2) (i + 1) * (muP s i * (#(BF G S) + c ^ (s - 2) * (C5 B - 1)) + (c * (j + 2)) ^ (s - 4) *
     (C5 B - 1)) := zlt hmb (zml _ (zar (zlt (zlt (CE _ _) hmid.2.2.2.2) hhb) _)); rw [hGf] at hl4; rf zlt hl4.le (zlt
     (CB (CB (CB hsl hfb) hlb) hml) (comb_nest3 (le_add_comm hal) hhp (zlt (zal hmc _) (by(rw [← nma]; ex zml _
     hmg))))))); E(hv hodd : s % 2 = 1 := odd_mod_one hev; hv hs4ne : s ≠ 4 := fun h => by(rw [h] at hodd; eK hodd
     (zneq rfl)); hv hs5 : 5 ≤ s := CJ hs4 (Ne.symm hs4ne); ob ⟨k, hke⟩ := odd_2k3 hs5 hodd; hv hhf : totalFeathers
     tHat (BF G S) (Bv G S) ≤ nuP s i * (#(BF G S) + c ^ (s - 2) * (C5 B - 1)) := by(hv h1 := hhb2.2 hs5 hodd; rw
     [hhat.2.2.1, CH hw0] at h1; ex zlt h1 (zml _ (zal hcw _))); hv hfe := hfe_fn tHat subs rfl rfl; hv hlfe : ∀ q :
     Fin (C5 G), totalFeathers (ackTree c (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nuP s (i + 1) * (#(C9 G S q) +
     (c * (j + 1)) ^ (s - 2) * (C5 G[q.1] - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm q.isLt); hv hq := (ihj _
     _ (znn by(rw [(hloc q).2.2.1]; ex g1)) (hloc q).1 (hloc q).2.1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).2
     hs5 hodd; rwa [(hloc q).2.2.1] at hq); hv hk1 : 1 ≤ k := CO (Cc (hke ▸ hs5 : 2 * 1 + 3 ≤ 2 * k + 3)) (zbt);
     hv hod := pettie_odd_order_superblock_decomposition hk1 tHat G S hlc.symm (hGf.symm ▸ hB) (hke ▸ hGf.symm ▸ ha)
     (hGf.symm ▸ hS); rw [← hke] at hod; ob ⟨_, hfd, hgd⟩ := hod; hv hfmb := hsubB (s - 2) (CI hs4) (Nat.sub_lt hs_pos
     (zbt)) _ _ hfd.1 hfd.2.1 hfd.2.2.1 hfd.2.2.2.1; hv hgmb := hsubB (s - 3) (CI hs5) (Nat.sub_lt hs_pos (zbt)) _ _
     hgd.1 hgd.2.1 hgd.2.2.1 hgd.2.2.2.1; rw [CY s 2 2] at hfmb; rw [CY s 3 2] at hgmb; hv hr := s8 hs5 hodd hc hcs hB
     ha hS hGf hlc hsp hmg hl4.le hal hsl hfb hlb hhb hhf hfe.1 hfe.2.1 hlfe hfmb hgmb; ex ⟨hr.1, fun _ _ =>
     hr.2⟩)))))))
/-- Pettie (2015) Lemma 7.8 quadratic order-4 feather coefficient `ν'_i = 3 C(i + 2, 2) + 3`. -/
def nu1P (i : ℕ) : ℕ := 3 * C7 (i + 2) 2 + 3
/-- Pettie (2015) Lemma 7.8 cubic order-5 feather coefficient `ν''_i = 6 C(i + 3, 3) + 8 (i + 1)`. -/
def nu2P (i : ℕ) : ℕ := 6 * C7 (i + 3) 3 + 8 * (i + 1)
/-- Pettie (2015) Lemma 7.8 sharp order-5 length coefficient `μ_{5, i}^{tight} = (i + 1) · 2^{i + 9}`. -/
def mu5Tight (i : ℕ) : ℕ := (i + 1) * 2 ^ (i + 9)
private theorem b5 (i : ℕ) : C7 (i + 3) 3 * 6 = (i + 3) * (i + 2) * (i + 1) := by
 induction i with | zero => rfl | succ n ih => E(rw [Am (n + 3) 2, nam, ih, rf0 n + 1 + 3 = n + 4, rf0 n + 1 + 2 = n +
 3, rf0 n + 1 + 1 = n + 2]; hv h2 := x7 (n + 3); rwf n + 3 - 1 => n + 2 at h2; rw [rf0 (6 : ℕ) = 2 * 3, ← nms, BP (C7
  (n + 3) 2) 2, h2, show (n + 3) * (n + 2) * 3 + (n + 3) * (n + 2) * (n + 1) = (n + 3) * (n + 2) * (3 + (n + 1))
  from by(rw [← nma]), rfa 3 + (n + 1) = n + (3 + 1)]; ac_rfl)
private theorem nu2P_le_cubic (i : ℕ) : nu2P i ≤ (i + 3) ^ 3 + 8 * (i + 1) := by(unfold nu2P; rf zar ?_ _; rw [BP 6, b5
 i]; rw [show (i + 3) ^ 3 = (i + 3) * (i + 3) * (i + 3) from by(rw [BL, Cq])]; ex zmm (zml (i + 3) (CL (i + 2))) (zlt
 (CL (i + 1)) (CL (i + 2))))
private theorem cube_double (m : ℕ) : (m + 9) ^ 3 ≤ 2 * (m + 8) ^ 3 := by(hv ha1 : 8 * (m + 9) ≤ 9 * (m + 8) := by(rw
 [nma, nma]; ex zar (zmr m (zbl : 8 ≤ 9)) 72); rf CO ?_ (zbt : 0 < 512); rwf (512 : ℕ) => 8 ^ 3; rw [← BO]; rf zlt (zpl
 ha1 3) ?_; rw [BO]; rwf 9 ^ 3 => 729; rw [show 8 ^ 3 * (2 * (m + 8) ^ 3) = 1024 * (m + 8) ^ 3 from by(rw [← nms];
 rfl)]; ex zmr _ (zbl : 729 ≤ 1024))
private theorem q6_c4_core : ∀ n : ℕ, (n + 2) * ((n + 3) ^ 3 + 8 * (n + 1)) ≤ 2 ^ (n + 8)
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 => zbl | m + 7 => by(hv ha1 : 7 * (m + 9) ≤ 8 * (m + 8) := by(rw [nma, nma]; ex CB (zmr m
  (zbl : 7 ≤ 8)) (zbl : 63 ≤ 64)); hv ha2 : 9 * (m + 10) ≤ 10 * (m + 9) := by(rw [nma, nma]; ex zar (zmr m (zbl : 9 ≤
   10)) 90); hv hmul := zmm ha1 (zpl ha2 3); hv hc1 : (m + 9) * (m + 10) ^ 3 ≤ 2 * ((m + 8) * (m + 9) ^ 3) := by(rf CO
   ?_ (zbt : 0 < 5103); rw [show 5103 * ((m + 9) * (m + 10) ^ 3) = (7 * (m + 9)) * (9 * (m + 10)) ^ 3 from by(rw [BO,
   rf0 (5103 : ℕ) = 7 * 9 ^ 3]; ac_rfl)]; rf zlt hmul ?_; rw [BO, show 8 * (m + 8) * (10 ^ 3 * (m + 9) ^ 3) = 8000 *
   ((m + 8) * (m + 9) ^ 3) from by(rw [rf0 (10 : ℕ) ^ 3 = 1000, rf0 (8000 : ℕ) = 8 * 1000]; ac_rfl), show 5103 * (2 *
   ((m + 8) * (m + 9) ^ 3)) = 10206 * ((m + 8) * (m + 9) ^ 3) from by(rw [← nms])]; ex zmr _ (zbl : 8000 ≤ 10206));
   hv hc2 : (m + 9) * (8 * (m + 8)) ≤ 2 * ((m + 8) * (8 * (m + 7))) := by(rwac 2 * ((m + 8) * (8 * (m + 7))) => (2 * (m
   + 7)) * (8 * (m + 8)); rf zmr _ ?_; rw [nma, ntm]; ex CB (CG m m) (zbl : 9 ≤ 14)); hv hs : (m + 9) * ((m + 10) ^ 3 +
   8 * (m + 8)) ≤ 2 * ((m + 8) * ((m + 9) ^ 3 + 8 * (m + 7))) := by(rw [nma (m + 9), nma (m + 8), nma 2]; ex CB hc1
   hc2); rwf m + 7 + 8 => (m + 6 + 8) + 1; rw [BL 2 (m + 6 + 8), BP _ 2]; ex zlt hs (zml 2 (q6_c4_core (m + 6))))
private theorem q6_c4 (n : ℕ) : 3 * (n + 2) * ((n + 3) ^ 3 + 8 * (n + 1)) ≤ 3 * 2 ^ (n + 8) := by(rw [nms]; ex zml 3
 (q6_c4_core n))
private theorem q6 (i : ℕ) : nu1P i + 3 * (i + 2) = nu1P (i + 1) ∧ nu2P i + 2 * (nu1P (i + 1) + 1) = nu2P (i + 1) ∧ 2 *
 muP 4 (i + 1) + muP 3 (i + 1) * nu2P i + 2 * mu5Tight i ≤ mu5Tight (i + 1) := by(hv h1 : nu1P i + 3 * (i + 2) = nu1P
 (i + 1) := by(unfold nu1P; rw [Am (i + 2) 1, Ak, rf0 Nat.succ 1 = 2]; so [nma]; ac_rfl); hv h2 : nu2P i + 2 * (nu1P (i
 + 1) + 1) = nu2P (i + 1) := by(unfold nu2P nu1P; rw [Am (i + 3) 2, rf0 Nat.succ 2 = 3, rf0 i + 1 + 2 = i + 3]; so
 [nma, ← nms 2 3]; rw [rf0 2 * 3 = 6, CF (6 * C7 (i + 3) 2) 6 (2 * 1), rf0 6 + 2 * 1 = 8 * 1]; ac_rfl); rf ⟨h1, h2,
 ?_⟩; hv hm4 : muP 4 (i + 1) ≤ 2 ^ (i + 6) := by(rw [muP_four]; ex CM _ _); hv hp := zlt (zml (3 * (i + 2))
 (nu2P_le_cubic i)) (q6_c4 i); rw [show muP 3 (i + 1) = 3 * (i + 2) from by(sp [muP])]; unfold mu5Tight; hv hm4_8 : 2 *
 muP 4 (i + 1) ≤ 2 ^ (i + 8) := by(rw [rf0 i + 8 = (i + 6) + 2, Bx, rf0 (2 : ℕ) ^ 2 = 4]; ex zlt (zml 2 hm4) (zlt (BP 2
 _).le (zml _ (zbl : 2 ≤ 4)))); rf zlt (zar (CB hm4_8 hp) _) ?_; rw [show 2 ^ (i + 8) + 3 * 2 ^ (i + 8) = 2 ^ (i + 10)
 from by(rw [show 2 ^ (i + 8) + 3 * 2 ^ (i + 8) = (1 + 3) * 2 ^ (i + 8) from by(rw [nam, nom]), rf0 (1 + 3 : ℕ) = 2 ^
 2, rfa i + 10 = 2 + (i + 8), Bx 2 2 (i + 8)])]; rw [show 2 * ((i + 1) * 2 ^ (i + 9)) = (i + 1) * 2 ^ (i + 10)
 from by(rw [rfa i + 1 + 9 = (i + 9) + 1, BL 2 (i + 9)]; ac_rfl)]; rw [show 2 ^ (i + 10) + (i + 1) * 2 ^ (i + 10) = (i
 + 2) * 2 ^ (i + 10) from by(nth_rw 1 [← nom (2 ^ (i + 10))]; rw [← nam, CD 1 (i + 1)])])
private theorem m3 [C4 α] {i k : ℕ} (hk : 1 ≤ k) (B : LL α) (S : Finset α) (c2 : B ≠ []) (hB : Br B) (hS :
 B.flatten.toFinset ⊆ S) (hl : C5 B ≤ 2 ^ k) : (CA 4 (Bu B) → totalDoveFeathers (balBTree k (C5 B)) S B ≤ nu1P i * (#S
 + k ^ 2 * (C5 B - 1)) ∧ totalHawkFeathers (balBTree k (C5 B)) S B ≤ nu1P i * (#S + k ^ 2 * (C5 B - 1))) ∧ (CA 5 (Bu B)
 → totalFeathers (balBTree k (C5 B)) S B ≤ nu2P i * (#S + k ^ 3 * (C5 B - 1)) ∧ C5 (Bu B) ≤ mu5Tight i * (#S + k ^ 3 *
 (C5 B - 1))) := by(hv h1 : 6 ≤ nu1P i := zar (zml 3 (Nat.choose_pos (CE 2 i))) 3; hv h2 : 14 ≤ nu2P i := CB (zml 6
 (Nat.choose_pos (CE 3 i))) (zml 8 (CC i)); hv h3 : 512 ≤ mu5Tight i := zlt (zbl : 512 ≤ 1 * 2 ^ 9) (zmm (CC i) (zpr
 (zbt) (CE 9 i))); cn; R(it c5; hv c1 := g9 k hk 4 (zbl) B S c2 hB c5 hS hl; rwf 4 - 2 => 2 at c1; so [Nat.reducePow]
 at c1; rw [nma]; ex ⟨zlt c1.1 (CB (zmr _ (zlt (zbl : 4 ≤ 6) h1)) (zlm _ (zlt (zbl : 1 ≤ 6) h1))), zlt c1.2 (CB (zmr _
 (zlt (zbl : 4 ≤ 6) h1)) (zlm _ (zlt (zbl : 1 ≤ 6) h1)))⟩); R(it c4; hv c1 := a0 k hk B S c2 hB c4 hS hl; hv c3 := AE 5
 (zbl) k hk B S c2 hB c4 hS hl; rw [rf0 5 - 1 = 4, rf0 5 - 2 = 3] at c3; so [Nat.reducePow] at c3; rw [nma, nma]; ex
 ⟨zlt c1 (CB (zmr _ (zlt (zbl : 10 ≤ 14) h2)) (zlm _ (zlt (zbl : 1 ≤ 14) h2))), zlt c3 (CB (zmr _ (zlt (zbl : 16 ≤ 512)
 h3)) (zlm _ (zlt (zbl : 1 ≤ 512) h3)))⟩))
private theorem b4 [C4 α] {i j w : ℕ} {B : LL α} {S : Finset α} {G : LLL α} {c1 : BTree} (e2 : B ≠ []) (hB : Br B) (hS
 : B.flatten.toFinset ⊆ S) (hl : C5 B ≤ ackP (i + 1) (j + 1) ^ 3) (c6 : Bu G = B) (d4 : (∑ q : Fin (C5 G), (C5 G[q.1] -
 1)) ≤ C5 B - 1) (c5 : (3 * w) ^ 2 * (C5 G - 1) ≤ 9 * (C5 B - 1)) (c8 : totalDoveFeathers (ackTree 3 (i + 1) (j + 1)
 (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) +
 totalDoveFeathers c1 (BF G S) (Bv G S) + C5 (Bu (CS G))) (c7 : totalHawkFeathers (ackTree 3 (i + 1) (j + 1) (C5 B)) S
 B ≤ (∑ q : Fin (C5 G), totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalHawkFeathers c1
 (BF G S) (Bv G S) + C5 (Bu (CT G))) (e5 : CA 4 (Bu B)) (d9 : totalDoveFeathers c1 (BF G S) (Bv G S) ≤ nu1P i * (#(BF G
 S) + (3 * w) ^ 2 * (C5 G - 1)) ∧ totalHawkFeathers c1 (BF G S) (Bv G S) ≤ nu1P i * (#(BF G S) + (3 * w) ^ 2 * (C5 G -
 1))) (d7 : ∀ q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nu1P (i + 1) *
 (#(C9 G S q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1)) ∧ totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q)
 (Al G q) ≤ nu1P (i + 1) * (#(C9 G S q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1))) : totalDoveFeathers (ackTree 3 (i + 1)
 (j + 1) (C5 B)) S B ≤ nu1P (i + 1) * (#S + (3 * (j + 2)) ^ 2 * (C5 B - 1)) ∧ totalHawkFeathers (ackTree 3 (i + 1) (j +
 1) (C5 B)) S B ≤ nu1P (i + 1) * (#S + (3 * (j + 2)) ^ 2 * (C5 B - 1)) := by(ob ⟨_, _, e4, c3, c2, _, _⟩ := AA (zbl : 3
 ≤ 4) G S (c6.symm ▸ hB) (c6.symm ▸ e5) (c6.symm ▸ hS); hv d5 := (q6 i).1; hv c4 : ∀ (X : LL α), Br X → CA 3 (Bu X) →
 C5 X = C5 B → X.flatten.toFinset ⊆ BF G S → C5 (Bu X) ≤ 3 * (i + 2) * (#(BF G S) + 3 * (j + 2) * (C5 B - 1)) := fun X
 h1 h2 h3 h4 => by(hv h := (pettie_lemma5_3_blocked_bound 3 (zbl) 3 (zbl) (zbl) (i + 1) (j + 1) X _ (znn by(rw [h3]; ex
 zlp e2)) h1 h2 h4 by(rw [h3]; ex hl)).1; rwa [h3, show muP 3 (i + 1) = 3 * (i + 2) from by(sp [muP]), rf0 3 - 2 = 1,
 Co] at h); hv e0 := c4 _ c3.1 c3.2.1 (c3.2.2.1.trans (Ay C5 c6)) c3.2.2.2; hv d6 := c4 _ c2.1 c2.2.1 (c2.2.2.1.trans
 (Ay C5 c6)) c2.2.2.2; hv d3 := g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2) (C5 B - 1) (fun q => (d7 q).1) d4; hv d2 := g7
 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2) (C5 B - 1) (fun q => (d7 q).2) d4; hv e3 : nu1P (i + 1) * (3 * (j + 1)) ^ 2 + nu1P
 i * 9 + 3 * (i + 2) * (3 * (j + 2)) ≤ nu1P (i + 1) * (3 * (j + 2)) ^ 2 := by( hv h1 : (3 * (j + 2)) ^ 2 = (3 * (j +
 1)) ^ 2 + 9 * (2 * j + 3) := by( rw [BO, BO, rf0 (3 : ℕ) ^ 2 = 9, rf0 j + 2 = (j + 1) + 1, sq_succ (j + 1), CF ((j +
 1) ^ 2), show 2 * (j + 1) + 1 = 2 * j + 3 from by(rw [nma 2 j 1]), nma 9]); hv ha := zml (nu1P i) (zrm 9 (CC (2 * j +
 2))); hv hb := zml (3 * (i + 2)) (show 3 * (j + 2) ≤ 9 * (2 * j + 3) from by(rw [nma 3 j 2, nma 9 (2 * j) 3, ← nms 9 2
 j]; ex CB (zmr j (zbl : 3 ≤ 18)) (zbl : 6 ≤ 27))); rw [h1, nma (nu1P (i + 1))]; nth_rw 3 [← d5]; rw [nam (nu1P i) (3 *
 (i + 2)) (9 * (2 * j + 3))]; ex le_eq_trans (by(acr0)) (zal (CB ha hb) (nu1P (i + 1) * (3 * (j + 1)) ^ 2)));
 hv e1 := zlt d9.1 (zml _ (zal c5 #(BF G S))); hv d8 := zlt d9.2 (zml _ (zal c5 #(BF G S))); hv hbnd := comb3a (m := C5
 B - 1) (le_add_comm e4) d5.le e3; ex ⟨zlt c8 (zlt (CB (CB d3 e1) e0) hbnd), zlt c7 (zlt (CB (CB d2 d8) d6) hbnd)⟩)
private theorem b2.{u} {α : Type u} [C4 α] {i j w : ℕ} {B : LL α} {S : Finset α} {G : LLL α} {tHat : BTree} (hne : B ≠
 []) (hB : Br B) (hS : B.flatten.toFinset ⊆ S) (hl : C5 B ≤ ackP (i + 1) (j + 1) ^ 3) (hGf : Bu G = B) (hlc : DZ tHat =
 C5 G) (hsp : (∑ q : Fin (C5 G), (C5 G[q.1] - 1)) ≤ (C5 B) - 1) (hcw3 : (3 * w) ^ 3 * (C5 G - 1) ≤ 27 * (C5 B - 1))
 (hfe3 : totalDoveFeathers (ackTree 3 (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i
 + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalDoveFeathers tHat (BF G S) (Bv G S) + (∑ q : Fin (C5 G),
 totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supFstSet G S q) (Ao G q)) + #(BF G S)) (hfe4 : totalHawkFeathers
 (ackTree 3 (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G
 S q) (Al G q)) + totalHawkFeathers tHat (BF G S) (Bv G S) + (∑ q : Fin (C5 G), totalHawkFeathers (ackTree 3 (i + 1) j
 (C5 G[q.1])) (supLstSet G S q) (Aq G q)) + #(BF G S)) (ha5 : CA 5 (Bu B)) (hh5 : totalFeathers tHat (BF G S) (Bv G S)
 ≤ nu2P i * (#(BF G S) + (3 * w) ^ 3 * (C5 G - 1)) ∧ C5 (Bu (Bv G S)) ≤ mu5Tight i * (#(BF G S) + (3 * w) ^ 3 * (C5 G -
 1))) (hl5 : ∀ q : Fin (C5 G), totalFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nu2P (i + 1) *
 ((C9 G S q).card + (3 * (j + 1)) ^ 3 * (C5 G[q.1] - 1)) ∧ C5 (Bu (Al G q)) ≤ mu5Tight (i + 1) * (#(C9 G S q) + (3 * (j
 + 1)) ^ 3 * (C5 G[q.1] - 1))) (hfd : ∀ q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supFstSet
 G S q) (Ao G q) ≤ nu1P (i + 1) * (#(supFstSet G S q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1))) (hlh : ∀ q : Fin (C5 G),
 totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supLstSet G S q) (Aq G q) ≤ nu1P (i + 1) * (#(supLstSet G S q) +
 (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1))) : totalFeathers (ackTree 3 (i + 1) (j + 1) (C5 B)) S B ≤ nu2P (i + 1) * (#S + (3
 * (j + 2)) ^ 3 * (C5 B - 1)) ∧ C5 (Bu B) ≤ mu5Tight (i + 1) *
  (#S + (3 * (j + 2)) ^ 3 * (C5 B - 1)) := by
 ob ⟨hl4, _, hal, hfst, hlst, _, _⟩ := AA (zbl : 3 ≤ 5) G S (hGf.symm ▸ hB) (hGf.symm ▸ ha5) (hGf.symm ▸ hS);
  hv hpt := x8 G S (hGf.symm ▸ hS); ob ⟨_, hs2, hs3⟩ := q6 i; hv hhf := zlt hh5.1 (zml _ (zal hcw3 _)); hv hhl := zlt
  hh5.2 (zml _ (zal hcw3 _)); hv hcub : ∀ n, (3 * (n + 2)) ^ 3 = (3 * (n + 1)) ^ 3 + 27 * (3 * n ^ 2 + 9 * n +
  7) := fun n => by(rw [BO, BO, rf0 (3 : ℕ) ^ 3 = 27, ← nma 27]; cg1; let p := n + 1; rw [rf0 n + 2 = p + 1, show p ^ 3
  + (3 * n ^ 2 + 9 * n + 7) = p ^ 3 + (3 * p ^ 2 + 3 * p + 1) from by(ds [p]; rw [sq_succ n, nma 3, nma 3, nma 3, rf0
  (9 : ℕ) = 3 * 2 + 3, nam (3 * 2) 3 n, nms 3 2 n, rf0 (7 : ℕ) = 3 * 1 + 3 * 1 + 1]; ac_rfl), BL, sq_succ p, nma _ p 1,
  nam, nam, nmo, nom, ← BL p 2, nms 2, ← Cq p, rf0 (3 : ℕ) = 2 + 1, nam 2 1 (p ^ 2), nam 2 1 p, nom]; ac_rfl);
  let D := 27 * (3 * j ^ 2 + 9 * j + 7); hv hpoly1 : 27 ≤ D := zrm 27 (Nat.add_pos_right _ (CC 6)); hv hpoly3 : 9 * (j
  + 2) ^ 2 ≤ D := by(ds [D]; rw [rf0 (27 : ℕ) = 9 * 3, nms 9 3]; rf zml 9 ?_; rw [Cq (j + 2), nma 3, nma 3, ← nms 3 3,
  ← nms 3 9, show (j + 2) * (j + 2) = j ^ 2 + 4 * j + 4 from by(rw [Cq, nam, nma, nma 2 j 2, rf0 2 * 2 = 4, show 4 * j
  = 2 * j + 2 * j from by(rw [rf0 (4 : ℕ) = 2 + 2, nam])]; ac_rfl)]; ex CB (CB (zlm _ (zbt : 0 < 3 * 3)) (zmr j (zbl :
  4 ≤ 27))) (zbl : 4 ≤ 21)); hv hpoly2 : (3 * (j + 1)) ^ 2 ≤ D := by(rw [BO, rf0 (3 : ℕ) ^ 2 = 9]; ex zlt (zml 9 (zpl
  (CL _) 2)) hpoly3); hv hpoly4 : 27 + 3 * (j + 2) + 1 ≤ D := by(ds [D]; rw [nma 27, nma 27, nma 3 j 2, show 27 + (3 *
  j + 3 * 2) + 1 = 3 * j + 34 from by(rwac 27 + (3 * j + 3 * 2) + 1 => 3 * j + (27 + 3 * 2 + 1)), ← nms 27 9]; ex CB
  (zlt (zmr j (zbl : 3 ≤ 243)) (CE _ _)) (zbl : 34 ≤ 189));
  hv hfe5 : totalFeathers (ackTree 3 (i + 1) (j + 1) (C5 B)) S B ≤ nu2P (i + 1) * (#S + (3 * (j + 2)) ^ 3 * (C5 B -
   1)) := by(hv lfe := g7 (nu2P (i + 1)) ((3 * (j + 1)) ^ 3) (C5 B - 1) (fun q => (hl5 q).1) hsp; hv fdf := hpt.2.1 ▸
   g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2) (C5 B - 1) hfd hsp; hv lhf := hpt.2.2 ▸ g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2)
   (C5 B - 1) hlh hsp; hv htf : totalFeathers (ackTree 3 (i + 1) (j + 1) (C5 B)) S B ≤ (∑ q : Fin (C5 G), totalFeathers
   (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)) + totalFeathers tHat (BF G S) (Bv G S) + (∑ q : Fin (C5 G),
   totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supFstSet G S q) (Ao G q)) + (∑ q : Fin (C5 G),
   totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supLstSet G S q) (Aq G q)) + 2 * #(BF G S) := by(unfold
   totalFeathers; so [AT]; rw [ntm]; ex zlt (CB hfe3 hfe4) (CX (by(ac)))); hv hm2 : nu2P (i + 1) * (3 * (j + 1)) ^ 3 +
   nu2P i * 27 + 2 * nu1P (i + 1) * (3 * (j + 1)) ^ 2 ≤ nu2P (i + 1) * (3 * (j + 2)) ^ 3 := by(hv ha := zml (nu2P i)
   hpoly1; hv hb := zml (2 * nu1P (i + 1)) hpoly2; hv hc_r : (nu2P i + 2 * (nu1P (i + 1) + 1)) * (D) = nu2P i * (D) + 2
   * nu1P (i + 1) * (D) + 2 * (D) := by(rw [nam, nma 2, nmo, nam _ 2, ← CF]); rw [hcub j, nma (nu2P (i + 1)), ← hs2,
   hc_r, CF]; ex zal (zlt (CB ha hb) (CG _ _)) _); rf zlt htf (zlt (zar (CB (CB (CB lfe hhf) fdf) lhf) _) ?_);
   hv hcb := comb4z (k := 1) (m := C5 B - 1) (le_add_comm hal) hs2.le hm2; rw [nmo] at hcb; ex hcb); rf ⟨hfe5, ?_⟩;
 ob ⟨hmsp, hfdec, hgdec⟩ := pettie_odd_order_superblock_decomposition (le_refl 1) tHat G S hlc.symm (hGf.symm ▸ hB)
  (hGf.symm ▸ ha5) (hGf.symm ▸ hS); hv hll := g7 (mu5Tight (i + 1)) ((3 * (j + 1)) ^ 3) (C5 B - 1) (fun q => (hl5 q).2)
  hsp;
  hv hsub : ∀ {β : Type u} [C4 β] (r : ℕ) (hr : 2 ≤ r) (hr5 : r ≤ 5) (X : LL β) (T : Finset β), Br X → CA r (Bu X) → C5
   X = C5 (Bu G) → X.flatten.toFinset ⊆ T → C5 (Bu X) ≤ muP r (i + 1) * (#T + (3 * (j + 2)) ^ (r - 2) * (C5 B -
   1)) := fun r hr hr5 X T h1 h2 h3 h4 => by(hv he := h3.trans (Ay List.length hGf);
   hv h := (pettie_lemma5_3_blocked_bound r hr 3 (zbl : 1 ≤ 3) (Cy hr5) (i + 1) (j + 1) X T (znn by(rw [he]; ex zlp
   hne)) h1 h2 h4 by(rw [he]; ex hl)).1; rw [he] at h; ex h); hv hfb := hsub 4 (zbl) (zbl) _ _ hfst.1 hfst.2.1
   hfst.2.2.1 hfst.2.2.2; hv hlb := hsub 4 (zbl) (zbl) _ _ hlst.1 hlst.2.1 hlst.2.2.1 hlst.2.2.2;
 hv hfmb := hsub 3 (zbl) (zbl) _ _ hfdec.1 hfdec.2.1 hfdec.2.2.1 hfdec.2.2.2.1; hv hgmb := hsub 2 le_rfl (zbl) _ _
  hgdec.1 hgdec.2.1 hgdec.2.2.1 hgdec.2.2.2.1; so [show muP 2 (i + 1) = 2 from by(sp [muP]), rf0 4 - 2 = 2, rf0 3 - 2 =
  1, Nat.sub_self, Nat.pow_zero, Co, nom] at hfb hlb hfmb hgmb;
  hv hfl : C5 (Bu (supMidFeatherBlocks tHat G S)) ≤ muP 3 (i + 1) * (nu2P i * (#(BF G S) + 27 * (C5 B - 1)) + 3 * (j +
   2) * (C5 B - 1)) := zlt hfmb (zml _ (zar (zlt hfdec.2.2.2.2 hhf) _));
 hv hgl : C5 (Bu (supMidGoodBlocks tHat G S)) ≤ 2 * (mu5Tight i * (#(BF G S) + 27 * (C5 B - 1)) + (C5 B - 1)) := zlt
  hgmb (zml _ (zar (zlt hgdec.2.2.2.2 hhl) _)); let P3 := muP 3 (i + 1);
  hv hm5 : mu5Tight (i + 1) * (3 * (j + 1)) ^ 3 + (2 * muP 4 (i + 1) * (3 * (j + 2)) ^ 2 + P3 * nu2P i * 27 + P3 * (3 *
   (j + 2)) + 2 * mu5Tight i * 27 + 2) ≤ mu5Tight (i + 1) * (3 * (j + 2)) ^ 3 := by(hv hg1 : 1 ≤ nu2P i := by(unfold
   nu2P; ex zlt (zbl : 1 ≤ 8) (zlt (zml 8 (CC i)) (CE _ _))); hv hg2 : 2 ≤ P3 := by(ds [P3]; sp [muP]; ex zlt (zbl : 2
   ≤ 3 * 2) (zml 3 (CE 2 i))); hv h7 : P3 * nu2P i * 27 + (P3 * (3 * (j + 2)) + 2) ≤ P3 * nu2P i *
   (D) := by(hv ha := CB (zmr (3 * (j + 2)) (zml (P3) hg1)) (zmm hg2 hg1); rw [show P3 * 1 * (3 * (j + 2)) + 2 * 1 = P3
   * (3 * (j + 2)) + 2 from by(rw [nmo, nmo]), show P3 * nu2P i * (3 * (j + 2)) + P3 * nu2P i = P3 * nu2P i * (3 * (j +
   2) + 1) from by(rw [nma (P3 * nu2P i), nmo])] at ha; ex zlt (zal ha _) (by(rw [← nma (P3 * nu2P i) 27, ← CF 27 (3 *
   (j + 2)) 1]; ex zml _ hpoly4))); rw [hcub j, show (3 * (j + 2)) ^ 2 = 9 * (j + 2) ^ 2 from by(rw [BO]), nma
   (mu5Tight (i + 1))]; rwac 2 * muP 4 (i + 1) * (9 * (j + 2) ^ 2) + P3 * nu2P i * 27 + P3 * (3 * (j + 2)) + 2 *
   mu5Tight i * 27 + 2 => 2 * muP 4 (i + 1) * (9 * (j + 2) ^ 2) + (P3 * nu2P i * 27 + (P3 * (3 * (j + 2)) + 2)) + 2 *
   mu5Tight i * 27; rf zal (zlt (CB (CB (zml _ hpoly3) h7) (zml _ hpoly1)) ?_) _; rw [← nam (2 * muP 4 (i + 1)) _, ←
   nam (2 * muP 4 (i + 1) + _)]; ex zmr _ hs3); rw [hGf, hmsp] at hl4; ex zlt hl4.le (zlt (CB (CB (CB hll hfb) hlb) (CB
   hfl (by(nth_rw 2 [← nom (C5 B - 1)] at hgl; ex hgl)))) (comb_nest4 (a := mu5Tight (i + 1)) (d1 := muP 4 (i + 1))
   (d2 := muP 3 (i + 1)) (d3 := 2) (e1 := nu2P i) (e2 := mu5Tight i) (s1 := ∑ q : Fin (C5 G), #(C9 G S q)) (s2 := #(BF
   G S)) (S := #S) (m := C5 B - 1) (p1 := (3 * (j + 1)) ^ 3) (y1 := (3 * (j + 2)) ^ 2) (y2 := 3 * (j + 2)) (y3 := 1)
   (z := 27) (p2 := (3 * (j + 2)) ^ 3) (le_add_comm hal) hs3 (by(ds [P3] at hm5; rw [nmo]; ex hm5))))
/-- Pettie (2015) Lemma 7.8 (`doi:10.1145/2794075`): tight order-4/5 blocked feather and length bounds for `c = 3`. -/
theorem pettie_lemma7_8_tight_order5_blocked [C4 α] : ∀ (i j : ℕ) (B : LL α) (S : Finset α), B ≠ [] → Br B →
 B.flatten.toFinset ⊆ S → C5 B ≤ (ackP i j) ^ 3 → (CA 4 (Bu B) → totalDoveFeathers (ackTree 3 i j (C5 B)) S B ≤ nu1P i
 * (#S + (3 * (j + 1)) ^ 2 * (C5 B - 1)) ∧ totalHawkFeathers (ackTree 3 i j (C5 B)) S B ≤ nu1P i * (#S + (3 * (j + 1))
 ^ 2 * (C5 B - 1))) ∧ (CA 5 (Bu B) → totalFeathers (ackTree 3 i j (C5 B)) S B ≤ nu2P i * (#S + (3 * (j + 1)) ^ 3 * (C5
 B - 1)) ∧ C5 (Bu B) ≤ mu5Tight i * (#S + (3 * (j + 1)) ^ 3 * (C5 B - 1)))
 | 0, j, B, S, hne, hB, hS, hl => by(so [ackTree]; ex m3 (zlt (zbl : 1 ≤ 3) (zml 3 (CC j))) B S hne hB hS by(rw [C8,
  ← Nat.pow_mul, BP] at hl; ex hl))
 | i + 1, 0, B, S, hne, hB, hS, hl => by(so [ackTree, Cl, nmo]; ex m3 (zbl : 1 ≤ 3) B S hne hB hS by(simpa
  [ackP_succ_zero] using hl))
 | i + 1, j + 1, B, S, hne, hB, hS, hl => by(bc hsm : C5 B ≤ (ackP (i + 1) j) ^ 3; E(hv hp :=
  pettie_lemma7_8_tight_order5_blocked (i + 1) j B S hne hB hS hsm; hv hp2 : (3 * (j + 1)) ^ 2 ≤ (3 * (j + 2)) ^
   2 := zpl (zml 3 (CL _)) 2; hv hp3 : (3 * (j + 1)) ^ 3 ≤ (3 * (j + 2)) ^ 3 := zpl (zml 3 (CL _)) 3; cn; E(it h4;
   ob ⟨a, b⟩ := hp.1 h4; unfold ackTree; dsimp only; sor [hsm]; ex ⟨zlt a (zml _ (zal (zmr _ hp2) _)), zlt b (zml _
   (zal (zmr _ hp2) _))⟩); E(it h5; ob ⟨a, b⟩ := hp.2 h5; unfold ackTree; dsimp only; sor [hsm]; ex ⟨zlt a (zml _ (zal
   (zmr _ hp3) _)), zlt b (zml _ (zal (zmr _ hp3) _))⟩)); E(let w := ackP (i + 1) j; let W := w ^ 3; let G := cL W B;
   let tHat := ackTree 3 i (w - 1) (C5 G); let subs := (G.map C5).map (ackTree 3 (i + 1) j); ob ⟨hw2, _, hGf, _, hGe,
   hGp, hGW, hGle, hsp, hlc, _, _, hfe_fn⟩ := f5 (zbl) B S hne hB hl hsm; hv hfe := hfe_fn tHat subs rfl rfl; hv hcw2 :
   (3 * w) ^ 2 * (C5 G - 1) ≤ 9 * (C5 B - 1) := by( have : w ^ 2 ≤ W := zpr (BE (zbt : 0 < 2) (C3 (i + 1) j)) (zbl : 2
   ≤ 3); rw [BO, rf0 (3 : ℕ) ^ 2 = 9, nms]; ex zml 9 (zlt (zmr _ this) hGW)); hv hcw3 : (3 * w) ^ 3 * (C5 G - 1) ≤ 27 *
   (C5 B - 1) := by( rw [BO, rf0 (3 : ℕ) ^ 3 = 27, nms]; ex zml 27 hGW); hv hflSub : ∀ (F : Fin (C5 G) → LL α) (q : Fin
   (C5 G)),
  (F q).flatten.Sublist (Bu ((Bt (C5 G)).flatMap F)) := fun F q => by(rw [BB]; rc List.append_of_mem (DP q) with ⟨l1,
  l2, he⟩; rw [he, List.flatMap_append, List.flatMap_cons]; ex (zsal _ _).trans (zsar _ _)); cn; E(it ha4; ob ⟨_, hloc,
   _, _, _, hhat, _⟩ := AA (zbl : 3 ≤ 4) G S (hGf.symm ▸ hB) (hGf.symm ▸ ha4) (hGf.symm ▸ hS);
   hv hh4 := (pettie_lemma7_8_tight_order5_blocked i (w - 1) _ _ (znn by(rw [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.2.2
   by(rw [hhat.2.2.1]; ex hGle)).1 hhat.2.1; rw [hhat.2.2.1, CH (zlt (zbl : 1 ≤ 2) (C3 (i + 1) j))] at hh4; hv hl4 : ∀
   q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nu1P (i + 1) * (#(C9 G S
   q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1)) ∧ totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q)
   ≤ nu1P (i + 1) * (#(C9 G S q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm
   q.isLt); hv hq := (pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(rw [(hloc q).2.2.1]; ex g1)) (hloc
   q).1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).1 (hloc q).2.1; rwa [(hloc q).2.2.1] at hq); ex b4 hne hB hS hl
   hGf hsp hcw2 hfe.1 hfe.2.1 ha4 hh4 hl4); E(it ha5; ob ⟨_, hloc, _, hfst, hlst, hhat, _⟩ := AA (zbl : 3 ≤ 5) G S
   (hGf.symm ▸ hB) (hGf.symm ▸ ha5) (hGf.symm ▸ hS); hv hpt := x8 G S (hGf.symm ▸ hS);
   hv hh5 := (pettie_lemma7_8_tight_order5_blocked i (w - 1) _ _ (znn by(rw [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.2.2
   by(rw [hhat.2.2.1]; ex hGle)).2 hhat.2.1; rw [hhat.2.2.1, CH (zlt (zbl : 1 ≤ 2) (C3 (i + 1) j))] at hh5; hv hl5 : ∀
   q : Fin (C5 G), totalFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (C9 G S q) (Al G q) ≤ nu2P (i + 1) * (#(C9 G S q) +
   (3 * (j + 1)) ^ 3 * (C5 G[q.1] - 1)) ∧ C5 (Bu (Al G q)) ≤ mu5Tight (i + 1) * (#(C9 G S q) + (3 * (j + 1)) ^ 3 * (C5
   G[q.1] - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm q.isLt); hv hq := (pettie_lemma7_8_tight_order5_blocked
   (i + 1) j _ _ (znn by(rw [(hloc q).2.2.1]; ex g1)) (hloc q).1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).2 (hloc
   q).2.1; rwa [(hloc q).2.2.1] at hq); hv hfd : ∀ q : Fin (C5 G), totalDoveFeathers (ackTree 3 (i + 1) j (C5 G[q.1]))
   (supFstSet G S q) (Ao G q) ≤ nu1P (i + 1) * (#(supFstSet G S q) + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1)) := fun q =>
   by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm q.isLt); hv hq := ((pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(sp
   [supFst]; ex g1)) (fun b hb => hfst.1 b (Ag ⟨q, DP q, hb⟩)) (hpt.1 q).1 by(sp [supFst]; ex g2)).1 (hfst.2.1.sublist
   (hflSub (Ao G) q))).1; rwa [show (C5 (Ao G q)) = C5 G[q.1] from by(sp [supFst])] at hq); hv hlh : ∀ q : Fin (C5 G),
   totalHawkFeathers (ackTree 3 (i + 1) j (C5 G[q.1])) (supLstSet G S q) (Aq G q) ≤ nu1P (i + 1) * (#(supLstSet G S q)
   + (3 * (j + 1)) ^ 2 * (C5 G[q.1] - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.1] (zgm q.isLt);
   hv hq := ((pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(sp [supLst]; ex g1)) (fun b hb => hlst.1 b (Ag
   ⟨q, DP q, hb⟩)) (hpt.1 q).2 by(sp [supLst]; ex g2)).1 (hlst.2.1.sublist (hflSub (Aq G) q))).2; rwa [show (C5 (Aq G
   q)) = C5 G[q.1] from by(sp [supLst])] at hq); ex b2 hne hB hS hl hGf hlc hsp hcw3 hfe.2.2.1 hfe.2.2.2 ha5 hh5 hl5
   hfd hlh)))
/-- Count of per-color symbol transitions along a `k`-colored sequence `L : List (α × Fin k)`. -/
def countColorChanges [C4 α] {k : ℕ} (cur : Fin k → Option α) : List (α × Fin k) → ℕ
 | [] => 0
 | (a, c) :: rest => if cur c = some a then countColorChanges cur rest else 1 + countColorChanges (fun c' => if c' =
  c then some a else cur c') rest
private theorem o1 [C4 α] {k : ℕ} : ∀ (L : List (α × Fin k)) (c1 : Fin k → Option α), countColorChanges c1 L = ∑ c :
 Fin k, let st := (L.filter (fun p => decide (p.2 = c))).map DV
 match c1 c with | none => C5 (C6 st) | some x => C5 (C6 (x :: st)) - 1
 | [], c1 => by(so [countColorChanges, List.filter_nil, List.map_nil]; symm; ex Finset.sum_eq_zero fun c _ => by(cases
  c1 c <;> sp [compressAdj]))
 | (a, c₀) :: rest, c1 => by
  so [countColorChanges]; bc he : c1 c₀ = some a; E(sor [he, o1 rest c1]; rf Bf rfl fun c _ => ?_; bc c2 : c₀ = c;
   { sb c2; sor [BQ, decide_true, BT, he, compressAdj] }; { sp [c2] })
  · sor [he, o1 rest (fun c' => if c' = c₀ then some a else c1 c')]
    hv hs : ∀ c : Fin k, (match c1 c with
       | none => C5 (C6 ((((a, c₀) :: rest).filter (fun p => decide (p.2 = c))).map DV)) | some x => (C6 (x :: (((a,
        c₀) :: rest).filter (fun p => decide (p.2 = c))).map DV)).length - 1) = (if c = c₀ then 1 else 0)
     + (match (if c = c₀ then some a else c1 c) with
         | none => C5 (C6 ((rest.filter (fun p => decide (p.2 = c))).map DV)) | some x => (C6 (x ::
     (rest.filter (fun p => decide (p.2 = c))).map DV)).length - 1) := fun c => by
     bc c2 : c = c₀; E(sb c2; let st := (rest.filter (fun p => decide (p.2 = c))).map DV; hv hp : 1 ≤ (C6 (a ::
      st)).length := by(ob ⟨_, ht⟩ := compressAdj_head a st; rw [ht]; simp);
      cases hc : c1 c with | none => E(sor [BQ, decide_true, BT]; ex (CZ hp).symm) | some x => E(have : x ≠ a := fun h
      => he (h ▸ hc); sor [BQ, decide_true, BT, compressAdj, this, BX]; rw [B6]; ex (CZ hp).symm)); E(have : c₀ ≠
       c := fun h => c2 h.symm; sp [c2, this])
    rw [Bf rfl fun c _ => hs c, AT, Finset.sum_eq_single (f := fun c : Fin k => if c = c₀ then 1 else 0) c₀ (fun _ _
     h => by(sp [h])) (fun h => Ck (Bn c₀) h)]; simp
private theorem x2 [C4 α] {s : ℕ} {w : List α} {S : Finset α} (hw : IsDSSeq s w) (hS : w.toFinset ⊆ S) : C5 w ≤ B1 s
 S.card := by
 let L := S.toList; hv c1 : C5 L = #S := Finset.length_toList S; hv c4 : L.Nodup := Finset.nodup_toList S;
  hv c2 : ∀ x ∈ w, L.idxOf x < #S := fun x hx => by(rw [← c1, List.idxOf_lt_length_iff]; ex Finset.mem_toList.mpr (hS
   (AW hx))); let wf : List (Fin S.card) := w.attach.map fun ⟨x, hx⟩ => ⟨L.idxOf x, c2 x hx⟩
 hv c5 : IsDSSeq s wf := by
  cn; E(rw [IsAdjFree, List.isChain_iff_getElem]; it i hi; hv hi' : i + 1 < C5 w := by(simpa [wf] using hi); so [wf,
   Ba, List.getElem_attach]; it he; hv h1 := BA (c1.symm ▸ c2 (w[i]'(Nat.lt_of_succ_lt hi')) (zgm (Nat.lt_of_succ_lt
   hi'))); hv h2 := BA (c1.symm ▸ c2 (w[i + 1]'hi') (zgm hi')); ex (List.isChain_iff_getElem.mp hw.1) i hi' by(rw [←
   h1, ← h2]; cg1; ex Ay Fin.val he)); E(it a b c7 c3; hv h1 := List.Sublist.map (fun i : Fin S.card =>
   L[i.val]'(c1.symm ▸ i.isLt)) c3; rw [A0] at h1; hv h2 : (w.attach.map ((fun i : Fin S.card => L[i.val]'(c1.symm ▸
   i.isLt)) ∘ fun p : {x // x ∈ w} => (⟨L.idxOf p.1, c2 p.1 p.2⟩ : Fin S.card))) = w := by(rw [List.map_congr_left
   (g := Subtype.val) fun ⟨x, hx⟩ _ => BA (c1.symm ▸ c2 x hx)]; simp); hv c6 : ∀ (k : ℕ) (x y : Fin S.card), (aw x y
   k).map (fun i => L[i.val]'(c1.symm ▸ i.isLt)) = aw (L[x.val]'(c1.symm ▸ x.isLt)) (L[y.val]'(c1.symm ▸ y.isLt))
   k := fun k =>
   by(induction k with | zero => intros; rfl | succ k ih => it x y; sp [altWord, ih]); rw [h2, c6] at h1; ex hw.2 _ _
   (fun he => c7 (DX ((A9 c4).mp he))) h1)
 simpa [wf] using AL s S.card wf c5
private def f6 [C4 α] {k : ℕ} (cur : Fin k → Option α) : List (α × Fin k) → List (α × Fin k) × Option ((α × Fin k) ×
 List (α × Fin k))
 | [] => ([], none) | p :: ps => if cur p.2 = some p.1 then let r := f6 cur ps; (p :: r.1, r.2) else ([], some (p, ps))
private theorem r8 [C4 α] {k : ℕ} (cur : Fin k → Option α) : ∀ L : List (α × Fin k), let r := f6 cur L
 countColorChanges cur r.1 = 0 ∧ (match r.2 with
    | none => L = r.1 | some (p, post) => L = r.1 ++ p :: post ∧ countColorChanges cur L = 1 + countColorChanges (fun
      c' => if c' = p.2 then some p.1 else cur c') post)
 | [] => by(sp [f6, countColorChanges])
 | (a, c) :: ps => by(so [f6]; bc he : cur c = some a; E(sor [he]; hv ih := r8 cur ps; dsimp only at ih; rf ⟨by(sp
 [countColorChanges, he, ih.1]), ?_⟩;
 cases hr : (f6 cur ps).2 with | none => E(rw [hr] at ih; ex Ay ((a, c) :: ·) ih.2) | some pr => E(rc pr with ⟨p, post⟩;
 rw [hr] at ih; ex ⟨by(rw [BU]; ex Ay ((a, c) :: ·) ih.2.1), by(sp [countColorChanges, he, ih.2.2])⟩)); E(sor [he]; ex
  ⟨rfl, rfl, by(sp [countColorChanges, he])⟩))
/-- Pettie (2015) Thm 7.9 (`doi:10.1145/2794075`): `k`-color `2`-sparse shuffle bound `(1 + ∑ |w_c|) * (λ_s(k)+1)`. -/
theorem twoSparse_shuffle_length_le [C4 α] {s k : ℕ} (L : List (α × Fin k)) (hDS : IsDSSeq s (L.map DV)) : C5 L ≤ (1 +
 ∑ c : Fin k, (C6 ((L.filter (fun p => decide (p.2 = c))).map DV)).length) * (B1 s k + 1) := by
 hv hz : ∀ (L : List (α × Fin k)) (cur : Fin k → Option α), IsDSSeq s (L.map DV) → countColorChanges cur L = 0 → (C5 L)
  ≤ B1 s k :=
  fun L cur hds h0 => by
  hv c8 : ∀ p ∈ L, cur p.2 = some p.1 := by
   clear hds; induction L with | nil => it p hp; simp at hp | cons p ps ih =>
    so [countColorChanges] at h0; bc he : cur p.2 = some p.1; E(sor [he] at h0; it q hq; rc A3 hq with rfl | hq';
     { ex he }; { ex ih h0 q hq' }); E(sor [he] at h0; simp at h0)
  let S : Finset α := (fsu : Finset (Fin k)).biUnion fun c => match cur c with | some a => {a} | none => ∅
  hv d0 : #S ≤ k := by(hv h1 : #S ≤ ∑ c : Fin k, (match cur c with | some a => ({a} : Finset α) | none => ∅).card := AP;
   hv h2 : (∑ c : Fin k, (match cur c with | some a => ({a} : Finset α) | none => ∅).card) ≤ ∑ _c : Fin k, 1 :=
   Finset.sum_le_sum fun c
   _ => by(cases cur c <;> simp); simp at h2; ex zlt h1 h2); hv c6 : (L.map DV).toFinset ⊆ S := fun a ha => by(rc Bj (DT
    ha) with ⟨p, hp, rfl⟩; ex AU ⟨p.2, Bn _, by(rw [c8 p hp]; simp)⟩); hv hl := x2 hds c6;
   have := dsLambda_mono_n s d0; rw [Bm] at hl; ex zlt hl this
 hv hm : ∀ (M : ℕ) (L : List (α × Fin k)) (cur : Fin k → Option α), IsDSSeq s (L.map DV) → countColorChanges cur L ≤ M
  → C5 L ≤ (M + 1) * (B1 s k + 1) := fun M => by
  induction M with
  | zero => E(it L cur hds h0; have := hz L cur hds (Cg h0); rw [nom]; ex zlt this (CL _))
  | succ M ih =>
   it L cur hds hle; hv c2 := r8 cur L; dsimp only at c2
   cases hr : (f6 cur L).2 with
   | none => E(rw [hr] at c2; have := hz L cur hds by(rw [c2.2]; ex c2.1); ex zlt this (zlt (CL _) (zlm _ (CC (M +
    1)))))
   | some pr =>
    rc pr with ⟨p, c1⟩; rw [hr] at c2; let c3 := (f6 cur L).1; hv c9 : L = c3 ++ p :: c1 := c2.2.1; hv c5 : L.map
     DV = c3.map DV ++ (p.1 :: c1.map DV) := by(rw [c9, DJ, BT]); hv c7 : IsDSSeq s
     (c3.map DV) := ⟨IsAdjFree.of_append_left (v := p.1 :: c1.map DV) (c5 ▸ hds.1), hds.2.sublist (c5 ▸ zsal _ _)⟩
    hv c4 : IsDSSeq s (c1.map DV) := ⟨by
            hv h1 := IsAdjFree.of_append_right (u := c3.map DV) (c5 ▸ hds.1)
            cases hpm : c1.map DV with
            | nil => sp [IsAdjFree] | cons y ys => rw [hpm] at h1; ex (DB h1).2,
          hds.2.sublist (c5 ▸ (AR _ _).trans (zsar _ _))⟩
    hv hc3 := hz c3 cur c7 c2.1; hv hc1 := ih c1 (fun c' => if c' = p.2 then some p.1 else cur c') c4
     (Nat.le_of_add_le_add_left (a := 1) (c2.2.2 ▸ CD M 1 ▸ hle)); hv hlen : C5 L = C5 c3 + 1 + C5 c1 := by(rw [c9, B9,
     BX]; ac_rfl); rw [hlen, nam (M + 1) 1, nom, CD _ (B1 s k + 1)]; ex CB (zar hc3 1) hc1
 hv h1 := hm (countColorChanges (fun _ => none) L) L (fun _ => none) hDS (le_refl _); rw [o1 L (fun _ => none)] at h1;
  simpa [CD] using h1
private theorem o2 {α β : Type*} [C4 α] [C4 β] (f : α → β) : ∀ L : List α, C5 (C6 (L.map f)) ≤ (C5 (C6 L))
 | [] => by(sp [compressAdj])| [_] => by(sp [compressAdj])
 | x :: y :: r => by(hv ih := o2 f (y :: r); bc c1 : x = y; E(sb c1; simpa [compressAdj] using ih); E(bc hf : f x =
  f y <;> sor [BT, compressAdj, c1, hf, BX]; ex zlt ih (CL _); ex DI ih))
private theorem r2 (i : ℕ) : nu2P i ≤ 64 * 2 ^ i := by
 hv c1 := nu2P_le_cubic i
 hv hp : ∀ n : ℕ, (n + 3) ^ 3 + 8 * (n + 1) ≤ 64 * 2 ^ n := fun n => by
  induction n with
  | zero => ex zbl
  | succ k ih => match k with | 0 | 1 | 2 | 3 | 4 => ex zbl | m + 5 => E(hv hc2 : 8 * (m + 7) ≤ 2 * (8 * (m + 6)) :=
   by(rw [← nms, BP 2 8, nms 8 2]; rf zml 8 ?_; rw [nma, ntm]; ex CB (CG m m) (zbl : 7 ≤ 12)); hv hs : (m + 9) ^ 3 + 8
    * (m + 7) ≤ 2 * ((m + 8) ^ 3 + 8 * (m + 6)) := by(rw [nma 2]; ex CB (cube_double m) hc2); rw [rf0 m + 5 + 1 + 3 = m
    + 9, rf0 m + 5 + 1 + 1 = m + 7, BL 2 (m + 5), rfa 64 * (2 ^ (m + 5) * 2) = 2 * (64 * 2 ^ (m + 5))]; ex zlt hs (zml
    2 ih))
 ex zlt c1 (hp i)
private theorem a7 (i : ℕ) : 2 ^ (i + 17) * ackP i 2 ≤ ackP (i + 2) 2 := by(hv h1 : 2 ^ (i + 3) * ackP i 2 ≤ ackP (i +
 1) 2 := by(rw [BW, BR, CF i 1 2]; ex zml _ (Bo i (Nat.le_sub_one_of_lt (BE (zbt : 2 < 2 ^ 3) (zpr (zbt) (CE 3 i))))));
hv h2 : 2048 ≤ ackP (i + 1) 2 := by(rw [show (2048 : ℕ) = ackP 1 2 from by(sp [BW, BR, C8])]; ex Bb (CE 1 i) 2); hv h3
 : 2 ^ 14 ≤ ackP i (ackP (i + 1) 2 - 1) := zlt (by(sp [C8]): 2 ^ 14 ≤ ackP 0 13) (zlt (Bb (Cn i) 13) (Bo i
 (Nat.le_sub_one_of_lt (BE (zbt : 13 < 2048) h2)))); hv h4 : ackP (i + 1) 3 ≤ ackP (i + 2) 2 := by(rw [BW (i + 1) 1,
 BR]; ex zlt (Bo (i + 1) (Nat.le_sub_one_of_lt (BE (zbt : 3 < 2 ^ 4) (zpr (zbt) (show 4 ≤ i + 1 + 1 + 2 from by(rwac i
 + 1 + 1 + 2 => i + 4; ex CE 4 i)))))) (zlm _ (By (zbt)))); rw [show 2 ^ (i + 17) * ackP i 2 = (2 ^ (i + 3) * ackP i 2)
 * 2 ^ 14 from by( rw [rf0 i + 17 = (i + 3) + 14, Bx]; ac_rfl)]; ex zlt (zlt (zmm h1 h3) (BW i 2).symm.le) h4)
private theorem m9 {s n γ : ℕ} (hs : 4 ≤ s) (w : List (Fin n)) (hw : IsDSSeq s w) (hne : w ≠ []) (hseg : ∀ seg : List
 (Fin n), IsDSSeq (s - 2) seg → seg.toFinset ⊆ fsu → seg.length ≤ γ * seg.toFinset.card) : let c := s - 2; C5 w ≤ γ *
 (muP s (Av (2 * n) - 1) * ((1 + (3 * c) ^ c * 2) * n)) := by(let c := s - 2; hv hc1 : 1 ≤ c := CI (zlt (zbl : 1 + 2 ≤
 4) hs); ob ⟨B, hBne, hBnd, hBalt, hBS, hBl, hwle⟩ := ds_greedy_blocked_reduction (s := s) (zlt (zbl : 3 ≤ 4) hs) hw
 (Finset.subset_univ _) hne γ hseg; so [Finset.card_univ, Fintype.card_fin] at hBl hwle; let i := Av (2 * n) - 1;
 hv hBa : C5 B ≤ (ackP i 2) ^ c := zlt (zlt (zlt hBl (CM _ 1)) (le_ackP_invAck (2 * n))) ((Co (ackP i 2)).symm.trans_le
 (zpr (BE (zbt : 0 < 2) (C3 i 2)) hc1)); hv hub := (pettie_lemma5_3_blocked_bound s (zlt (zbl : 2 ≤ 4) hs) c hc1
 (le_refl _) i 2 B fsu hBne hBnd hBalt hBS hBa).1; so [Finset.card_univ, Fintype.card_fin] at hub; hv hK : n + (c * (2
 + 1)) ^ (s - 2) * (C5 B - 1) ≤ (1 + (3 * c) ^ c * 2) * n := by(rw [BP c (2 + 1), rf0 (2 + 1 : ℕ) = 3]; hv hz : (3 * c)
 ^ (s - 2) * (C5 B - 1) ≤ (3 * c) ^ c * (2 * n) := by(change (3 * c) ^ c * (C5 B - 1) ≤ _; ex zml _ (zlt (CM _ 1) (zlt
 hBl (CM _ 1)))); rw [nam 1, nom, BP ((3 * c) ^ c * 2) n, BP n _, nms]; ex zal hz n); ex zlt hwle (zml _ (zlt hub (zml
 _ hK))))
/-- Order-4 upper bound (Agarwal–Sharir–Shor 1989 / Pettie 2015): `dsLambda 4 n ≤ 2336 * n * 2 ^ invAck (2 * n)`. -/
theorem agarwal_sharir_shor_lambda4_upper (n : ℕ) : B1 4 n ≤ 2336 * n * 2 ^ Av (2 * n) := by(rf (dsLambda_le_iff 4 n
 _).mpr fun w hw => ?_; bc hne : w = []; { sp [hne] }; hv hs := m9 (s := 4) le_rfl w hw hne (γ := 2) fun seg hseg _ =>
 by(hv h := x2 hseg (D8 _); rw [dsLambda_two_eq] at h; split_ifs at h with hn; R(ex zlt h (Cn _)); R(ex zlt h (zlt (CM _
 1) (le_refl _)))); hv hip : 1 ≤ Av (2 * n) := invAck_pos (2 * n); hv hm4 : muP 4 (Av (2 * n) - 1) ≤ 16 * 2 ^ Av (2 *
  n) := by(sor [muP]; change 2 ^ C7 (Av (2 * n) - 1 + 1 + 1 + 3) 1 - 3 * (2 * (Av (2 * n) - 1 + 1 + 1 + 1)) ^ 1 ≤ _; rw
  [Ak]; ex zlt (CM _ _) (by(rw [show Av (2 * n) - 1 + 1 + 1 + 3 = Av (2 * n) + 4 from by(rw [CH hip]), Bx, rf0 (2 : ℕ)
  ^ 4 = 16]; ex (BP _ 16).le))); dsimp only at hs; rwf (1 + (3 * 2) ^ 2 * 2 : ℕ) => 73 at hs; rw [show 2336 * n * 2 ^
  Av (2 * n) = 2 * ((16 * 2 ^ Av (2 * n)) * (73 * n)) from by(rwf (2336 : ℕ) => 2 * 16 * 73; ac_rfl)]; ex zlt hs (zml 2
  (zmr _ hm4)))
/-- All-order upper bound (Agarwal–Sharir–Shor 1989, Nivasch 2010, Pettie 2015 Thm 1.1) for even and odd orders. -/
theorem agarwal_sharir_shor_pettie_upper : (∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, B1 (2 * t + 2) n ≤ C * n *
 Nat.pow 2 (C7 (Av (2 * n) + t + 4) t)) ∧ (∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, B1 (2 * t + 3) n ≤ C * n * (Av (2
 * n)) ^ ((t + 1) * (t + 2) / 2) * Nat.pow 2 (C7 (Av (2 * n) + t + 4) t)) := by
 hv d5 : ∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, B1 (2 * t + 2) n ≤ C * n * Nat.pow 2 (C7 (Av (2 * n) + t + 4) t) :=
  by
  it t; induction t with | zero => it h; cases Nat.not_succ_le_zero _ h | succ t ih => E(intro _; bc c1 : t = 0; E(sb
   c1; ex ⟨2336, CC _, fun n => zlt (agarwal_sharir_shor_lambda4_upper n) (zml _ (zpr (zbt) (by(rw [Ak, CF]; ex CG _
    _))))⟩); E(ob ⟨Cp, c4, hp⟩ := ih (Cd c1); let s := 2 * (t + 1) + 2; let c := s - 2; let K := 1 + (3 * c) ^ c * 2;
   rf ⟨Cp * K, Bz c4 (CG 1 _), fun n => (dsLambda_le_iff s n _).mpr fun w hw => ?_⟩; bc c3 : w = []; { sp [c3] };
   let γ := Cp * 2 ^ C7 (Av (2 * n) + t + 4) t; hv hs4 : 4 ≤ s := by(ds [s]; rw [nma 2 t 1, CF]; ex CE 4 _);
    hv c5 := m9 (s := s) hs4 w hw c3 (γ := γ) fun seg hseg _ => by(hv h1 := x2 hseg (D8 _); rw [show s - 2 = 2 * t + 2
    from by(ds [s]; rw [B6, nma 2 t 1, nmo])] at h1; hv hc : seg.toFinset.card ≤ n := by(smu Finset.card_le_univ
    seg.toFinset); ex zlt (zlt h1 (hp _)) (by(rw [show γ * seg.toFinset.card = Cp * seg.toFinset.card * 2 ^ C7 (Av (2 *
    n) + t + 4) t from by(ds [γ]; ac_rfl)]; ex zml _ (zpr (zbt) (Ad t (zar (zar (invAck_mono (zml 2 hc)) t) 4))))));
    hv d3 := invAck_pos (2 * n); hv hsm2 : s % 2 = 0 := by(ds [s]; rw [← Nat.mul_add_one 2 (t + 1)]; ex
    Nat.mul_mod_right 2 _); hv hsd2 : (s - 2) / 2 = t + 1 := by(ds [s]; rw [B6, Nat.mul_div_right _ (zbt)]); hv hia4 :
    Av (2 * n) - 1 + 1 + (t + 1) + 3 = Av (2 * n) + t + 4 := by(rw [CH d3]; ac_rfl); hv c7 : muP s (Av (2 * n) - 1) ≤ 2
    ^ C7 (Av (2 * n) + t + 4) (t + 1) := by(rw [muP_even_eq hs4 hsm2, hsd2, hia4]; ex CM _ _); hv c6 : C7 (Av (2 * n) +
    t + 4) t + C7 (Av (2 * n) + t + 4) (t + 1) = C7 (Av (2 * n) + (t + 1) + 4) (t + 1) := by(hv c2 := Am (Av (2 * n) +
    t + 4) t; so [B2] at c2; rwac Av (2 * n) + (t + 1) + 4 => Av (2 * n) + t + 4 + 1; ex c2.symm); rw [rf0 Nat.pow 2
    (C7 (Av (2 * n) + (t + 1) + 4) (t + 1)) = 2 ^ C7 (Av (2 * n) + (t + 1) + 4) (t + 1), ← c6, Bx, show Cp * K * n * (2
    ^ C7 (Av (2 * n) + t + 4) t * 2 ^ C7 (Av (2 * n) + t + 4) (t + 1)) = γ * (2 ^ C7 (Av (2 * n) + t + 4) (t + 1) * (K
    * n)) from by(ds [γ]; ac_rfl)]; ex zlt c5 (zml _ (zmr _ c7))))
 rf ⟨d5, fun t => ?_⟩
 induction t with | zero => it h; cases Nat.not_succ_le_zero _ h | succ t ih => E(intro _; let s := 2 * (t + 1) + 3;
  let c := s - 2; let K := 1 + (3 * c) ^ c * 2; hv hs2t : 2 * (t + 1) + 3 - 2 = 2 * t + 3 := by(rw [nma 2 t 1, nmo, CF
   (2 * t), D1 (zbl : 2 ≤ 2 + 3)]); hv d1 : ∃ Cp : ℕ, 1 ≤ Cp ∧ ∀ m : ℕ, B1 (s - 2) m ≤ Cp * m * (Av (2 * m)) ^ ((t + 1)
   * (t + 2) / 2) * 2 ^ (if t = 0 then 0 else C7 (Av (2 * m) + t + 4) t) := by(bc c1 : t = 0; R(sb c1; ex ⟨22, zbl, fun
   m => by(rwf s - 2 => 3; smu (hart_sharir_lambda3_upper m).2)⟩); R(ob ⟨Cp, c4, hp⟩ := ih (Cd c1); ex ⟨Cp, c4, fun
   m => by(simpa [c1, show s - 2 = 2 * t + 3 from hs2t] using hp m)⟩)); ob ⟨Cp, c4, hp⟩ := d1;
  let Cm := Cp * K * (3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2)); rf ⟨Cm, Bz (Bz c4 (CG 1 _)) (Bz (Bz (zbl) (By (zbt))) (By
  (zbt))), fun n => (dsLambda_le_iff s n _).mpr fun w hw => ?_⟩; bc c3 : w = []; { sp [c3] }; let γ := Cp * (Av (2 *
  n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ (if t = 0 then 0 else C7 (Av (2 * n) + t + 4) t); hv hs5 : 5 ≤ s := by(ds [s]; rw
   [nma 2 t 1, nmo, CF]; ex CE 5 _); hv c5 := m9 (s := s) (zlt (zbl : 4 ≤ 5) hs5) w hw c3 (γ := γ) fun seg hseg _ =>
   by(hv h1 := x2 hseg (D8 _); hv hc : seg.toFinset.card ≤ n := by(smu Finset.card_le_univ seg.toFinset);
   hv d4 := invAck_mono (zml 2 hc); hv d2 : 2 ^ (if t = 0 then 0 else C7 (Av (2 * seg.toFinset.card) + t + 4) t) ≤ 2 ^
   (if t =
  0 then 0 else C7 (Av (2 * n) + t + 4) t) := by(bc c1 : t = 0; { sp [c1] }; so [c1]; ex zpr (zbt) (Ad t (zar (zar d4 t)
  4))); ex zlt (zlt h1 (hp _)) (by(rw [show γ * seg.toFinset.card = Cp * seg.toFinset.card * (Av (2 * n)) ^ ((t + 1) *
   (t + 2) / 2) * 2 ^ (if t = 0 then 0 else C7 (Av (2 * n) + t + 4) t) from by(ds [γ]; ac_rfl)]; ex zmm (zml _ (zpl d4
   _)) d2))); hv d3 := invAck_pos (2 * n); hv hsm2 : s % 2 = 1 := by(ds [s]; rw [show 2 * (t + 1) + 3 = 2 * (t + 2) + 1
   from by(rw [nma 2 (t + 1) 1, nmo, CF]), CD, Nat.add_mul_mod_self_left]); hv hsd2 : (s - 2) / 2 = t + 1 := by(ds [s];
  rw [rf0 2 * (t + 1) + 3 - 2 = 2 * (t + 1) + 1, div2_two_mul_add_one]); hv hia4 : Av (2 * n) - 1 + 1 + (t + 1) + 3 =
   Av (2 * n) + t + 4 := by(rw [CH d3]; ac_rfl); hv hia2 : Av (2 * n) - 1 + 1 + (t + 1) + 1 = Av (2 * n) + t +
   2 := by(rw [CH d3]; ac_rfl); hv c7 : muP s (Av (2 * n) - 1) ≤ 3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2) * (Av (2 * n)) ^
   (t + 2) * 2 ^ C7 (Av (2 * n) + t + 4) (t + 1) := by(rw [muP_odd_eq hs5 hsm2, hsd2, hia4, hia2]; hv hp := zpl (show
   Av (2 * n) + (t + 2) ≤ (t + 3) * Av (2 * n) from zlt (zal (zrm (t + 2) d3) (Av (2 * n))) (by(nth_rw 1 [← nom (invAck
   (2 * n))]; rw [← nam 1 (t + 2), rfa 1 + (t + 2) = t + 3]))) (t + 2); rw [BO] at hp; rwac 3 * 2 ^ (t + 1) * (t + 3) ^
   (t + 2) * (Av (2 * n)) ^ (t + 2) * 2 ^ C7 (Av (2 * n) + t + 4) (t + 1) => 3 * 2 ^ (t + 1) * ((t + 3) ^ (t + 2) * (Av
   (2 * n)) ^ (t + 2)) * 2 ^ C7 (Av (2 * n) + t + 4) (t + 1); ex zmr _ (zml _ hp)); hv c9 : (t + 1) * (t + 2) / 2 + (t
   + 2) = (t + 2) * (t + 3) / 2 := by(rw [show (t + 2) * (t + 3) = (t + 1) * (t + 2) + 2 * (t + 2) from by(rw [BP (t +
   2), nam (t + 1) 2, BP 2]), Nat.add_mul_div_left _ _ (zbt)]); hv c8 : (if t = 0 then 0 else C7 (Av (2 * n) + t + 4)
   t) + C7 (Av (2 * n) + t + 4) (t + 1) ≤ C7 (Av (2 * n) + (t + 1) + 4) (t + 1) := if c1 : t = 0 then by(sb c1; simp)
   else by(so [c1]; hv c2 := Am (Av (2 * n) + t + 4) t; so [B2] at c2; rwac Av (2 * n) + (t + 1) + 4 => Av (2 * n) + t
   + 4 + 1; ex c2.symm.le); hv d0 := zlt c5 (zml _ (zmr _ c7)); rw [show γ * (3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2) * (Av
   (2 * n)) ^ (t + 2) * 2 ^ C7 (Av (2 * n) + t + 4) (t + 1) * (K * n)) = Cm * n * ((Av (2 * n)) ^ ((t + 1) * (t + 2) /
   2) * (Av (2 * n)) ^ (t + 2)) * (2 ^ (if t = 0 then 0 else C7 (Av (2 * n) + t + 4) t) * 2 ^ C7 (Av (2 * n) + t + 4)
   (t + 1)) from by(ds [γ, Cm]; ac_rfl), ← Bx, c9, ← Bx] at d0; ex zlt d0 (zml _ (zpr (zbl) c8)))
private theorem q3 {n k : ℕ} {c1 : LL (Fin n)} (c2 : Fin (C5 c1) → Fin n → Bool) (hk : 1 ≤ k)
 {p1 p2 : Fin (C5 c1) × Fin n} (c5 : p1 ≠ p2) (c4 : (aw p1 p2 (k + 2)).Sublist ((Bt (C5 c1)).flatMap fun q =>
  (c1[q.1].filter fun x => c2 q x).map (q, ·))) : p1.1 = p2.1 ∧ p1.2 ≠ p2.2 ∧ (aw p1.2 p2.2 (k + 2)).Sublist
  (c1[p1.1.val].filter fun x => c2 p1.1 x) := by(hv c3 : ∀ (u : Fin (C5 c1) × Fin n) (q : Fin (C5 c1)), u ∈
 (c1[q.1].filter fun x => c2 q x).map (q, ·) → q = u.1 := fun _ _ h => by(rc Bj h with ⟨_, _, he⟩; ex (Bw he).1); ob
 ⟨h1, h2⟩ := unique_slice_altWord_sublist (m := C5 c1) (H := fun q => (c1[q.1].filter fun x => c2 q x).map (q, ·)) (zar
  hk 2) (c3 p1) (c3 p2) c4; hv hm := List.Sublist.map Prod.snd h2; hv ha : ∀ (r : ℕ) (x y : Fin (C5 c1) × Fin n), (aw x
  y r).map Prod.snd = aw x.2 y.2 r := fun r =>
 by(induction r with | zero => intros; rfl | succ r ih => it x y; sp [altWord, ih]); rw [ha, A0, show (Prod.snd ∘ fun x
 : Fin n => (p1.1, x)) = id from funext fun _ => rfl, List.map_id] at hm; ex ⟨h1, fun he => c5 (Prod.ext h1 he), hm⟩)
private theorem b9 {n : ℕ} {w : List (Fin n)} (hw : IsDSSeq 5 w) {segs : LL (Fin n)} (hfl : Bu segs = w) (tHat : BTree)
 (hlc : DZ tHat = segs.length) (col : Fin segs.length → Fin n → Fin 5) (hgd : ∀ (q : Fin segs.length) (x : Fin n), col
 q x = ⟨4, zbt⟩ → some q.1 ≠ Dc x (segs.map List.dedup) ∧ some q.1 ≠ Dd x (segs.map List.dedup) ∧ q.1 ∉
 treeDoveFeathers x tHat (segs.map List.dedup) ∧ q.1 ∉ treeHawkFeathers x tHat (segs.map List.dedup)) : (C6 ((Bt
 segs.length).flatMap fun q => segs[q.1].filter fun x => decide (col q x = ⟨4, zbt⟩))).length ≤ 2 * (segs.map
 List.dedup).flatten.length := by
 let hatB := segs.map List.dedup; hv hhl : hatB.length = segs.length := Bm _; hv hhm : ∀ (q : Fin segs.length) (x : Fin
  n), x ∈ hatB[q.1]'(hhl.symm ▸ q.isLt) ↔ x ∈ segs[q.1] := fun q x => by(ds [hatB]; rw [Ba, List.mem_dedup]);
  let t4 := (Bt segs.length).flatMap fun q => (segs[q.1].filter fun x => decide (col q x = ⟨4, zbt⟩)).map (q, ·);
  hv hm4 : t4.map Prod.snd = (Bt segs.length).flatMap fun q => segs[q.1].filter fun x => decide (col q x = ⟨4,
   zbt⟩) := by(ds [t4]; rw [List.map_flatMap]; cg1; funext q; rw [A0]; ex List.map_id'' (fun _ => rfl) _)
 hv ha2 : CA 2 t4 := fun p1 p2 hne hsub => by
  ob ⟨_, hab, hms⟩ := q3 (fun q x => decide (col q x = ⟨4, zbt⟩)) (zbl) hne hsub; let q := p1.1; let a := p1.2;
   let b := p2.2; hv hgp : ∀ x, x ∈ segs[q.1].filter (fun y => decide (col q y = ⟨4, zbt⟩)) → x ∈ hatB[q.1]'(hhl.symm ▸
   q.isLt) ∧ x ∈ (Bu (hatB.take q.1)) ∧ x ∈ (Bu (hatB.drop (q.1 + 1))) ∧ q.1 ∉ treeDoveFeathers x
   tHat hatB ∧ q.1 ∉ treeHawkFeathers x tHat hatB := fun x hx => by(rc Ax hx with ⟨hs, hc⟩; hv xh := (hhm q x).mpr hs;
   ob ⟨nf, nl_, nd, nh⟩ := hgd q x (of_decide_eq_true hc); ex ⟨xh, by(bn h; ex nf ((x0 x hatB q.1).mpr ⟨hhl.symm ▸
    q.isLt, xh, h⟩).symm), by(bn h; ex nl_ ((x1 x hatB q.1).mpr ⟨hhl.symm ▸ q.isLt, xh, h⟩).symm), nd, nh⟩); ob ⟨ah,
    ap, as, da, ha⟩ := hgp a (hms.subset (by(spA): a ∈ aw a b 4)); ob ⟨bh, bp, bs, db, hb⟩ := hgp b (hms.subset
    (by(spA): b ∈ aw a b 4)); hv hne4 := btree_lemma43_nested hab tHat hatB q.1 (hhl.symm ▸ q.isLt) (hhl.trans
    hlc.symm) ah bh ap as bp bs da ha db hb
  hv hdf : ∀ L : LL (Fin n), (L.map List.dedup).flatten.Sublist (Bu L) := fun L =>
   by(induction L with | nil => ex List.Sublist.slnil | cons b bs ih => ex (List.dedup_sublist b).append ih)
  hv hns : AreNested a b (Bu (segs.take q.1)) (Bu (segs.drop (q.1 + 1))) := hne4.mono by(ds [hatB]; rw [← Bi]; ex hdf
   (segs.take q.1)) by(ds [hatB]; rw [← Bs]; ex hdf (segs.drop (q.1 + 1))); hv hsw : w = (segs.take q.1).flatten ++
   segs[q.1] ++ Bu (segs.drop (q.1 + 1)) := by(hv h4 := Ay Bu (show segs = segs.take q.1 ++ (segs[q.1] :: segs.drop
   (q.1 + 1)) from by(rw [← AF q.isLt]; ex (AY q.1 segs).symm)); so [Az, A4] at h4; ex hfl.symm.trans by(simpa [A5]
   using h4)); hv hm4s := hms.trans At;
   hv hm3s := (by(smu B0 a b 3 1): (aw a b 3).Sublist (aw a b 4)).trans hm4s; rc hns with ⟨hp, hs⟩ | ⟨hp, hs⟩; E(ex hw.2
    a b hab by(rw [hsw]; simpa [altWord, a, b, q] using (hp.append hm3s).append hs)); E(ex hw.2 b a hab.symm by(rw
     [hsw]; simpa [altWord, a, b, q] using ((AQ b (List.nil_sublist [a])).trans hp |>.append hm4s).append hs))
 let F4 : Finset (Fin segs.length × Fin n) := (C6 t4).toFinset; hv hF4 : #F4 ≤ C5 (Bu hatB) := by(hv hnd : C5 (Bu hatB)
  = ∑ q : Fin segs.length, C5 (hatB[q.1]'(hhl.symm ▸ q.isLt)) := by(rw [Ar, show hatB.map C5 = (Bt segs.length).map fun
  q => C5 (hatB[q.1]'(hhl.symm ▸ q.isLt)) from Bc by(sp [hhl]) fun _ _ _ => bS]; hv htf : (Bt segs.length).toFinset =
  fsu := by(ext q; simp); rw [← htf, DK _ (Au _)]); hv hsu : F4 ⊆ (fsu : Finset (Fin segs.length)).biUnion fun q =>
  (hatB[q.1]'(hhl.symm ▸ q.isLt)).toFinset.map ⟨fun x => (q, x), fun _ _ h => (Bw h).2⟩
  := fun p hp => by(rc A7 ((compressAdj_sublist t4).subset (DT hp)) with ⟨q', _, hq'⟩; rc Bj hq' with ⟨y, hy, he⟩;
  rc p with ⟨p1, p2⟩; rc Bw he with ⟨rfl, rfl⟩; ex AU ⟨q', Bn _, D7 ⟨y, AW ((hhm q' y).mpr (Ax hy).1), rfl⟩⟩); ex zlt
  (zlt (zfcl hsu) AP) by(rw [hnd]; ex zfsl fun q _ => by(rw [Bq]; ex List.toFinset_card_le _))); hv hd2 := x2 (An ha2)
   (D8 F4); rw [dsLambda_two_eq] at hd2; ds [hatB] at hF4 ⊢; hv hca := o2 Prod.snd t4; rw [hm4] at hca; split_ifs
  at hd2 with hF0; E(ex zlt hca (zlt hd2 (Cn _))); E(ex zlt hca (zlt hd2 (zlt (CM _ 1) (zml 2 hF4))))
/-- Pettie (2015) Theorem 7.9 (`doi:10.1145/2794075`): exact order-5 upper bound `λ_5(n) = O(n α(n) 2^{α(n)})`. -/
theorem pettie15_thm7_9_lambda5_upper : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, B1 5 n ≤ C * n * Av (2 * n) * 2 ^ Av (2 * n) := by
 let C : ℕ := (B1 5 5 + 1) * 20000000; rf ⟨C, Bz (CC _) (zbl), fun n => (dsLambda_le_iff 5 n _).mpr fun w hw => ?_⟩;
 bc d3 : w = []; { sp [d3] }
 hv h9 : 1 ≤ n := by cases w with | nil => eK rfl d3 | cons x _ => ex Cd (Fin.pos x).ne'
 ob ⟨d2, d8, d1, e0⟩ := greedyAltSegments_spec_and_bound (s := 5) (zbl) hw.2 (Finset.subset_univ _) d3; so
  [Finset.card_univ, Fintype.card_fin] at e0; let c1 := greedyAltSegments 3 w; change c1 ≠ [] at d2; change (Bu c1) = w
  at d8; change ∀ seg ∈ c1, seg ≠ [] ∧ CA 3 seg at d1; change (C5 c1) ≤ 2 * n - 1 at e0; let c2 := c1.map List.dedup;
  hv e5 : C5 c2 = C5 c1 := Bm _;
  hv d4 : c2 ≠ [] := fun h => d2 (List.map_eq_nil_iff.mp h); hv e4 : Br c2 := fun b hb => by(rc Bj hb with ⟨_, _, rfl⟩;
   ex List.nodup_dedup _); hv j5 : CA 5 (Bu c2) := hw.2.sublist (d8 ▸ map_dedup_flatten_sublist c1);
   let A := Av (2 * n); let i := A - 1; hv j4 : 1 ≤ A := invAck_pos (2 * n); hv c7 : C5 c2 ≤ (ackP i 2) ^ 3 := zlt (zlt
    (zlt (e5 ▸ e0) (CM _ 1)) (le_ackP_invAck (2 * n))) ((Co _).symm.trans_le (zpr (BE (zbt : 0 < 2) (C3 i 2)) (zbl : 1
    ≤ 3)));
  let
  c3 := ackTree 3 i 2 (C5 c2); hv j3 : DZ c3 = C5 c2 := f0 (zbl) i 2 (C5 c2) (zlp d4) c7; ob ⟨d6,
   e8⟩ := (pettie_lemma7_8_tight_order5_blocked i 2 c2 fsu d4 e4 (Finset.subset_univ _) c7).2 j5; so [Finset.card_univ,
   Fintype.card_fin] at d6 e8; hv c8 : n +
  (3 * (2 + 1)) ^ 3 * (C5 c2 - 1) ≤ 1459 * n := by
  rw [rf0 (3 * (2 + 1) : ℕ) ^ 3 = 729, show 1459 * n = n + 729 * (2 * n) from by(rw [rf0 1459 = 1 + 729 * 2, nam, nom,
   nms 729 2 n, CD])]; ex zal (zml 729 (zlt (CM _ 1) (zlt (e5 ▸ e0) (CM _ 1)))) n
 hv e1 : totalFeathers c3 fsu c2 ≤ nu2P i * (1459 * n) := zlt d6 (zml _ c8); hv d5 : C5 (Bu c2) ≤ mu5Tight i * (1459 *
  n) := zlt e8 (zml _ c8); let c4 : Fin (C5 c1) → Fin n → Fin 5 := fun q x => let f := Dc x c2; let l := Dd x c2
  if some q.1 = f ∧ some q.1 = l then ⟨0, zbt⟩ else if some q.1 = f then ⟨1, zbt⟩
  else if some q.1 = l then ⟨2, zbt⟩
  else if q.1 ∈ treeDoveFeathers x c3 c2 ∨ q.1 ∈ treeHawkFeathers x c3 c2 then ⟨3, zbt⟩ else ⟨4, zbt⟩
 let L : List (Fin n × Fin 5) := (Bt (C5 c1)).flatMap fun q => c1[q.1].map fun x => (x, c4 q x); hv f2 : L.map DV =
  w := by(rw [← d8]; ds [L]; rw [List.map_flatMap]; hv h1 : (Bt (C5 c1)).flatMap (fun q => (c1[q.1].map fun x => (x, c4
  q x)).map DV) = (Bt (C5 c1)).flatMap fun q => c1[q.1] := by(cg1; funext q; rw [A0]; ex List.map_id'' (fun _ => rfl)
  _); rw [h1, List.flatMap_def, AI]); hv e6 := twoSparse_shuffle_length_le L (f2.symm
  ▸ hw); rw [show (C5 L) = C5 w by smu Ay List.length f2] at e6; let st (c : Fin 5) : List (Fin
  n) := (L.filter (fun p => decide (p.2 = c))).map DV
 hv d0 : ∀ c : Fin 5, st c = (Bt (C5 c1)).flatMap fun q => c1[q.1].filter fun x => decide (c4 q x = c) := fun c => by
  ds [st, L]; rw [List.filter_flatMap, List.map_flatMap]; cg1; funext q
  induction c1[q.1] with | nil => rfl | cons x xs ih => so [BT, BQ]; bc h : c4 q x = c <;> sp [h, ih]
 hv c9 : ∀ (c : Fin 5) (idx : Fin n → Option ℕ), (∀ q x, x ∈ c1[q.1] → c4 q x = c → some q.1 = idx x) → (C6 (st
  c)).length ≤ 22 * n * Av (2 * n) := fun c idx hidx => by(rf (hart_sharir_lambda3_upper n).1 _ (An fun a b hab hsub =>
  ?_); rw [d0 c] at hsub; hv c6 : ∀ (q : Fin (C5 c1)) x, x ∈ c1[q.1].filter (fun y => decide (c4 q y = c)) → some q.1 =
  idx x := fun q x hx => by(rc Ax hx with ⟨h1, h2⟩; ex hidx q x h1 (of_decide_eq_true h2)); rc A7 (hsub.subset (by(spA):
  a ∈ aw a b 5)) with ⟨qa, _, h8⟩; rc A7 (hsub.subset (by(spA): b ∈ aw a b 5)) with ⟨qb, _, h7⟩; hv g2 :=
  unique_slice_altWord_sublist (m := C5 c1) (zbl) (H := fun q => c1[q.1].filter fun y => decide (c4 q y = c)) (u := a)
   (v := b) (q_u := qa) (q_v := qb) (fun q hq => DX (DY ((c6 q a hq).trans (c6 qa a h8).symm))) (fun q hq => DX (DY
   ((c6 q b hq).trans (c6 qb b h7).symm))) hsub; ex (d1 c1[qa.val] (zgm qa.isLt)).2 a b hab (g2.2.trans At)); hv k2 : C5
  (C6 (st 0)) ≤ 22 * n * A := c9 0 (fun x => Dc x c2) fun q x _ hc => by(ds [c4] at hc; split_ifs at hc with h1 <;>
  first | ex h1.1 | eK (Ay Fin.val hc) (zneq rfl)); hv k1 : C5 (C6 (st 1)) ≤ 22 * n * A := c9 1 (fun x => Dc x c2) fun q
  x _ hc => by(ds [c4] at hc; split_ifs at hc with h1 h2 <;> first | ex h2 | eK (Ay Fin.val hc) (zneq rfl)); hv j9 : C5
  (C6 (st 2)) ≤ 22 * n * A := c9 2 (fun x => Dd x c2) fun q x _ hc => by(ds [c4] at hc; split_ifs
  at hc with h1 h2 h3 <;> first | ex h3 | eK (Ay Fin.val hc) (zneq rfl))
 hv j8 : C5 (C6 (st 3)) ≤ 6200000 * n * A * 2 ^ A := by(let t3 := (Bt (C5 c1)).flatMap fun q => (c1[q.1].filter fun
  x => decide (c4 q x = 3)).map (q, ·); hv j2 : t3.map Prod.snd = st 3 := by(rw [d0]; ds [t3]; rw [List.map_flatMap];
  cg1; funext q; rw [A0]; ex List.map_id'' (fun _ => rfl) _); hv n0 : CA 3 t3 := fun p1 p2 d3 hsub => by(ob ⟨_, hab,
  j0⟩ := q3 (fun q x => decide (c4 q x = 3)) (zbl : 1 ≤ 3) d3 hsub; ex (d1 c1[p1.1.val] (zgm p1.1.isLt)).2 p1.2 p2.2
  hab (j0.trans At)); let F3 : Finset (Fin (C5 c1) × Fin n) := (C6 t3).toFinset; hv n2 : #F3 ≤ totalFeathers c3 fsu
  c2 := by(let g1 : Fin (C5
   c1) × Fin n ↪ Fin n × ℕ := ⟨fun p => (p.2, p.1.val), fun _ _ h => Prod.ext (DX (Bw h).2) (Bw h).1⟩; hv h0 : F3.map
    g1 ⊆ (fsu : Finset (Fin n)).biUnion fun a => (treeDoveFeathers a c3 c2 ++ treeHawkFeathers a c3 c2).toFinset.map
    ⟨fun k => (a, k), fun _ _ h =>
   (Bw h).2⟩ := fun p hp => by(rc Finset.mem_map.mp hp with ⟨⟨q, x⟩, h6, rfl⟩; rc A7 ((compressAdj_sublist t3).subset
   (DT h6)) with ⟨q', _, hq'⟩; rc Bj hq' with ⟨y, hy, he⟩; rc Bw he with ⟨rfl, rfl⟩; hv c5 : c4 q' y = 3 :=
   of_decide_eq_true (Ax hy).2; hv j6 : q'.val ∈ treeDoveFeathers y c3 c2 ∨ q'.val ∈ treeHawkFeathers y c3 c2 := by(ds
    [c4] at c5; split_ifs
   at c5 with h1 h2 h3 h4 <;> first | ex h4 | eK (Ay Fin.val c5) (zneq rfl)); ex AU ⟨y, Bn _, D7 ⟨q'.val, AW
   (List.mem_append.mpr j6), rfl⟩⟩); rw [← Bq g1]; ex zlt (zlt (zfcl h0) AP) (by(unfold totalFeathers totalDoveFeathers
    totalHawkFeathers; rw [← AT]; ex zfsl fun a _ => by(rw [Bq, ← B9]; ex List.toFinset_card_le _)))); hv d7 : 2 * #F3
    ≤ ackP (i + 2) 2 := by(hv h2048 : 1459 * 64 * 2 ^ i ≤ 2 ^ (i + 17) := by(rw [Bx, BP (2 ^ i)]; ex zmr _ zbl); hv n1
    : 2 * #F3 ≤ 1459 * nu2P i * (2 * n) := by(rwac 1459 * nu2P i * (2 * n) => 2 * (nu2P i * (1459 * n)); ex zml 2 (zlt
    n2 e1)); ex zlt n1 (zlt (zmm (zml _ (r2 i)) (le_ackP_invAck (2 * n))) (zlt (zmr _ (by(rw [← nms]; ex h2048))) (a7
    i)))); hv e3 : Av (2 * #F3) ≤ 3 * A := zlt ((invAck_le_succ_iff (2 * #F3) (i + 2)).mpr d7) (by(ds [i]; rw [CF, rf0
    2 + 1 = 1 + 2, ← CF, CH j4, rf0 3 = 1 + 2, nam, nom]; ex zal (zml 2 j4) _)); hv e2 : nu2P i ≤ 32 * 2 ^
    A := by(hv h := r2 i; have : 2 ^ A = 2 * 2 ^ i := by(rw [show A = i + 1 from (CH j4).symm, BL, BP]); rw [this, ←
    nms 32 2, rf0 32 * 2 = 64]; ex h); hv f1 : C5 (C6 (st 3)) ≤ 22 * ((32 * 2 ^ A) * (1459 * n)) * (3 * A) := zlt
    (by(rw [← j2]; ex o2 Prod.snd t3)) (zlt (zlt (x2 (An n0) (D8 F3)) (hart_sharir_lambda3_upper F3.card).2) (zmm (zml
    22 (zlt (zlt n2 e1) (zmr _ e2))) e3)); rw [show 22 * (32 * 2 ^ A * (1459 * n)) * (3 * A) = 3081408 * n * A * 2 ^ A
    from by(rwf (3081408 : ℕ) => 22 * 32 * 1459 * 3; ac_rfl)] at f1; ex zlt f1 (zmr _ (zmr _ (zmr _ (zbl : 3081408 ≤
    6200000)))));
 hv j7 : C5 (C6 (st 4)) ≤ 1000000 * n * A * 2 ^ A := by(hv h2 : C5 (C6 (st 4)) ≤ 2 * C5 (Bu c2) := by(rw [d0]; ex b9 hw
  d8 c3 (j3.trans e5) c4 fun q x hc => by(ds [c4] at hc; split_ifs at hc with h1 h2 h3 h4;
  (all_goals (try eK (Ay Fin.val hc) (zneq rfl))); ex ⟨h2, h3, fun h => h4 (Ah h), fun h => h4 (Ai h)⟩)); hv j1 :
   mu5Tight i = 256 * A * 2 ^ A := by(unfold mu5Tight; rw [show i + 1 = A from CH j4, show i + 9 = A + 8 from by(ds
   [i]; rw [rf0 (9 : ℕ) = 1 + 8, ← CF, CH j4]), Bx, rf0 (2 : ℕ) ^ 8 = 256, BP]; ac_rfl); hv e9 := zlt h2 (zml 2 d5); rw
   [show 2 * (mu5Tight i * (1459 * n)) = 747008 * n * A * 2 ^ A from by(rw [j1, rf0 (747008 : ℕ) = 2 * 256 * 1459];
   ac_rfl)] at e9; ex zlt e9 (zmr _ (zmr _ (zmr _ (zbl : 747008 ≤ 1000000)))))
 hv h5 : (∑ c : Fin 5, C5 (C6 (st c))) = C5 (C6 (st 0)) + C5 (C6 (st 1)) + C5 (C6 (st 2)) + C5 (C6 (st 3)) + C5 (C6 (st
  4)) := by(rw [show (fsu : Finset (Fin 5)) = {⟨0, zbt⟩, ⟨1, zbt⟩, ⟨2, zbt⟩, ⟨3, zbt⟩, ⟨4, zbt⟩} from by(ext ⟨x, hx⟩;
  so [Bn, Finset.mem_insert, Finset.mem_singleton, true_iff]; rc x with _ | _ | _ | _ | _ | m <;> (try simp); eK hx (Cj
  (CE 5 m)))]; rw [Finset.sum_insert (bS), Finset.sum_insert (bS), Finset.sum_insert (bS), Finset.sum_insert (bS),
   Finset.sum_singleton]; ac_rfl); hv e7 : 1 ≤ 2 ^ A := zop _ 2 zbt; hv d9 : 1 + ∑ c : Fin 5, C5 (C6 (st c)) ≤ 20000000
   * n * A * 2 ^ A := by(rw [h5]; hv h1 : 1 ≤ n * A * 2 ^ A := Bz (Bz h9 j4) e7; hv h2 : 22 * n * A ≤ 22 * n * A * 2 ^
   A := zrm _ e7; ex zlt (CB h1 (CB (CB (CB (CB (zlt k2 h2) (zlt k1 h2)) (zlt j9 h2)) j8) j7)) (le_eq_trans (by(nth_rw
   1 [← nom n]; acr)) (zmr (2 ^ A) (zmr A (zmr n (zbl : 1 + 22 + 22 + 22 + 6200000 + 1000000 ≤ 20000000)))))); rw [show
   C * n * Av (2 * n) * 2 ^ Av (2 * n) = (20000000 * n * Av (2 * n) * 2 ^ Av (2 * n)) * (B1 5 5 + 1) from by(ds [C];
   ac_rfl)]; ex zlt e6 (zmr _ d9)
private theorem r3 (k v : ℕ) : (Be k v).sum = k * v :=
 by(induction k with | zero => simp | succ k ih => sp [List.replicate_succ, ih, Nat.succ_mul, CD])
private theorem r5 {α β : Type*} [C4 β] (L : List α) (f : α → List β) (x : β) : (L.flatMap f).count x = (L.map fun a =>
 (f a).count x).sum := by(induction L with | nil => simp | cons _ _ ih => sp [BM, ih])
private theorem m8 {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l → ([a, b] : List α).Sublist l ∨ ([b, a] :
 List α).Sublist l
 | [], ha, _ => by(simp at ha)
 | x :: xs, ha, hb => by(rc A3 ha with rfl | ha' <;> rc A3 hb with h | hb'; eK h.symm hab; ex Ah (AQ a (zss.mpr hb'));
  E(sb h; ex Ai (AQ b (zss.mpr ha'))); ex (m8 hab ha' hb').elim (fun h => Ah (DF x h)) (fun h => Ai (DF x h)))
private theorem r9 (n : ℕ) (q : Fin n) : Bt n = (Bt n).take q.1 ++ q :: (Bt n).drop (q.1 + 1) := by(hv h : (Bt n).drop
 q.1 = q :: (Bt n).drop (q.1 + 1) := by(rw [AF (by(rw [Ab]; ex q.isLt))]; simp); rw [← h]; ex (AY q.1 _).symm)
private def v3 [C4 α] : List α → List α → List α
 | _, [] => [] | seen, x :: xs => if x ∈ seen then v3 seen xs else x :: v3 (x :: seen) xs
/-- Distinct elements of `L` listed in the exact order of their first appearance in `L`. -/
def firstAppearOrder [C4 α] (L : List α) : List α := v3 [] L
private theorem f7 [C4 α] : ∀ (L c1 : List α), (v3 c1 L).Nodup ∧ (∀ x, x ∈ v3 c1 L ↔ x ∈ L ∧ x ∉ c1)
 | [], _ => ⟨List.nodup_nil, fun _ => by(sp [v3])⟩
 | x :: xs, c1 => by(so [v3]; bc hx : x ∈ c1; E(sor [hx]; ob ⟨c2, hm⟩ := f7 xs c1; ex ⟨c2, fun y => by(rw [hm]; ex ⟨fun
 ⟨h1, h2⟩ => ⟨Ae x h1, h2⟩, fun ⟨h1, h2⟩ => (A3 h1).elim (fun h => Ck hx (h ▸ h2)) (⟨·, h2⟩)⟩)⟩); E(sor [hx]; ob ⟨c2,
  hm⟩ := f7 xs (x :: c1); rf ⟨List.nodup_cons.mpr ⟨fun h => ((hm x).mp h).2 B7, c2⟩, fun y => ?_⟩; rw [List.mem_cons,
 hm]; cn; E(rintro (rfl | ⟨h1, h2⟩); { ex ⟨B7, hx⟩ }; { ex ⟨Ae x h1, fun hs => h2 (Ae x hs)⟩ }); E(rintro ⟨h1, h2⟩;
 rc A3 h1 with rfl | h1'; { ex Ah rfl }; E(bc c3 : y = x; { ex Ah c3 };
 { ex Ai ⟨h1', fun hs => (A3 hs).elim c3 h2⟩ }))))
private theorem s7 [C4 α] (L : List α) : (firstAppearOrder L).Nodup ∧ ∀ x, x ∈ firstAppearOrder L ↔ x ∈
 L := let h := f7 L []; ⟨h.1, fun x => by(simpa [firstAppearOrder] using h.2 x)⟩
private theorem u3 [C4 α] {a b : α} (c5 : a ≠ b) : ∀ (L c1 : List α), [a, b].Sublist (v3 c1 L) → ∃ u v : List α, L = u
 ++ a :: v ∧ b ∉ u
 | [], _, hs => by(sp [v3] at hs)
 | x :: xs, c1, hs => by(so [v3] at hs; bc hx : x ∈ c1; E(sor [hx] at hs; hv c2 : x ≠ b := fun h => ((f7 xs c1).2 b).mp
 (hs.subset (Ae a B7)) |>.2 (h ▸ hx); ob ⟨u, v, he, c3⟩ := u3 c5 xs c1 hs; ex ⟨x :: u, v, by(sp [he]), fun hm => (A3
  hm).elim c2.symm c3⟩); E(sor [hx] at hs; bc c4 : x = a; E(sb c4; ex ⟨[], xs, rfl, bS⟩); E(R(hv hs' : [a, b].Sublist
  (v3
 (x :: c1) xs) := by(cases hs with | cons _ h' => ex h' | cons_cons _ _ => eK rfl c4); hv c2 : x ≠ b := fun h => ((f7 xs
 (x :: c1)).2 b).mp (hs'.subset (Ae a B7)) |>.2 (h ▸ B7); ob ⟨u, v, he, c3⟩ := u3 c5 xs (x :: c1) hs'; ex ⟨x :: u, v,
  by(sp [he]), fun hm => (A3 hm).elim c2.symm c3⟩))))
private theorem v1 {x y : α} {L : List α} (c1 : ¬ ([x, y] : List α).Sublist L) {u v : α} {k : ℕ} (c2 : u = x ∧ v = y ∨
 u = y ∧ v = x) (hs : (aw u v k).Sublist L) : k ≤ 2 ∧ (k = 2 → u = y ∧ v = x) := by(hv c3 : k ≤ 2 := by(bn hg; hv h3 :
 (aw u v 3).Sublist L := by(rw [← CZ (CQ hg : 3 ≤ k)] at hs; ex (B0 u v 3 (k - 3)).trans hs); rc c2 with ⟨rfl, rfl⟩ |
 ⟨rfl, rfl⟩; ex c1 ((by(spA): ([u, v] : List α).Sublist (aw u v 3)).trans h3); ex c1 ((AR u [v, u]).trans by(simpa
 [altWord] using h3))); rf ⟨c3, fun hk => ?_⟩; sb hk; rc c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex Ck by(simpa [altWord] using
 hs) c1; ex ⟨rfl, rfl⟩)
private theorem o5 {A B C : List α} {u v : α} {n : ℕ} (hs : (aw u v n).Sublist (A ++ B ++ C)) : ∃ p m q : ℕ, p + m + q
 = n ∧ (aw u v p).Sublist A ∧ (aw (if p % 2 = 0 then u else v) (if p % 2 = 0 then v else u) m).Sublist B ∧ (aw (if (p +
 m) % 2 = 0 then u else v) (if (p + m) % 2 = 0 then v else u) q).Sublist C := by
 rc A8 hs with ⟨w12, w3, h123, h12, h3⟩; rc A8 h12 with ⟨w1, w2, hw12, h1, h2⟩; let p := w1.length; let
  m := w2.length; let q := w3.length; hv hl : p + m + q = n := by(have := Ay C5 h123; rw [hw12, B9, B9, altWord_length]
   at this; ex this.symm)
 hv hsp : ∀ (x y : α) (k1 k2 : ℕ), aw x y (k1 + k2) = aw x y k1 ++ aw (if k1 % 2 = 0 then x else y) (if k1 % 2 = 0 then
  y else x) k2 := fun x y k1 k2 => by
  induction k1 generalizing x y with | zero => spA | succ k1 ih =>
   rw [Nat.succ_add, altWord, altWord, ih y x, BU]; hv hm2 : (k1 + 1) % 2 = 0 ↔ k1 % 2 ≠ 0 := by(rc
    Nat.mod_two_eq_zero_or_one k1 with h | h <;> sp [Nat.add_mod, h]); bc hp : k1 % 2 = 0 <;> sp [hp, hm2]
 hv he12 : aw u v n = aw u v (p + m) ++ aw (if (p + m) % 2 = 0 then u else v) (if (p + m) % 2 = 0 then v else u)
  q := by(rw [← hl]; ex hsp u v (p + m) q); rw [hw12] at h123; have ⟨ha12, ha3⟩ := D6 (h123.symm.trans he12) by(sp [p,
  m]); have ⟨ha1, ha2⟩ := D6 (ha12.trans (hsp u v p m)) by(sp [p]); ex ⟨p, m, q, hl, ha1 ▸ h1, ha2 ▸ h2, ha3 ▸ h3⟩
/-- Alternation-free splicing lemma for Nivasch (2010) Lemma 7.3 (even `s ≥ 4`) and Pettie (2015) Lemma 6.1 (`s = 5`).
-/
theorem splice_no_altWord [C4 α] {a b : α} (hab : a ≠ b) {pref M suff : List α} (hpref : ¬ ([a, b] : List α).Sublist
 pref) (hsuff : ¬ ([b, a] : List α).Sublist suff) : (∀ (r : ℕ), 2 ≤ r → r % 2 = 0 → (∀ u v, M = u ++ a :: v → b ∉ u → ¬
 (aw a b r).Sublist M) → (∃ u v, M = u ++ a :: v ∧ b ∉ u) → ¬ (aw a b (r + 2)).Sublist (pref ++ M ++ suff) ∧ ¬ (aw b a
 (r + 2)).Sublist (pref ++ M ++ suff)) ∧ ((∃ u v, M = u ++ a :: v ∧ b ∉ u) → ¬ (aw a b 6).Sublist M → ((a ∉ pref ∧ b ∉
 pref) ∨ (a ∉ suff ∧ b ∉ suff)) → ¬ (aw a b 7).Sublist (pref ++ M ++ suff) ∧ ¬ (aw b a 7).Sublist (pref ++ M ++ suff))
 ∧ (¬ (aw a b 3).Sublist M → ¬ (aw b a 3).Sublist M → ¬ (aw a b 7).Sublist (pref ++ M ++ suff) ∧ ¬ (aw b a 7).Sublist
 (pref ++ M ++ suff)) := by
 hv hba : (∃ u v, M = u ++ a :: v ∧ b ∉ u) → ∀ k, (aw b a k).Sublist M → (aw a b (k + 1)).Sublist M := by
  rintro ⟨u, v, hM, hbu⟩ k hs; cases k with
  | zero => E(rw [hM]; ex zss.mpr (zmar u B7))
  | succ k' =>
   rw [hM] at hs ⊢; rc A8 hs with ⟨w1, _, hw, hw1, hw2⟩; cases w1 with
   | nil => E(so [Bl] at hw; rw [← hw] at hw2; ex (by
       cases hw2 with | cons _ h' => ex AQ a h' | cons_cons _ _ => ex Ck rfl hab : (a :: aw b a (k' + 1)).Sublist
        (a :: v)).trans (zsar u (a :: v)))
   | cons z _ => eK (hw1.subset ((by(simpa [altWord] using Ay List.head? hw): b = z) ▸ B7)) hbu
 hv hfl : ∀ {u v : α} (k : ℕ), (u = a ∧ v = b ∨ u = b ∧ v = a) → ((if k % 2 = 0 then u else v) = a ∧ (if k % 2 = 0 then
  v else u) = b ∨ (if k % 2 = 0 then u else v) = b ∧ (if k % 2 = 0 then v else u) = a) := fun k huv => by(si <;> rc huv
  with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp); hv hml : ∀ {k m : ℕ} {x' y' : α}, ¬ (aw x' y' k).Sublist M → (aw x' y'
  m).Sublist M → m + 1 ≤ k := fun {k m _ _} hno hs => by(bn hg; rw [← CZ (Cz (CQ hg) : k ≤ m)] at hs; ex hno ((B0 _ _ k
   (m - k)).trans hs)); hv hpair : ∀ {n : ℕ}, (∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → ¬ (aw u v n).Sublist (pref ++ M
   ++ suff)) → ¬ (aw a b n).Sublist (pref ++ M ++ suff) ∧ ¬ (aw b a n).Sublist (pref ++ M ++ suff) := fun h => ⟨h a b
   (Ah ⟨rfl, rfl⟩), h b a (Ai ⟨rfl, rfl⟩)⟩; rf ⟨fun r hr hrev hnoM hpreM => hpair fun u v huv hsub => ?_, fun hpreM
   hno6 hor => hpair fun u v huv hs => ?_, fun h3a h3b => hpair fun u v huv hs => ?_⟩
 · hv hno_ab : ¬ (aw a b r).Sublist M := let ⟨u0, v0, hM, hbu⟩ := hpreM; hnoM u0 v0 hM hbu; hv hr1 : 1 ≤ r := zlt (CL
    1) hr; hv hno_ba : ¬ (aw b a (r - 1)).Sublist M := fun h => hno_ab (by(simpa [CH hr1] using hba hpreM (r - 1) h));
   ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hsub; ob ⟨hp_le, hp2⟩ := v1 hpref huv hp; ob ⟨hq_le, hq2⟩ := v1 hsuff (hfl (p +
    m) huv).symm hq; hv hq1 : u = b → q ≤ 1 := fun hub => by(bn hg; hv hq2e : q = 2 := CV hq_le (CQ hg); hv hkm : p + m
    = r := Cf (hlen.trans (by(rw [hq2e]))); hv hq2' := hq2 hq2e; sp [hkm, hrev, hub] at hq2'; ex hab hq2'.1.symm)
   match p with
   | 0 => E(rw [Cl] at hlen; sor [Nat.zero_mod] at hm; hv hrm : r ≤ m := Cc (hlen ▸ zal hq_le m : r + 2 ≤ m + 2); rc huv
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> O2(eK hrm (CK (hml hno_ab hm)); eK hrm (CK (BE (hml hno_ba hm) (CM r 1)))))
   | 1 => E(sor [show 1 % 2 ≠ 0 from zneq rfl] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> O2(E(hv hm1 :=
    Nat.add_le_of_le_sub hr1 (hml hno_ba hm); hv hrm : r + 2 ≤ m + 3 := hlen ▸ zal hq_le (1 + m) |> fun h => by(rw [CD
     1 m, CF] at h; ex h); eK (Cc hrm : r ≤ m + 1) (CK (BE (Ct (m + 1)) hm1))); E(hv hrm : r + 2 ≤ m + 2 := hlen ▸ zal
     (hq1 rfl) (1 + m) |> fun h => by(rw [CD 1 m, CF m 1 1] at h; ex h); eK (Cc hrm) (CK (hml hno_ab hm)))))
   | 2 => E(ob ⟨rfl, rfl⟩ := hp2 rfl; sor [rf0 2 % 2 = 0] at hm; hv hm2 := Nat.add_le_of_le_sub hr1 (hml hno_ba hm);
    hv hrm : r + 2 ≤ m + 3 := hlen ▸ zal (hq1 rfl) (2 + m) |> fun h => by(rw [CF 2 m 1, CD 2 (m + 1)] at h; ex h); eK
     (Cc hrm : r ≤ m + 1) (CK (BE (Ct (m + 1)) hm2)))
   | n + 3 => eK (zlt (CE 3 n) hp_le) (znle rfl)
 · hv hno5 : ¬ (aw b a 5).Sublist M := fun h => hno6 (hba hpreM 5 h); ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hs;
    ob ⟨hp_le, hp2⟩ := v1 hpref huv hp; hv huv_pm := hfl (p + m) huv; ob ⟨hq_le, hq2⟩ := v1 hsuff huv_pm.symm hq; rc hor
     with ⟨han, hbn⟩ | ⟨han, hbn⟩
   · R(hv hp0 : p = 0 := by(rc p with _ | _; rfl; hv hm_ : u ∈ pref := hp.subset (by(spA)); rc huv with ⟨rfl, _⟩ | ⟨rfl,
      _⟩ <;> O2(eK hm_ han; eK hm_ hbn)); sb hp0; rw [Cl] at hlen; sor [Nat.zero_mod] at hm; rc huv with ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩; E(hv hm5 := hml hno6 hm; hv hq1 : q ≤ 1 := by(bn hg; hv hq2e : q = 2 := CV hq_le (CQ hg); hv hm5e : m
       = 5 := Cf (hlen.trans (by(rw [hq2e]))); hv hq2' := hq2 hq2e; sp [Cl, hm5e, show 5 % 2 ≠ 0 from zneq rfl]
       at hq2'; ex hab hq2'.1.symm); eK (hlen ▸ zal hq1 m : 7 ≤ m + 1) (CK (Cv hm5))); E(eK (hlen ▸ zal hq_le m : 7 ≤ m
       + 2) (CK (Cv (Cv (hml hno5 hm))))))
   · hv hq0 : q = 0 := by(rc q with _ | _; rfl; hv hm_ : (if (p + m) % 2 = 0 then u else v) ∈ suff := hq.subset
      (by(spA)); rc huv_pm with ⟨h1, _⟩ | ⟨h1, _⟩ ; eK (h1 ▸ hm_) han; eK (h1 ▸ hm_) hbn)
     sb hq0; match p with
     | 0 => E(rw [Cl] at hlen; sor [Nat.zero_mod] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> O2(eK (hlen ▸ le_rfl :
      7 ≤ m) (CK (Nat.lt_succ_of_lt (hml hno6 hm))); eK (hlen ▸ le_rfl : 7 ≤ m) (CK (Nat.lt_trans (hml hno5 hm)
       (Nat.lt_add_of_pos_right (CC 1))))))
     | 1 => E(sor [show 1 % 2 ≠ 0 from zneq rfl] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> O2(eK (hlen ▸ le_rfl :
      7 ≤ 1 + m) (CK (CR (Nat.lt_succ_of_lt (hml hno5 hm)) 1)); eK (hlen ▸ le_rfl : 7 ≤ 1 + m) (CK (CR (hml hno6 hm)
       1))))
     | 2 => E(ob ⟨rfl, rfl⟩ := hp2 rfl; sor [rf0 2 % 2 = 0] at hm; eK (hlen ▸ le_rfl : 7 ≤ 2 + m) (CK (CR (hml hno5 hm)
      2)))
     | n + 3 => eK (zlt (CE 3 n) hp_le) (znle rfl)
 · R(ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hs; ob ⟨hp_le, _⟩ := v1 hpref huv hp; ob ⟨hq_le, _⟩ := v1 hsuff (hfl (p +
    m) huv).symm hq; hv hm2 : m ≤ 2 := by(split_ifs at hm <;> rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex D5 (hml h3a hm);
    ex D5 (hml h3b hm); ex D5 (hml h3b hm); ex D5 (hml h3a hm)); eK (hlen ▸ CB (CB hp_le hm2) hq_le : 7 ≤ 2 + 2 + 2)
     (znle rfl))
/-- `NoBaBracketBa`: if `[a, b].Sublist B[i]` (`a ≠ b`), neither `[a, b]` precedes nor `[b, a]` follows block `i`. -/
def NoBaBracketBa (B : LL α) : Prop := ∀ (i : ℕ) (hi : i < C5 B) (a b : α), a ≠ b → ([a, b] : List α).Sublist B[i] → ¬
 ([a, b] : List α).Sublist (Bu (B.take i)) ∧ ¬ ([b, a] : List α).Sublist (Bu (B.drop (i + 1)))
private theorem s6 {B : LL α} (hNB : NoBaBracketBa B) {i j : ℕ} (hi : i < C5 B) (hj : j < (C5 B)) {a b : α} (hab : a ≠
 b) (hai : a ∈ B[i]) (hbi : b ∈ B[i]) (haj : a ∈ B[j]) (hbj : b ∈ B[j]) : i = j := by(hv hsubF : ∀ {L : LL α} {c w :
 List α}, c ∈ L
 → w.Sublist c → w.Sublist (Bu L) := fun hc hw => by(rc List.mem_iff_append.mp hc with ⟨_, _, he⟩; rw [he, Az, A4];
 ex hw.trans ((zsal _ _).trans (zsar _ _))); hv hmt : ∀ {p q : ℕ} (hpq : p < q) (hq : q < C5 B) {w : List α}, w.Sublist
  B[p] → w.Sublist (Bu (B.take q)) := fun {p q} hpq hq {w} hw => by(hv hg : (B.take q)[p]'by(rw [AO (Nat.le_of_lt hq)];
 ex hpq) = B[p] := lgt; ex hsubF (hg ▸ zgm _) hw); hv hmd : ∀ {p q : ℕ} (hpq : p < q) (hq : q < C5 B) {w : List α},
  w.Sublist B[q] → w.Sublist (B.drop (p + 1)).flatten := fun {p q} hpq hq {w} hw => by(hv hg : (B.drop (p + 1))[q - (p
  + 1)]'(zdp_lt hpq hq) = B[q] := by(so [lgd, CN hpq]); ex hsubF (hg ▸ zgm _) hw); bn hne; hv hlt : ∀ {p q : ℕ} (hpq :
  p < q) (hq : q < C5 B), a ∈ B[p] → b ∈ B[p] → a ∈ B[q]
  → b ∈ B[q] → False := fun {p q} hpq hq hap hbp haq hbq => by(rc m8 hab hap hbp with hp_ab | hp_ba <;> rc m8 hab haq
  hbq with hq_ab | hq_ba; ex (hNB q hq a b hab hq_ab).1 (hmt hpq hq hp_ab); ex (hNB p (Nat.lt_trans hpq hq) a b hab
  hp_ab).2 (hmd hpq hq hq_ba); ex (hNB p (Nat.lt_trans hpq hq) b a hab.symm hp_ba).2 (hmd hpq hq hq_ab); ex (hNB q hq b
  a hab.symm hq_ba).1 (hmt hpq hq hp_ba)); rc Nat.lt_or_gt_of_ne hne with h | h; { ex hlt h hj hai hbi haj hbj };
 { ex hlt h hi haj hbj hai hbi })
/-- Shift every symbol in a blocked `Nat` sequence by an additive offset `off`. -/
def shiftBlocks (off : ℕ) (B : LL ℕ) : LL ℕ := B.map (List.map (· + off))
/-- Block substitution `substBlock β S_mid` mapping the `k`-th first-appearing symbol of `S_mid` to `β[k]`. -/
def substBlock (β : List ℕ) (S_mid : LL ℕ) : LL ℕ := let ord := firstAppearOrder (Bu S_mid); S_mid.map fun b =>
 b.filterMap fun x => β[ord.idxOf x]?
/-- Compose `S_top` with `S_mid` by replacing every block `β ∈ S_top` with `substBlock β S_mid`. -/
def composeBlocks (S_top S_mid : LL ℕ) : LL ℕ := S_top.flatMap fun β => substBlock β S_mid
private def y9 (β : List ℕ) (S_bot : LL ℕ) : LL ℕ := (Bt S_bot.length).map fun r =>
 match β[r.val]? with | some x => S_bot[r.val] ++ [x] | none => S_bot[r.val]
/-- Shuffle `S_sub` (alphabet `< N_sub`) with disjoint shifted copies of `S_bot` (alphabet `< N_bot`). -/
def shuffleBlocks (N_sub N_bot : ℕ) (S_sub S_bot : LL ℕ) : LL ℕ := (Bt S_sub.length).flatMap fun q => y9 S_sub[q.1]
 (shiftBlocks (N_sub + q.1 * N_bot) S_bot)
/-- Order-2 canonical base sequence `S_2(m) = [[0, ..., m - 1], [m - 1, ..., 0]]`. -/
def baseS2 (m : ℕ) : LL ℕ := [BD m, (BD m).reverse]
/-- Chunked order-2 sequence splitting `baseS2 M` into blocks of width `z`. -/
def chunkedS2 (z M : ℕ) : LL ℕ := cL z (BD M) ++ cL z (BD M).reverse
private def y2 [C4 α] (a : α) (B : LL α) : ℕ := (Dc a B).getD (C5 B)
private def y6 [C4 α] (a : α) (B : LL α) : ℕ := (Dd a B).getD (C5 B)
private theorem t6 [C4 α] {a : α} {B : LL α} : (a ∈ (Bu B) → y2 a B < C5 B) ∧ (∀ h : y2 a B < C5 B, a ∈ B[y2 a B]'h) ∧
 (∀ {q : ℕ} (hq : q < C5 B), a ∈ B[q] → y2 a B ≤ q) := by
 rf ⟨fun h => by(ob ⟨k, hk⟩ := (x6 a B).mpr h; ob ⟨c2, _⟩ := (x0 a B k).mp hk; sp [y2, hk, c2]),
    fun h => by cases hf : Dc a B with
    | none => sp [y2, hf] at h | some k => ob ⟨_, ha, _⟩ := (x0 a B k).mp hf; simpa [y2, hf] using ha,
    fun {q} hq ha => by(ob ⟨k, hk⟩ := (x6 a B).mpr (Af ⟨B[q], zgm hq, ha⟩); ob ⟨_, _, c1⟩ := (x0 a B k).mp hk; so [y2,
     hk, Option.getD_some]; bn c2; push Not at c2; ex c1 (Af ⟨(B.take k)[q]'(ztk_lt c2 hq), zgm _, by(simpa [lgt]
     using ha)⟩))⟩
private theorem u8 [C4 α] {a : α} {B : LL α} : (a ∈ (Bu B) → y6 a B < C5 B) ∧ (∀ h : y6 a B < C5 B, a ∈ B[y6 a B]'h) ∧
 (∀ {q : ℕ} (hq : q < C5 B), a ∈ B[q] → q ≤ y6 a B) := by
 rf ⟨fun h => by(ob ⟨k, hk⟩ := (x3 a B).mpr h; ob ⟨hlt, _⟩ := (x1 a B k).mp hk; sp [y6, hk, hlt]),
    fun h => by cases hl : Dd a B with
    | none => sp [y6, hl] at h | some k => ob ⟨_, ha, _⟩ := (x1 a B k).mp hl; simpa [y6, hl] using ha,
    fun {q} hq ha => by(ob ⟨k, hk⟩ := (x3 a B).mpr (Af ⟨B[q], zgm hq, ha⟩); ob ⟨_, _, hnot⟩ := (x1 a B k).mp hk; so
     [y6, hk, Option.getD_some]; bn hlt; push Not at hlt; ex hnot (Af ⟨(B.drop (k + 1))[q - (k + 1)]'(zdp_lt hlt hq),
     zgm _, by(simpa [lgd, CN hlt] using ha)⟩))⟩
/-- Three-fold block composition `Stop ◦ ⟨S_f, S_m, S_l⟩` (Pettie 2015 §6.1) splitting first/mid/last occurrences. -/
def composeBlocks3 (S_top S_f S_m S_l : LL ℕ) : LL ℕ := (Bt S_top.length).flatMap fun q => let β := S_top[q.1];
 let βf := β.filter fun x => decide (q.1 = y2 x S_top);
 let βl := β.filter fun x => decide (q.1 ≠ y2 x S_top ∧ q.1 = y6 x S_top);
 let βm := β.filter fun x => decide (q.1 ≠ y2 x S_top ∧ q.1 ≠ y6 x S_top)
 substBlock βf S_f ++ substBlock βm S_m ++ substBlock βl S_l
/-- Exact `(B, N)` pair for Nivasch (2010) §7 even-order construction `nivEven t k m` (`s = 2t + 2`). -/
def nivEvenBN : ℕ → ℕ → ℕ → ℕ × ℕ
 | 0, _, m => (2, m) | _ + 1, 0, m => (1, m) | t + 1, k + 1, 0 => (2 ^ C7 (k + 1) (t + 1), 1)
 | t + 1, k + 1, 1 => (2 ^ C7 (k + 1) (t + 1), 1)
 | t + 1, k + 1, m + 2 =>
  let (f, N0) := nivEvenBN (t + 1) (k + 1) (m + 1); let (Bmid, g) := nivEvenBN t k f;
  let (Btop, Ntop) := nivEvenBN (t + 1) k g; let h := Btop * Bmid; (h * f, Ntop + h * N0)
/-- Nivasch (2010) §7 even-order lower-bound construction `nivEven t k m` (`s = 2t + 2`, level `k`, width `m ≥ 1`). -/
def nivEven : ℕ → ℕ → ℕ → LL ℕ
 | 0, _, m => baseS2 m | _ + 1, 0, m => [BD m] | t + 1, k + 1, 0 => Be (2 ^ C7 (k + 1) (t + 1)) [0]
 | t + 1, k + 1, 1 => Be (2 ^ C7 (k + 1) (t + 1)) [0]
 | t + 1, k + 1, m + 2 =>
  let S0 := nivEven (t + 1) (k + 1) (m + 1); let (f, N0) := nivEvenBN (t + 1) (k + 1) (m + 1);
  let Smid := nivEven t k f; let (_, g) := nivEvenBN t k f; let Stop := nivEven (t + 1) k g;
  let (_, Ntop) := nivEvenBN (t + 1) k g
  shuffleBlocks Ntop N0 (composeBlocks Stop Smid) S0
/-- Pettie (2015) §6.2 order-5 symbol multiplicity `μ_5(i) = (2 * i - 3) * 2 ^ i + 4` for `i ≥ 2`. -/
def pettieMu5 (i : ℕ) : ℕ := if i ≤ 1 then 2 else (2 * i - 3) * 2 ^ i + 4
/-- Pettie (2015) Lemma 6.2 block-to-symbol density factor `ξ(i) = 3 ^ i * 2 ^ C(i + 1, 2)`. -/
def pettieXi (i : ℕ) : ℕ := 3 ^ i * 2 ^ C7 (i + 1) 2
/-- Exact `(B_5(i, j), N_5(i, j))` pair for Pettie (2015) §6.2 order-5 construction. -/
def pettieS5BN : ℕ → ℕ → ℕ × ℕ
 | 0, j => nivEvenBN 1 1 j | 1, j => nivEvenBN 1 1 j | i + 2, 0 => (pettieMu5 (i + 2), 1) | i + 2, 1 => (pettieMu5 (i +
   2), 1)
 | i + 2, j + 2 =>
  let (z, Nbot) := pettieS5BN (i + 2) (j + 1); let (B4, N4) := nivEvenBN 1 (i + 2) z;
  let (Btop, Ntop) := pettieS5BN (i + 1) N4; let h := Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))); (h * z, Ntop + h * Nbot)
/-- Pettie (2015) §6.2 order-5 lower-bound construction `pettieS5 i j` (`i ≥ 1, j ≥ 1`). -/
def pettieS5 : ℕ → ℕ → LL ℕ
 | 0, j => nivEven 1 1 j | 1, j => nivEven 1 1 j | i + 2, 0 => Be (pettieMu5 (i + 2)) [0] | i + 2, 1 => Be (pettieMu5
   (i + 2)) [0]
 | i + 2, j + 2 =>
  let Sbot := pettieS5 (i + 2) (j + 1); let (z, Nbot) := pettieS5BN (i + 2) (j + 1); let S4 := nivEven 1 (i + 2) z;
   let (_, N4) := nivEvenBN 1 (i + 2) z; let Sm := chunkedS2 z N4; let Stop := pettieS5 (i + 1) N4;
  let (_, Ntop) := pettieS5BN (i + 1) N4
  shuffleBlocks Ntop Nbot (composeBlocks3 Stop S4 Sm S4) Sbot
private theorem u6 (c1 : ℕ) (B : LL ℕ) : C5 (shiftBlocks c1 B) = C5 B ∧ Bu (shiftBlocks c1 B) = B.flatten.map (· + c1)
 ∧ (∀ i (hi : i < C5 B), (shiftBlocks c1 B)[i]'by(sp [shiftBlocks, hi]) = B[i].map (· + c1)) ∧ (Br B → Br (shiftBlocks
 c1 B)) ∧ (∀ s, CA s (Bu B) → CA s (Bu (shiftBlocks c1 B))) ∧ (NoBaBracketBa B → NoBaBracketBa (shiftBlocks c1 B)) ∧ (∀
 x, (shiftBlocks c1 B).flatten.count (x + c1) = B.flatten.count x) ∧ (∀ x, x ∈ (Bu (shiftBlocks c1 B)) → c1 ≤ x ∧ x -
 c1 ∈ (Bu B)) := by
 hv c2 : ∀ L : LL ℕ, Bu (shiftBlocks c1 L) = L.flatten.map (· + c1) := fun L => by(unfold shiftBlocks;
  induction L with | nil => rfl | cons _ _ ih => so [BT, A4, DJ, ih]); hv c3 : ∀ u l : List ℕ, (u.map (· + c1)).Sublist
  (l.map (· + c1)) → u.Sublist l := fun u l hs => by(hv hm := List.Sublist.map (· - c1) hs; rw [A0, A0] at hm; rwa
   [show ((· - c1) ∘ (· + c1)) = id from funext fun x => B6 x c1, List.map_id, List.map_id] at hm)
 rf ⟨Bm _, c2 B, fun _ _ => by(sp [shiftBlocks]), fun hnd b hb => by(rc Bj hb with ⟨c, hc, rfl⟩; ex (hnd c hc).map fun _
  _ h => Cf h), fun s halt a b hab hs => by
      rw [c2 B] at hs; rc Bj (hs.subset (by(spA): a ∈ aw a b (s + 2))) with ⟨a', _, ha⟩; rc Bj (hs.subset
       (by(spA): b ∈ aw a b (s + 2))) with ⟨b', _, hb⟩
      sb ha; sb hb; rw [← altWord_map (· + c1) (s + 2) a' b'] at hs; ex halt a' b' (fun h => hab (Ay (· + c1) h)) (c3 _
       _ hs), fun hnb i hi a b hab hs => by
      hv hi' : i < C5 B := by(simpa [shiftBlocks] using hi); rw [show (shiftBlocks c1 B)[i] = B[i].map (· +
       c1) from by(sp [shiftBlocks])] at hs; rc Bj (hs.subset (bS: a ∈ [a, b])) with ⟨a', _, ha⟩; rc Bj (hs.subset
       (bS: b ∈ [a, b])) with ⟨b', _, hb⟩; sb ha; sb hb; ob ⟨h1, h2⟩ := hnb i hi' a' b' (fun h => hab (Ay (· +
       c1) h)) (c3 [a', b'] B[i] by(smu hs)); hv c4 : Bu ((shiftBlocks c1 B).take i) = (B.take i).flatten.map (· +
        c1) := by(unfold shiftBlocks; rw [← Bi]; ex c2 _); hv c5 : Bu ((shiftBlocks c1 B).drop (i + 1)) = (B.drop (i +
        1)).flatten.map (· + c1) := by(unfold shiftBlocks; rw [← Bs]; ex c2 _)
      ex ⟨fun hs => h1 (c3 [a', b'] _ by(simpa [c4] using hs)), fun hs => h2 (c3 [b', a'] _ by(simpa [c5] using hs))⟩,
    fun x => by rw [c2 B]; generalize (Bu B) = L; induction L with
    | nil => simp
    | cons y ys ih => so [BT, List.count_cons, beq_iff_eq]; bc h : y = x; { sb h; sp [ih] }; { sp [h, ih] },
    fun x hx => by(rw [c2 B] at hx; rc Bj hx with ⟨y, hy, rfl⟩; ex ⟨CE c1 y, by(rwa [B6])⟩)⟩
private theorem v8_f2 : ∀ (l : List ℕ) i j (hij : i < j) (hj : j < l.length), ([l[i]'(Nat.lt_trans hij hj), l[j]'hj] :
 List ℕ).Sublist l
 | [], _, _, _, hj => by(simp at hj) | _ :: _, _, 0, hij, _ => by(simp at hij)
 | x :: xs, 0, _ + 1, _, hj => AQ x (zss.mpr (zgm (Cw hj)))
 | x :: xs, i + 1, j + 1, hij, hj => DF x (v8_f2 xs i j (Cw hij) (Cw hj))
private theorem v8 {β : List ℕ} {c1 : LL ℕ} (hβ_nd : β.Nodup) (hβ_le : β.length ≤ (firstAppearOrder (Bu c1)).length) :
 C5 (substBlock β c1) = C5 c1 ∧ (Br c1 → Br (substBlock β c1)) ∧ (∀ b ∈ substBlock β c1, ∃ c ∈ c1, C5 b ≤ c.length) ∧
 (β.length = C5 (firstAppearOrder (Bu c1)) → ∀ i (hi : i < C5 c1), ((substBlock β c1)[i]'by(sp [substBlock,
 hi])).length = C5 c1[i]) ∧ (∀ a, a ∈ (Bu (substBlock β c1)) ↔ a ∈ β) ∧ (∀ μ, (∀ x ∈ (Bu c1), c1.flatten.count x = μ) →
 ∀ a ∈ β, (substBlock β c1).flatten.count a = μ) ∧ (∀ r, CA r (Bu c1) → CA r (Bu (substBlock β c1))) ∧ (∀ a b, a ≠ b →
 ([a, b] : List ℕ).Sublist β → ∃ u v : List ℕ, Bu (substBlock β c1) = u ++ a :: v ∧ b ∉ u) := by
 let c2 := firstAppearOrder (Bu c1); let fmp : ℕ → Option ℕ := fun x => β[c2.idxOf x]?; ob ⟨c7, c8⟩ := s7 (Bu c1);
  hv d5 : Bu (substBlock β c1) = c1.flatten.filterMap fmp := by(hv ha : ∀ L : LL ℕ, Bu (L.map fun b => b.filterMap fmp)
  = L.flatten.filterMap fmp
  := fun L => by(induction L with | nil => rfl | cons _ _ ih => so [BT, A4, List.filterMap_append, ih]); ex ha c1);
 hv c4 : ∀ {x y a : ℕ}, x ∈ c2 → y ∈ c2 → fmp x = some a → fmp y = some a → x = y := fun {x y _} hx hy hxa hya =>
  by(hv hi : c2.idxOf x = c2.idxOf y := (A9 hβ_nd).mp ((List.getElem?_eq_some_iff.mp hxa).2.trans
  (List.getElem?_eq_some_iff.mp hya).2.symm); rw [← BA (AD hx), ← BA (AD hy)]; sp [hi]); hv d0 : ∀ {a : ℕ} (ha : a ∈
  β), fmp (c2[β.idxOf a]'(BE (AD ha) hβ_le)) = some a := fun ha => by(hv c6 := AD ha; ds [fmp]; rw
  [List.Nodup.idxOf_getElem c7 _ (BE c6 hβ_le), List.getElem?_eq_getElem c6, BA c6]);
  hv c9 : ∀ a, a ∈ (Bu (substBlock β c1)) ↔ a ∈ β := fun a => by(rw [d5, List.mem_filterMap]; ex ⟨fun ⟨_, _, h⟩ =>
   let ⟨c6, he⟩ := List.getElem?_eq_some_iff.mp h; he ▸ zgm c6, fun ha =>
  ⟨c2[β.idxOf a]'(BE (AD ha) hβ_le), (c8 _).mp (zgm _), d0 ha⟩⟩); rf ⟨Bm _, ?_, fun b hb => by(rc Bj hb with ⟨c, hc,
  rfl⟩; ex ⟨c, hc, List.length_filterMap_le _ c⟩), ?_, c9, ?_, ?_, ?_⟩
 · it d3 b hb; rc Bj hb with ⟨c, hc, rfl⟩; hv d6 : ∀ x ∈ c, x ∈ c2 := fun x hx => (c8 x).mpr (Af ⟨c, hc, hx⟩);
    hv e3 := d3 c hc; change (c.filterMap fmp).Nodup; clear d3 hc hb
   induction c with | nil => ex List.nodup_nil | cons x xs ih =>
    rc List.nodup_cons.mp e3 with ⟨e9, d4⟩; so [Aw]
    cases ho : fmp x with | none => ex ih (fun y hy => d6 y (Ae x hy)) d4 | some a => E(rf List.nodup_cons.mpr ⟨fun ha
     => ?_, ih (fun y hy => d6 y (Ae x hy)) d4⟩; rc List.mem_filterMap.mp ha with ⟨y, hy, hya⟩; ex e9 ((c4 (d6 x B7) (d6
     y (Ae x hy)) ho hya) ▸ hy))
 · it g2 i hi; so [substBlock, Ba]; change (C5 (c1[i].filterMap fmp)) = C5 c1[i]; hv d8 : ∀ x
    ∈ c1[i], ∃ a, fmp x = some a := fun x hx => by(hv c6 : c2.idxOf x < β.length := by(rw [g2]; ex AD ((c8 x).mpr (Af
     ⟨c1[i], zgm hi, hx⟩))); ex ⟨β[c2.idxOf x], List.getElem?_eq_getElem c6⟩)
   generalize c1[i] = c at d8 ⊢; induction c with | nil => rfl | cons x xs ih => E(ob ⟨a, ha⟩ := d8 x B7; so [Aw, ha,
    BX]; ex Ay (· + 1) (ih fun y hy => d8 y (Ae x hy)))
 · intro μ hμ a ha; hv c6 := AD ha; hv d1 := BE c6 hβ_le; let x₀ := c2[β.idxOf a]; have hx₀ := d0 ha; rw [d5, ← hμ x₀
    ((c8 x₀).mp (zgm d1))]
   hv e2 : ∀ L : List ℕ, (∀ x ∈ L, x ∈ c2) → (L.filterMap fmp).count a = L.count x₀ := fun L => by
    induction L with | nil => intros; rfl | cons y ys ih =>
     it hL; hv ih' := ih fun z hz => hL z (Ae y hz); so [Aw, List.count_cons, beq_iff_eq]
     cases ho : fmp y with
     | none => have : y ≠ x₀ := fun e => by(rw [e, hx₀] at ho; cases ho); sp [this, ih']
     | some b => bc e4 : b = a; E(sb e4; hv e7 := c4 (hL y B7) (zgm d1) ho hx₀; sp [e7, ih']; rfl); E(have : y ≠ x₀ :=
      fun e => by(rw [e, hx₀] at ho; ex e4 (DY ho.symm)); sp [e4, this, ih'])
   ex e2 (Bu c1) fun x hx => (c8 x).mpr hx
 · it r e5 a b d2 hs; hv ha := (c9 a).mp (hs.subset by(spA)); hv hb := (c9 b).mp (hs.subset by(spA));
    hv c5 := AD ha; hv c3 := AD hb; let xa := c2[β.idxOf a]'(BE c5 hβ_le); let xb := c2[β.idxOf b]'(BE c3 hβ_le); hv e0
     : xa ≠ xb := fun he => d2 by(rw [← BA c5, ← BA c3]; sp [(A9 c7).mp he])
   hv hp : ∀ (u L : List ℕ), (∀ y ∈ L, y ∈ c2) → (∀ z ∈ u, z = a ∨ z = b) → u.Sublist (L.filterMap fmp) → (u.map fun
    z => if z = a then xa else xb).Sublist L := by
    it u L hL hu hs'; induction L generalizing u with
    | nil => E(so [List.filterMap_nil, List.sublist_nil] at hs'; sb hs'; ex BK [])
    | cons y ys ih => E(hv d7 : ∀ z ∈ ys, z ∈ c2 := fun z hz => hL z (Ae y hz); so [Aw] at hs'; cases ho : fmp y with
     | none => E(so [ho] at hs'; ex (ih u d7 hu hs').trans (AR y ys))
     | some c =>
      so [ho] at hs'; cases hs' with | cons _ h' => ex (ih u d7 hu h').trans (AR y ys) | cons_cons _ h' => E(rename_i
       u'; hv hy : (if c = a then xa else xb) = y := by(rc hu c B7 with rfl | rfl; E(so [↓reduceIte]; ex c4 (zgm _) (hL
       y B7) (d0 ha) ho); E(sor [d2.symm]; ex c4 (zgm _) (hL y B7) (d0 hb) ho)); rw [BT, hy]; ex AQ y (ih u' d7 (fun z
        hz => hu z (Ae c hz)) h')))
   rw [d5] at hs; hv d9 := hp (aw a b (r + 2)) (Bu c1) (fun y hy => (c8 y).mpr hy) (fun _ hz => mem_altWord hz) hs;
    rw [altWord_map] at d9; sor [d2.symm] at d9; ex e5 xa xb e0 d9
 · intro a b d2 hsβ; hv ha : a ∈ β := hsβ.subset B7; hv hb : b ∈ β := hsβ.subset (Ae a B7); hv c5 := AD ha; hv c3 := AD
    hb
   hv e1 : β.idxOf a < β.idxOf b := by
    hv ho : ∀ l : List ℕ, l.Nodup → ([a, b] : List ℕ).Sublist l → l.idxOf a < l.idxOf b := fun l => by
     induction l with | nil => intro _ hs; simp at hs | cons x xs ih =>
      it g1 hs; rc List.nodup_cons.mp g1 with ⟨hx, d4⟩; bc hxa : x = a; E(sb hxa; smu (by(sp [d2]): 0 < (x :: xs).idxOf
       b))
      · hv hs' : ([a, b] : List ℕ).Sublist xs := by cases hs with | cons _ h' => ex h' | cons_cons _ _ => eK rfl hxa
        hv f1 : x ≠ b := fun e => hx (e ▸ hs'.subset (Ae a B7)); sor [List.idxOf_cons, beq_iff_eq, hxa, f1]; ex Cv (ih
         d4 hs')
    ex ho β hβ_nd hsβ
   let xa := c2[β.idxOf a]'(BE c5 hβ_le); let xb := c2[β.idxOf b]'(BE c3 hβ_le); hv e0 : xa ≠ xb := fun he => Ck ((A9
    c7).mp he) (DM e1); ob ⟨u, v, hM, h0⟩ := u3 e0 (Bu c1) [] (v8_f2 c2 _ _ e1 (BE c3 hβ_le)); rw [d5, hM,
    List.filterMap_append, Aw, d0 ha]; rf ⟨u.filterMap fmp, v.filterMap fmp, rfl, fun hm => ?_⟩;
    rc List.mem_filterMap.mp hm with ⟨y, e6, e8⟩; ex h0 by(dsimp only [xb]; rw [← c4 ((c8 y).mpr (hM ▸ zmal _ e6)) (zgm
     (BE c3 hβ_le)) e8 (d0 hb)]; ex e6)
private theorem k4 {a b : α} (c4 : a ≠ b) : ∀ (M B : LL α) (hlen : C5 M = C5 B), (∀ i (hi : i < C5 M), ∀ x ∈ M[i], x ∈
 B[i]'(hlen ▸ hi)) → (∀ i (hi : i < C5 B), ¬ (a ∈ B[i] ∧ b ∈ B[i])) → ∀ (n : ℕ) (u v : α), (u = a ∧ v = b ∨ u = b ∧ v =
 a) → (aw u v n).Sublist (Bu M) → (aw u v n).Sublist (Bu B)
 | [], [], _, _, _, _, _, _, _, hs => by(smu hs)
 | m :: ms, c :: cs, hl, hse, hnb, n, u, v, huv, hs => by
  so [A4] at hs ⊢; rc A8 hs with ⟨w1, w2, hw, c2, c3⟩; hv hl' : ms.length = cs.length := by(smu hl); hv hm : ∀ x ∈ m,
   x ∈ c := hse 0 (CC _)
  cases w1 with
  | nil => E(so [Bl] at hw; ex (k4 c4 ms cs hl' (fun i hi => hse (i + 1) by(smu hi)) (fun i hi => hnb (i + 1) by(smu
  hi)) n u v huv (hw ▸ c3)).trans (zsar c (Bu cs)))
  | cons _ xs => E(cases xs with
   | nil =>
    cases n with | zero => spA at hw | succ n' => E(so [altWord, DU] at hw; rc Bg hw with ⟨rfl, c1⟩; ex zsa (zss.mpr (hm
     u (c2.subset B7))) (k4 c4 ms cs hl' (fun i hi => hse (i + 1) by(smu hi)) (fun i hi => hnb (i + 1) by(smu hi)) n' v
      u (huv.elim (fun h => Ai ⟨h.2, h.1⟩) (fun h => Ah ⟨h.2, h.1⟩)) (c1 ▸ c3)))
   | cons _ _ =>
    cases n with | zero => spA at hw | succ n1 => cases n1 with | zero => spA at hw | succ n' =>
     so [altWord, BU] at hw; rc Bg hw with ⟨rfl, hw'⟩; rc Bg hw' with ⟨rfl, _⟩; hv hu := hm u (c2.subset B7); hv hv :=
      hm v (c2.subset (Ae _ B7)); rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; { eK ⟨hu, hv⟩ (hnb 0 (CC _)) };
     { eK ⟨hv, hu⟩ (hnb 0 (CC _)) })
private theorem q5 {s : ℕ} {c1 : LL ℕ} (f : ℕ → List ℕ → LL ℕ) (d6 : CA s (Bu c1)) (d3 : NoBaBracketBa c1) (d2 : ∀ (q :
 ℕ) (hq : q < C5 c1), ∀ x ∈ (Bu (f q c1[q])), x ∈ c1[q]) (c5 : ∀ (q : ℕ) (hq : q < C5 c1) (a b : ℕ), a ≠ b → ([a, b] :
 List ℕ).Sublist c1[q] → ∀ (c3 c2 : List ℕ), ¬ ([a, b] : List ℕ).Sublist c3 → ¬ ([b, a] : List ℕ).Sublist c2 → (a ∉ (Bu
 (c1.take q)) → a ∉ c3) → (b ∉ (Bu (c1.take q)) → b ∉ c3) → (a ∉ (Bu (c1.drop (q + 1))) → a ∉ c2) → (b ∉ (Bu (c1.drop
 (q + 1))) → b ∉ c2) → ¬ (aw a b (s + 2)).Sublist (c3 ++ Bu (f q c1[q]) ++ c2) ∧ ¬ (aw b a (s + 2)).Sublist (c3 ++ Bu
 (f q c1[q]) ++ c2)) : CA s (Bu ((Bt (C5 c1)).flatMap fun q => f q.1 c1[q.1])) := by(let M : LL ℕ := (Bt (C5
 c1)).map fun q => Bu (f q.1 c1[q.1]); hv d5 : (Bu ((Bt (C5 c1)).flatMap fun q => f q.1 c1[q.1])) = (Bu M) := by(rw
  [BB, List.flatMap_def]); hv d4 : C5 M = C5 c1 := by(sp [M]); hv e3 : ∀ q (hq : q < (C5 c1)), M[q]'(d4.symm ▸ hq) = Bu
  (f q c1[q]) := fun _ _ => by(sp [M]); hv c8 : ∀ q (hq : q < C5 M), ∀ x ∈ M[q], x ∈ c1[q]'(d4 ▸ hq) := fun q hq x
  hx => by(rw [e3 q (d4 ▸ hq)] at hx; ex d2 q (d4 ▸ hq) x hx); rw [d5]; it a b c4 hs; bc d9 : ∃ (q : ℕ) (hq : q < C5
  c1),
 a ∈ c1[q] ∧ b ∈ c1[q]; E(rc d9 with ⟨q, hq, e2, e1⟩; hv d7 : ∀ r (hr : r < C5 c1), r ≠ q → ¬ (a ∈ c1[r] ∧ b ∈ c1[r]) :=
 fun r hr hne ⟨ha, hb⟩ => hne (s6 d3 hr hq c4 ha hb e2 e1); hv hqM : q < C5 M := d4.symm ▸ hq; hv e4 : Bu M = (M.take
  q).flatten ++ M[q]'hqM ++ Bu (M.drop (q + 1)) := by(hv h1 : M = M.take q ++ (M[q]'hqM :: M.drop (q + 1)) := by(rw [←
  AF hqM]; ex (AY q M).symm); hv h2 := Ay Bu h1; so [Az, A4] at h2; simpa [A5] using h2); hv d8 : ∀ x y, (x = a ∧ y = b
  ∨ x = b ∧ y = a) → ([x, y] : List ℕ).Sublist (Bu (M.take q)) → ([x, y] : List ℕ).Sublist (Bu (c1.take q)) := fun x y
  hxy h => by(simpa [altWord] using k4 c4 (M.take q) (c1.take q) by(rw [BV, BV, d4]) (fun i hi z hz => by(rw [BV]
  at hi; hv hiq := (D4 hi).1; hv hiM := Nat.lt_trans hiq hqM; rw [lgt] at hz ⊢; ex c8 i hiM z hz)) (fun i hi => by(rw
  [BV] at hi; hv hiq := (D4 hi).1; hv hic := (D4 hi).2; rw [lgt]; ex d7 i hic (DM hiq))) 2 x y hxy by(simpa [altWord]
  using h)); hv e0 : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) → ([x, y] : List ℕ).Sublist (Bu (M.drop (q + 1))) → ([x, y]
  : List ℕ).Sublist (Bu (c1.drop (q + 1))) := fun x y hxy h => by(simpa [altWord] using k4 c4 (M.drop (q + 1)) (c1.drop
  (q + 1)) by(rw [BY, BY, d4]) (fun i hi z hz => by(rw [BY] at hi; hv hiM : q + 1 + i < C5 M := CD i (q + 1) ▸ DE hi;
  rw [lgd] at hz ⊢; ex c8 (q + 1 + i) hiM z hz)) (fun i hi => by(rw [BY] at hi; hv hic : q + 1 + i < C5 c1 := CD i (q +
  1) ▸ DE hi; rw [lgd]; ex d7 (q + 1 + i) hic (CW (BE (Ct q) (CG _ _))))) 2 x y hxy by(simpa [altWord] using h)); hv c9
  : ∀ z,
 z ∈ (Bu (M.take q)) → z ∈ (c1.take q).flatten := fun z hz => by(rc A6 hz with ⟨_, hc, d1⟩; rc AK hc with ⟨i, hi, rfl⟩;
 rw [BV] at hi; hv hiM := BE hi (Nat.min_le_right _ _); ex Af ⟨_, (lgt : (c1.take q)[i]'(by(rw [BV, ← d4]; ex hi)) = _)
  ▸ zgm _, c8 i hiM z by(simpa [lgt] using d1)⟩); hv d0 : ∀ z, z ∈ (M.drop (q + 1)).flatten → z ∈ (Bu (c1.drop (q +
 1))) := fun z hz => by(rc A6 hz with ⟨_, hc, d1⟩; rc AK hc with ⟨i, hi, rfl⟩; rw [BY] at hi; hv hiM : q + 1 + i <
 C5 M := CD i (q + 1) ▸ DE hi; ex Af ⟨_, (lgd : (c1.drop (q + 1))[i]'(by(rw [BY, ← d4]; ex hi)) = _) ▸ zgm _, c8 (q +
 1 + i) hiM z by(simpa [lgd] using d1)⟩); rw [e4, e3 q hq] at hs; rc m8 c4 e2 e1 with c7 | c6; E(ob ⟨h1, h2⟩ := d3 q hq
 a b c4 c7; ex (c5 q hq a b c4 c7 _ _ (fun h => h1 (d8 a b (Ah ⟨rfl, rfl⟩) h)) (fun h => h2 (e0 b a (Ai ⟨rfl, rfl⟩) h))
  (fun h hm => h (c9 a hm)) (fun h hm => h (c9 b hm)) (fun h hm => h (d0 a hm)) (fun h hm => h (d0 b hm))).1 hs);
  E(ob ⟨h1, h2⟩ := d3 q hq b a c4.symm c6; ex (c5 q hq b a c4.symm c6 _ _ (fun h => h1 (d8 b a (Ai ⟨rfl, rfl⟩) h)) (fun
  h => h2 (e0 a b (Ah ⟨rfl, rfl⟩) h)) (fun h hm => h (c9 b hm)) (fun h hm => h (c9 a hm)) (fun h hm => h (d0 b hm))
  (fun h hm => h (d0 a hm))).2 hs)); ex d6 a b c4 (k4 c4 M c1 d4 c8 (fun q hq h => d9 ⟨q, hq, h⟩) (s + 2) a b (Ah ⟨rfl,
  rfl⟩) hs))
private theorem t5 {c1 c2 : ℕ} {c4 c3 : LL ℕ} (d2 : ∀ x ∈ (Bu c4), x < c1) (d9 : ∀ y ∈ (Bu c3), y < c2) :
 let c5 : Fin (C5 c4) → LL ℕ := fun q => y9 c4[q.1] (shiftBlocks (c1 + q.1 * c2) c3)
 (∀ q, C5 (c5 q) = C5 c3) ∧ (∀ q r (hr : r < C5 c3), (c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr) =
 match c4[q.1][r]? with
        | some x => c3[r].map (· + (c1 + q.1 * c2)) ++ [x] | none => c3[r].map (· + (c1 + q.1 * c2))) ∧
 (C5 (shuffleBlocks c1 c2 c4 c3)) = C5 c4 * C5 c3 ∧ (∀ q z, z ∈ (Bu (c5 q)) → (z < c1 ∧ z ∈ c4[q.1]) ∨ (c1 + q.1 * c2 ≤
  z ∧ z < c1 + (q.1 + 1) * c2)) ∧ (∀ (k : ℕ), k ≤ C5 c4 → (((Bt (C5 c4)).take k).map c5).flatten.length = k * C5 c3) ∧
  (∀ q r (hr : r < C5 c3), ((c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr)).filter (fun z => decide (c1 ≤ z)) =
  c3[r].map (· + (c1 + q.1 * c2))) ∧
 (∀ q z, c1 + q.1 * c2 ≤ z → z < c1 + (q.1 + 1) * c2 → ∀ q' : Fin (C5 c4), q' ≠ q → z ∉ (Bu (c5 q'))) := by
 it c5; hv c8 : ∀ q : Fin (C5 c4), C5 (c5 q) = C5 c3 := fun _ => by(sp [c5, y9, shiftBlocks])
 hv d4 : ∀ q r (hr : r < C5 c3), (c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr) = match c4[q.1][r]? with
  | some x => c3[r].map (· + (c1 + q.1 * c2)) ++ [x] | none => c3[r].map (· + (c1 + q.1 * c2)) := fun _ _
  _ => by(sp [c5, y9, shiftBlocks])
 hv d6 : C5 (shuffleBlocks c1 c2 c4 c3) = C5 c4 * C5 c3 := by(rw [shuffleBlocks, B5]; rw [show ((Bt (C5 c4)).map fun
  q => C5 (c5 q)) = Be (C5 c4) (C5 c3) from Bc (bS) fun _ _ _ => by(sp [c8]), r3]); hv d3 : ∀ q z, z ∈ (Bu (c5 q)) → (z
  < c1 ∧ z ∈ c4[q.1]) ∨ (c1 + q.1 * c2 ≤ z ∧ z < c1 + (q.1 + 1) * c2) := fun q z hz
  => by
  rc A6 hz with ⟨_, hb, c7⟩; rc Bj hb with ⟨r, _, rfl⟩; hv hr : r.val < C5 c3 := by(simpa [shiftBlocks] using r.isLt);
  hv d1 : ∀ y ∈ (shiftBlocks (c1 + q.1 * c2) c3)[r.val]'r.isLt, c1 + q.1 * c2 ≤ y ∧ y < c1 + (q.1 + 1) * c2 := fun y
   hy => by(so
   [shiftBlocks, Ba, List.mem_map] at hy; rc hy with ⟨w, hw, rfl⟩; hv hw2 := d9 w (Af ⟨c3[r.val]'hr, zgm hr, hw⟩);
   hv hmul : (q.1 + 1) * c2 = q.1 * c2 + c2 := by(rw [nam, nom]); ex ⟨CE _ _, by(rw [hmul, CD w, ← CF]; ex CR hw2 (c1 +
    q.1 * c2))⟩)
  cases ho : c4[q.1][r.val]? with | none => E(so [ho] at c7; ex Ai (d1 z c7)) | some x => E(so [ho] at c7; rc B8 c7 with
  h1 | h2; ex Ai (d1 z h1); E(rw [AX h2]; hv d0 := Aa ho; ex Ah ⟨d2 x (Af ⟨c4[q.1], zgm q.isLt, d0⟩), d0⟩))
 hv d5 : ∀ (k : ℕ), k ≤ C5 c4 → (((Bt (C5 c4)).take k).map c5).flatten.length = k * C5 c3 := fun k hk => by(rw [Ar,
  A0]; rw [show (((Bt (C5 c4)).take k).map (C5 ∘ c5)) = Be k (C5 c3) from Bc by(sp [Nat.min_eq_left hk]) fun _ _ _ =>
  by(sp [c8]), r3]); hv d8 : ∀ q r (hr : r < C5 c3), ((c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr)).filter (fun z =>
  decide (c1 ≤ z)) =
  c3[r].map (· + (c1 + q.1 * c2)) := fun q r hr => by
  rw [d4 q r hr]; hv c9 : ∀ y ∈ c3[r].map (· + (c1 + q.1 * c2)), c1 ≤ y := fun y hy => by(rc Bj hy with ⟨w, _, rfl⟩;
   ex zlt (CG c1 _) (CE _ w)); hv c6 := List.filter_eq_self.mpr fun y hy => BZ (c9 y hy)
  cases ho : c4[q.1][r]? with | none => ex c6 | some x => E(hv hxl := d2 x (Af ⟨c4[q.1], zgm q.isLt, Aa ho⟩); sor
  [List.filter_append, c6, BQ, BN, CK hxl, List.filter_nil, Bk])
 hv d7 : ∀ q z, c1 + q.1 * c2 ≤ z → z < c1 + (q.1 + 1) * c2 → ∀ q' : Fin (C5 c4), q' ≠ q → z ∉ (c5 q').flatten := fun q
  z h1 h2 q' hne hm => by(rc d3 q' z hm with ⟨h3, _⟩ | ⟨h3, h4⟩; { ex Cj (zlt (CG c1 _) h1) h3 }; E(rc
  Nat.lt_or_gt_of_ne (BS hne) with hlt | hgt; ex Cj (zlt (zal (zmr c2 hlt) c1) h1) h4; ex Cj (zlt (zal (zmr c2 hgt) c1)
  h3) h2)); ex ⟨c8, d4, d6, d3, d5, d8, d7⟩
private theorem c0 {c1 c3 : ℕ} {c4 c2 : LL ℕ} (e2 : Br c4) (e7 : ∀ x ∈ (Bu c4), x < c1) (e4 : NoBaBracketBa c2) (h5 : ∀
 y ∈ (Bu c2), y < c3) : NoBaBracketBa (shuffleBlocks c1 c3 c4 c2) := by
 let d3 := shuffleBlocks c1 c3 c4 c2;
 let c6 : Fin (C5 c4) → LL ℕ := fun q => y9 c4[q.1] (shiftBlocks (c1 + q.1 * c3) c2); ob ⟨d0, h3, e9, _, h9, g2,
  g1⟩ := t5 e7 h5; it c7 d2 a b k1 c5; hv hbp : 1 ≤ C5 c2 := by(rw [e9] at d2; rc Nat.eq_zero_or_pos (C5 c2)
  with h0 | hpos; { rw [h0, Nat.mul_zero] at d2; eK d2 (Cb _) }; ex hpos);
 let q : Fin (C5 c4) := ⟨c7 / (C5 c2), Nat.div_lt_of_lt_mul by(rw [e9, BP] at d2; ex d2)⟩; let r : ℕ := c7 % (C5 c2);
  hv hr : r < (C5 c2) := Nat.mod_lt c7 hbp; hv hiq : c7 = q.1 * C5 c2 + r := by(have := D0 c7 (C5 c2); dsimp [q, r]; rw
  [BP] at this; ex this.symm); hv e1 : d3 = Bu (((Bt (C5 c4)).take q.1).map c6) ++ c6 q ++ (((Bt (C5 c4)).drop (q.1 +
  1)).map c6).flatten := by(rw [show d3 = Bu ((Bt (C5 c4)).map c6) from by(ds [d3, shuffleBlocks]; rw
  [List.flatMap_def])]; (conv_lhs => rw [r9 (C5 c4) q]); sp [DJ, Az, A5]); hv d1 := h9 q.1 (Nat.le_of_lt q.isLt);
  hv hlt_end : c7 < q.1 * C5 c2 + C5 c2 := hiq ▸ CR hr _; hv hle_st : q.1 * C5 c2 ≤ c7 := hiq ▸ CG _ _; hv hsub_r : c7
  - q.1 * C5 c2 = r := by(rw [hiq, DC]); hv hsub_0 : c7 - (q.1 * C5 c2 + C5 c2) = 0 := Nat.sub_eq_zero_of_le
  hlt_end.le; hv hsub_r1 : c7 + 1 - q.1 * C5 c2 = r + 1 := by(rw [hiq, CF, DC]); hv hsub_01 : c7 + 1 - (q.1 * C5 c2 +
  C5 c2) = 0 := Nat.sub_eq_zero_of_le (hiq ▸ CF _ r 1 ▸ zal hr _); hv j3 : d3[c7] = (c6 q)[r]'by(rw [d0 q]; ex
  hr) := by((conv_lhs => simp only [e1]); rw [List.getElem_append_left by(rw [B9, d1, d0 q]; ex hlt_end),
  List.getElem_append_right by(rw [d1]; ex hle_st)]; cg1; rw [d1]; ex hsub_r); hv e8 : d3.take c7 = (((Bt (C5 c4)).take
  q.1).map c6).flatten ++ (c6 q).take r := by(rw [e1, List.take_append, List.take_append, d1, AM by(rw [d1]; ex
  hle_st), hsub_r, B9, d1, d0 q, hsub_0]; simp);
  hv f1 : d3.drop (c7 + 1) = (c6 q).drop (r + 1) ++ Bu (((Bt (C5 c4)).drop (q.1 + 1)).map c6) := by(rw [e1, DN, DN, d1,
   DL by(rw [d1]; ex zlt hle_st (CL c7)), Bl, hsub_r1, B9, d1, d0 q, hsub_01]; simp); rw [j3, h3 q r hr] at c5;
 hv e3 : ∀ y ∈ c2[r].map (· + (c1 + q.1 * c3)), c1 + q.1 * c3 ≤ y ∧ y < c1 + (q.1 + 1) * c3 := fun y hy => by(rc Bj hy
  with ⟨w, hw, rfl⟩; hv hw2 := h5 w (Af ⟨c2[r], zgm hr, hw⟩); hv hmul : (q.1 + 1) * c3 = q.1 * c3 + c3 := by(rw [nam,
  nom]); ex ⟨CE _ _, by(rw [hmul, CD w, ← CF]; ex CR hw2 _)⟩)
 hv d8 : c1 + q.1 * c3 ≤ a ∧ a < c1 + (q.1 + 1) * c3 := by
  cases ho : c4[q.1][r]? with
  | none => E(rw [ho] at c5; ex e3 a (c5.subset B7))
  | some x => E(rw [ho] at c5; rc A8 c5 with ⟨u1, _, hu, c9, c8⟩; cases u1 with
   | nil => E(have := c8.length_le; rw [Bl] at hu; rw [← hu] at this; simp at this)
   | cons z _ => E(rw [BU] at hu; ex e3 a (c9.subset ((Bg hu.symm).1 ▸ B7))))
 hv hdq : ∀ (L : List (Fin (C5 c4))), (∀ q' ∈ L, q'.val ≠ q.1) → ∀ z, c1 + q.1 * c3 ≤ z → z < c1 + (q.1 + 1) * c3 →
  z ∉ (Bu (Bu (L.map c6))) := fun L hne z h1 h2 h => by(rc A6 h with ⟨e6, hb, d9⟩; rc A6 hb with ⟨c, hc, e5⟩; rc Bj hc
  with ⟨q', hq', rfl⟩; ex g1 q z h1 h2 q' (fun e => hne q' hq' (Ay Fin.val e)) (Af ⟨e6, e5, d9⟩)); hv h7 := hdq ((Bt (C5
  c4)).take q.1) (fun q' hq' => by(rc AK hq' with ⟨i, hi, rfl⟩; rw [BV, Ab] at hi; rw [lgt, DG, DW]; ex DM (D4 hi).1)) a
  d8.1 d8.2; hv hf2 : ∀ z, c1 + q.1 * c3 ≤ z → z < c1 + (q.1 + 1) * c3 → z ∉ (((Bt (C5 c4)).drop (q.1 + 1)).map
  c6).flatten.flatten := hdq ((Bt (C5 c4)).drop (q.1 + 1)) (fun q' hq' => by(rc AK hq' with ⟨i, hi, rfl⟩; rw [lgd, DG,
  DW]; ex CW (BE (Ct q.1) (CG _ _)))); hv h6 := hf2 a d8.1 d8.2; hv hsp1 : ∀ {L₁ L₂ : List ℕ} {x y : ℕ}, [x, y].Sublist
  (L₁ ++ L₂) → x ∉ L₁ → ¬ [x, y].Sublist L₂ → False := fun hs hx h2 => by(rc A8 hs with ⟨u1, _, hu, c9, c8⟩;
  cases u1 with | nil => E(rw [Bl] at hu; ex h2 (hu ▸ c8)) | cons _ _ => E(rw [BU] at hu; ex hx (c9.subset ((Bg
  hu.symm).1 ▸ B7)))); bc hbs : b < c1
 · hv hlow : ∀ {L : List ℕ} {z}, z ∈ L.map (· + (c1 + q.1 * c3)) → z < c1 → False := fun hm hz => by(rc Bj hm with ⟨w,
    _, rfl⟩; ex Cj (zlt (CG c1 _) (CE _ w)) hz)
   hv d6 : ∀ (r' : ℕ) (hr' : r' < C5 c2), r' ≠ r → b ∉ (c6 q)[r']'by(rw [d0 q]; ex hr') := fun r' hr' hne hb => by
    rw [h3 q r' hr'] at hb; cases ho' : c4[q.1][r']? with
    | none => rw [ho'] at hb; ex hlow hb hbs
    | some y =>
     rw [ho'] at hb; rc B8 hb with h1 | h2; { ex hlow h1 hbs }
     · hv j6 := AX h2; cases ho : c4[q.1][r]? with
       | none => rw [ho] at c5; ex hlow (c5.subset (bS : b ∈ [a, b])) hbs
       | some x =>
        rw [ho] at c5; hv h8 : y = x := by(rw [← j6]; rc B8 (c5.subset (bS : b ∈ [a, b])) with h1' | h2';
         { eK (hlow h1' hbs) False.elim }; { ex AX h2' }); hv heq := (A9 (e2 _ (zgm
         q.isLt))).mp ((List.getElem?_eq_some_iff.mp ho').2.trans (h8.trans (List.getElem?_eq_some_iff.mp ho).2.symm));
         ex hne heq
   hv j7 : b ∉ (Bu ((c6 q).take r)) := fun h => by(rc A6 h with ⟨_, hb, d7⟩; rc AK hb with ⟨r', hr', rfl⟩; rw [BV,
    d0 q] at hr'; rw [lgt] at d7; ex d6 r' (BE hr' (Nat.min_le_right _ _)) (DM (D4 hr').1) d7); hv j9 : b ∉ (Bu ((c6
    q).drop (r + 1))) := fun h => by(rc A6 h with ⟨_, hb, d7⟩; rc AK hb with ⟨r', hr', rfl⟩; rw [BY, d0 q] at hr';
    rw [lgd] at d7; ex d6 (r + 1 + r') (CD r' (r + 1) ▸ DE hr') (CW (BE (Ct r) (CG _ _))) d7); rw [e8, f1, Az, Az]; cn;
   E(it hs; ex hsp1 (x := a) (y := b) hs h7 fun h => j7 (h.subset (Ae a B7))); E(it hs; ex hsp1 (x := b) (y := a) hs j9
    fun h => h6 (h.subset (Ae b B7)))
 · hv d4 := (u6 (c1 + q.1 * c3) c2).2.2.2.2.2.1 e4
   hv e0 : ([a, b] : List ℕ).Sublist ((shiftBlocks (c1 + q.1 * c3) c2)[r]'by(sp [shiftBlocks]; ex hr)) := by
    cases ho : c4[q.1][r]? with
    | none => E(rw [ho] at c5; simpa [shiftBlocks] using c5)
    | some x => E(rw [ho] at c5; hv hxl := e7 x (Af ⟨c4[q.1], zgm q.isLt, Aa ho⟩); rc A8 c5 with ⟨u1, u2, hu, c9, c8⟩;
     cases u2 with
     | nil => E(rw [Bk] at hu; simpa [shiftBlocks, hu] using c9)
     | cons y _ => E(hv hyx : y = x := by(smu c8.subset B7); hv hyab : y = a ∨ y = b := by(smu (hu ▸ zmar u1 B7 : y ∈
      [a, b])); rw [hyx] at hyab; rc hyab with rfl | rfl; { eK hxl (Cj (zlt (CG c1 _) d8.1)) };
      { eK hxl (Cj (CP hbs)) }))
   ob ⟨j2, j1⟩ := d4 r by(sp [shiftBlocks, hr]) a b k1 e0; hv jc6 : (c6 q).map (List.filter fun z => decide (c1 ≤ z)) =
    shiftBlocks (c1 + q.1 * c3) c2 := Bc (by(rw [Bm, d0 q]; sp [shiftBlocks])) fun i hi _ => by(rw [Bm, d0 q] at hi; rw
    [Ba]; simpa [c6, shiftBlocks] using g2 q i hi); hv j4 : ((c6 q).take r).flatten.filter (fun z => decide (c1 ≤ z)) =
    Bu ((shiftBlocks (c1 + q.1 * c3) c2).take r) := by(rw [← BC, Bi, jc6]);
    hv j5 : ((c6 q).drop (r + 1)).flatten.filter (fun z => decide (c1 ≤ z)) = Bu ((shiftBlocks (c1 + q.1 * c3) c2).drop
     (r + 1)) := by(rw [← BC, Bs, jc6]); hv h4 : c1 + q.1 * c3 ≤ b ∧ b < c1 + (q.1 + 1) * c3 := by(so [shiftBlocks, Ba]
     at e0; ex e3 b (e0.subset (Ae a B7))); hv j8 := hf2 b h4.1 h4.2;
   hv hc1a : c1 ≤ a := zlt (CG c1 _) d8.1; hv hc1b : c1 ≤ b := CP hbs; rw [e8, f1, Az, Az]; cn
   · it hs; ex hsp1 (x := a) (y := b) hs h7 fun h => j2 (by(hv hf := h.filter (fun z => decide (c1 ≤ z)); rw [j4]
      at hf; sp [hc1a, hc1b] at hf; ex hf))
   · it hs; rc A8 hs with ⟨_, u2, hu, c9, c8⟩; cases u2 with
     | nil => E(rw [Bk] at hu; hv hf := (hu ▸ c9).filter (fun z => decide (c1 ≤ z)); rw [j5] at hf; sp [hc1a, hc1b]
      at hf; ex j1 hf)
     | cons z _ => E(have : z = b ∨ z = a := by(smu (hu ▸ zmar _ B7 : z ∈ [b, a])); rc this with rfl | rfl;
      { ex j8 (c8.subset B7) }; { ex h6 (c8.subset B7) })
private theorem m4_hw13 {u v a b : ℕ} {h4 w1 w2 w3 : List ℕ} (huv : u = a ∧ v = b ∨ u = b ∧ v = a) (c7 : [a, b, a, b,
 a, b] = h4 ++ w3) (c9 : h4 = w1 ++ w2) (d2 : v ∉ w1) (d1 : v ∉ w3) : w1.count u + w3.count u ≤ 1 := by(hv hm : ∀ (p q
 r : List ℕ), [u, v, u, v, u, v] = p ++ q ++ r → v ∉ p → v ∉ r → p.count u + r.count u ≤ 1 := fun p q r h hp hr =>
 by(hv hl1
 : p.length ≤ 1 := by(rc p with _ | ⟨_, _ | ⟨_, _⟩⟩; simp; simp; rw [List.cons_append, List.cons_append] at h; eK ((Bg
 (Bg h).2).1 ▸ List.mem_cons_of_mem _ List.mem_cons_self) hp); hv p3 : r = [] := by(rc r with _ | ⟨x, xs⟩; rfl; hv hl :
 ((p ++ q) ++ x :: xs).getLast? = some v := by(rw [← h]; rfl); rw [List.getLast?_append_of_ne_nil (p ++ q)
  (List.cons_ne_nil x xs)] at hl; eK (List.mem_of_getLast? hl) hr); sb p3; simp; ex zlt List.count_le_length hl1);
  rc huv
 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; E(ex hm w1 w2 w3 (by(rw [c9] at c7; ex c7)) d2 d1); E(hv hrev := congrArg List.reverse
 c7; rw [c9, A5, List.reverse_append, List.reverse_append, show ([v, u, v, u, v, u] : List ℕ).reverse = [u, v, u, v, u,
  v] from rfl] at hrev; hv hres := hm w3.reverse w2.reverse w1.reverse hrev (fun h => d1 (List.mem_reverse.mp h)) (fun
  h => d2 (List.mem_reverse.mp h)); rw [List.count_reverse, List.count_reverse, CD] at hres; ex hres))
private theorem m4 {s c2 c3 μ : ℕ} (hs : 4 ≤ s) {c1 c4 : LL ℕ} (d3 : Br c1) (d6 : CA s (Bu c1)) (e4 : ∀ x ∈ (Bu c1), x
 < c2) (d4 : ∀ β ∈ c1, β.length ≤ C5 c4) (d5 : ∀ x < c2, c1.flatten.count x = μ) (f2 : Br c4) (e3 : CA s (Bu c4)) (g1 :
 NoBaBracketBa c4) (j8 : ∀ y ∈ (Bu c4), y < c3) (e2 : ∀ y < c3, c4.flatten.count y = μ) :
 let c6 := shuffleBlocks c2 c3 c1 c4
 (C5 c6) = C5 c1 * C5 c4 ∧ Br c6 ∧ CA s (Bu c6) ∧ NoBaBracketBa c6 ∧ (∀ z ∈ (Bu c6), z < c2 + (C5 c1) * c3) ∧ (∀ z < c2
  + C5 c1 * c3, c6.flatten.count z = μ) ∧ (∀ w, (∀ b ∈ c4, C5 b = w) → (∀ β ∈ c1, β.length = C5 c4) → ∀ b ∈ c6, C5 b =
  w + 1) ∧ (∀ w, (∀ b ∈ c4, C5 b ≤ w) → ∀ b ∈ c6, C5 b ≤ w + 1) := by
 let c6 := shuffleBlocks c2 c3 c1 c4;
 let c5 : Fin (C5 c1) → LL ℕ := fun q => y9 c1[q.1] (shiftBlocks (c2 + q.1 * c3) c4); ob ⟨j6, _, n9, j5, _, p0,
  j3⟩ := t5 e4 j8; hv d0 : c6 = (Bt (C5 c1)).flatMap c5 := rfl
 hv d9 : ∀ q : Fin (C5 c1), (c5 q).flatten.filter (fun z => decide (z < c2)) = c1[q.1] := fun q => by
  hv p2 : (c5 q).flatten.filter (fun z => decide (z < c2)) = ((Bt (C5 c4)).map fun r =>
   match c1[q.1][r.val]? with | some x => [x] | none => []).flatten := by
   ds [c5, y9]; rw [← BC]; cg1; apply Bc by(sp [shiftBlocks]); intro i _ hi2; hv hi : i < C5 c4 := by(simpa using hi2);
   so [Ba, DG, DW]; hv j2 : ((shiftBlocks (c2 + q.1 * c3) c4)[i]'by(sp [shiftBlocks]; ex hi)).filter (fun z => decide
    (z < c2)) =
    [] := by(rw [List.filter_eq_nil_iff]; it z hz; so [shiftBlocks, Ba, List.mem_map] at hz; rc hz with ⟨w, _, rfl⟩;
    simp; ex zlt (CG c2 _) (CE _ w))
   cases ho : c1[q.1][i]? with | none => simpa only [ho] using j2 | some x => E(hv h8 := e4 x (Af ⟨c1[q.1], zgm q.isLt,
    Aa ho⟩); sp [List.filter_append, j2, h8])
  rw [p2]; hv e6 : ∀ (l : List ℕ) (m : ℕ), l.length ≤ m → ((Bt m).map fun r =>
   match l[r.val]? with | some x => [x] | none => []).flatten = l := fun l m hlm => by
   induction m generalizing l with | zero => rw [AC (Cg hlm)]; rfl | succ m ih =>
    cases l with | nil => E(rw [List.finRange_succ]; so [BT, A0, A4]; ex ih [] (Cn _)) | cons x xs => E(rw
     [List.finRange_succ]; so [BT, A0, A4, Fin.val_zero, List.getElem?_cons_zero, DU, Function.comp_def, Fin.val_succ,
      List.getElem?_cons_succ]; ex Ay (x :: ·) (ih xs by(smu hlm)))
  ex e6 c1[q.1] (C5 c4) (d4 _ (zgm q.isLt))
 hv j4 : c6.flatten.filter (fun z => decide (z < c2)) = Bu c1 := by(rw [d0, BB, List.filter_flatMap]; rw [show (Bt (C5
  c1)).flatMap (fun q => (c5 q).flatten.filter fun z => decide (z < c2)) = (Bt (C5 c1)).flatMap fun q => c1[q.1]
  from by(cg1; funext q; ex d9 q), List.flatMap_def, AI]); hv e0 : ∀ q : Fin (C5 c1), (c5 q).flatten.filter (fun z =>
  decide (c2 ≤ z)) = Bu (shiftBlocks (c2 + q.1 * c3) c4) := fun q => by(rw [← BC]; cg1; apply Bc by(rw [Bm, j6 q]; sp
  [shiftBlocks]); intro i hi _; rw [Bm, j6 q] at hi; so [shiftBlocks, Ba]; ex p0 q i hi)
 hv e8 : Br c6 := fun b hb => by
  rc A7 hb with ⟨q, _, e1⟩; rc Bj e1 with ⟨r, _, rfl⟩; hv j1 := (u6 (c2 + q.1 * c3) c4).2.2.2.1 f2 _ (zgm r.isLt)
  cases ho : c1[q.1][r.val]? with | none => ex j1 | some x => E(hv h8 := e4 x (Af ⟨c1[q.1], zgm q.isLt, Aa ho⟩); rf
  List.nodup_append.mpr ⟨j1, List.nodup_singleton x, fun y hy z hz => ?_⟩; rc AX hz with rfl; so [shiftBlocks, Ba,
  List.mem_map] at hy; rc hy with ⟨w, _, rfl⟩; ex CW (BE h8 (zlt (CG c2 _) (CE _ w))))
 hv c8 : ∀ (z : ℕ) (qz : Fin (C5 c1)), ¬ z < c2 → z ∈ (Bu (c5 qz)) → ∀ q : Fin (C5 c1), z ∈ (Bu (c5 q)) → q = qz := fun
  z qz hz hqz q hq => by(hv r1 := (j5 qz z hqz).resolve_left fun h => hz h.1; bn e9; ex j3 qz z r1.1 r1.2 q e9 hq);
  hv d7 : CA s (Bu c6) := fun a b hab hsub => by(hv d8 : ∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → u < c2 → ¬ v < c2 →
  False := fun u v huv hu hv => by(hv j0 : v ∈ (Bu c6) := hsub.subset by(rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> spA);
  rw [d0, BB] at j0; rc A7 j0 with ⟨q₀, _, hvq₀⟩; hv h9 := c8 v q₀ hv hvq₀; hv huc : (c5 q₀).flatten.count u ≤ 1 :=
  by(rw [show (c5 q₀).flatten.count u = ((c5 q₀).flatten.filter fun z => decide (z < c2)).count u from by(rw [BG]; sp
   [hu]), d9 q₀]; ex AB (d3 _ (zgm q₀.isLt)) u); hv n6 : Bu c6 = ((Bt (C5 c1)).take q₀.val |>.flatMap fun q => (c5
   q).flatten) ++ Bu (c5 q₀) ++ ((Bt (C5 c1)).drop (q₀.val + 1) |>.flatMap fun q => Bu (c5 q)) := by(rw [d0, BB];
   (conv_lhs => rw [r9 (C5 c1) q₀]); sp [List.flatMap_append, List.flatMap_cons, A5]); hv nm_disj : ∀ (L : List (Fin (C5
  c1))), (∀ q ∈ L, q.1 ≠ q₀.val) → v ∉ (L.flatMap fun q => Bu (c5 q)) := fun L hne h => by(rc A7 h with ⟨q, hq, hvq⟩;
  ex hne q hq (Ay Fin.val (h9 q hvq))); hv n2 := nm_disj ((Bt (C5 c1)).take q₀.val) fun q hq => by(rc AK hq with ⟨i, hi,
  rfl⟩; rw [BV, Ab] at hi; rw [lgt, DG, DW]; ex DM (D4 hi).1); hv hvq := nm_disj ((Bt (C5 c1)).drop (q₀.val + 1)) fun q
  hq => by(rc AK hq with ⟨i, hi, rfl⟩; rw [lgd, DG, DW]; ex CW (BE (Ct q₀.val) (CG _ _))); hv h6 : (aw a b 6).Sublist
  (Bu c6) := by(rw [show s + 2 = 6 + (s - 4) from by(rw [rf0 6 = 2 + 4, CF, CZ hs, CD])] at hsub; ex (B0 a b 6 (s -
  4)).trans hsub); rw [n6] at h6; rc A8 h6 with ⟨h4, w3, c7, p5, h3⟩; rc A8 p5 with ⟨w1, w2, c9, h1, h2⟩; hv d2 : v ∉ w1
  := fun hm => n2 (h1.subset hm); hv d1 : v ∉ w3 := fun hm => hvq (h3.subset hm); hv g2 : aw a b 6 = [a, b, a, b, a,
   b] := rfl; hv hw13 : w1.count u + w3.count u ≤ 1 := m4_hw13 huv c7 c9 d2 d1; hv hc3 : w1.count u + w2.count u +
  w3.count u = 3 := by(rw [← BM, ← BM, ← c9, ← c7, g2]; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> sp [hab, hab.symm]);
  hv hle3 : w1.count u + w2.count u + w3.count u ≤ 2 := by(rw [Ce]; ex CB hw13 (zlt (h2.count_le u) huc)); eK (hc3 ▸
   hle3) (znle rfl)); bc ha : a < c2 <;> bc hb : b < c2; E(hv hf := hsub.filter (fun z => decide (z < c2)); rw [j4,
   List.filter_eq_self.mpr fun z hz => BZ ((mem_altWord hz).elim (· ▸ ha) (· ▸ hb))] at hf; ex d6 a b hab hf); ex d8 a
   b (Ah ⟨rfl, rfl⟩) ha hb; ex d8 b a (Ai ⟨rfl, rfl⟩) hb ha; E(hv j9 : a ∈ (Bu c6) := hsub.subset by(sp [altWord]);
   hv j7 :
  b ∈ (Bu c6) := hsub.subset by(spA); rw [d0, BB] at j9 j7 hsub; rc A7 j9 with ⟨qa, _, n8⟩; rc A7 j7 with ⟨qb, _, n7⟩;
  hv n3 := unique_slice_altWord_sublist (m := C5 c1) (zlt (zbl : 3 ≤ 4 + 2) (zar hs 2)) (H := fun q => Bu (c5 q))
   (u := a) (v := b) (q_u := qa) (q_v := qb) (c8 a qa ha n8) (c8 b qb hb n7) hsub; hv hf := n3.2.filter (fun z =>
   decide (c2 ≤ z)); rw [e0 qa, List.filter_eq_self.mpr fun z hz => BZ ((mem_altWord hz).elim (fun h => h ▸ CP ha) (fun
   h => h ▸ CP hb))] at hf; ex (u6 (c2 + qa.val * c3) c4).2.2.2.2.1 s e3 a b hab hf)); rf ⟨n9, e8, d7, c0 d3 e4 g1 j8,
   ?_, ?_, ?_,
  ?_⟩; E(it z hz; change z ∈ (Bu c6) at hz; rw [d0, BB] at hz; rc A7 hz with ⟨q, _, k1⟩; rc j5 q z k1 with ⟨h1, _⟩ | ⟨_,
  h2⟩; { ex zlt h1 (CG c2 _) }; { ex BE h2 (zal (zmr c3 q.isLt) c2) }); E(it z hz; bc h5 : z < c2; E(rw [show
  c6.flatten.count z = (c6.flatten.filter fun y => decide (y < c2)).count z from by(rw [BG]; sp [h5]), j4]; ex d5 z
   h5); E(hv hc2z : c2 ≤ z := CP h5; hv hz_sub : z - c2 < C5 c1 * c3 := Ci hc2z (CD c2 _ ▸ hz); hv hNp : 1 ≤ c3 := by(rc
  Nat.eq_zero_or_pos c3 with h0 | hpos; { rw [h0, Nat.mul_zero] at hz_sub; eK hz_sub (Cb _) }; ex hpos);
  let q : Fin (C5 c1) := ⟨(z - c2) / c3, Nat.div_lt_of_lt_mul by(rw [BP]; ex hz_sub)⟩; let y : ℕ := (z - c2) % c3;
   hv n0 : y < c3 := Nat.mod_lt _ hNp; hv k2 : z = y + (c2 + q.1 * c3) := by(hv hdm := D0 (z - c2) c3; ds [q, y]; rw
   [BP, CD] at hdm; rw [Nat.add_left_comm _ c2, hdm, CZ hc2z]); hv h7 : c2 + q.1 * c3 ≤ z ∧ z < c2 + (q.1 + 1) *
   c3 := by(hv hmul : (q.1 + 1) * c3 = q.1 * c3 + c3 := by(rw [nam, nom]); ex ⟨k2 ▸ CD y _ ▸ CG _ _, by(rw [k2, hmul,
   CD y, ← CF]; ex CR n0 _)⟩); hv p1 : (c5 q).flatten.count z = μ := by(rw [show (c5 q).flatten.count z = ((c5
   q).flatten.filter fun w => decide (c2 ≤ w)).count z from by(rw [BG]; sp [hc2z]), e0 q, k2, (u6 (c2 + q.1 * c3)
   c4).2.2.2.2.2.2.1 y]; ex e2 y n0); change c6.flatten.count z = μ; rw [d0, BB, r5]; hv n4 : (Bt (C5 c1)).toFinset =
   fsu := by(ext x; simp); rw [← DK _ (Au _), n4, Ac q (fun q' _ e9 => AS (j3 q z h7.1 h7.2 q' e9)) (fun h => Ck (Bn q)
   h)]; ex p1)); E(it w f1 n5 b hb;
  rc A7 hb with ⟨q, _, e1⟩; rc Bj e1 with ⟨r, _, rfl⟩; hv e5 : r.val < C5 c4 := by(simpa [shiftBlocks] using r.isLt);
  have := n5 _ (zgm q.isLt); rw [List.getElem?_eq_getElem (this.symm ▸ e5)]; sp [shiftBlocks, f1 _ (zgm e5)]); E(it w f1
  b hb; rc A7 hb with ⟨q, _, e1⟩; rc Bj e1 with ⟨r, _, rfl⟩; hv e5 : r.val < C5 c4 := by(simpa [shiftBlocks] using
  r.isLt); have := f1 _ (zgm e5); cases c1[q.1][r.val]? <;> sp [shiftBlocks] <;> (first | ex this | ex zlt this (CL w)))
private theorem b0 [C4 α] : ∀ B : LL α, Br B → C5 (Bu B) ≤ C5 (C6 (Bu B)) + (C5 B - 1) := by
 hv hm : ∀ (u v : List α), IsAdjFree u → C5 u + C5 (C6 v) ≤ C5 (C6 (u ++ v)) + 1 := fun u => by
  induction u with | nil => intros; simp | cons x xs ih => it v ha; cases xs with
   | nil =>
    so [DU, DR]; cases v with
    | nil => sp [compressAdj] | cons y ys =>
  bc h : x = y
  · sb h; sp [compressAdj]; ex CX (CD 1 _)
  · sp [compressAdj, h]; ex zlt (CX (CD 1 _)) (CL _)
   | cons y ys => E(rc DB ha with ⟨c2, hr⟩; have := ih v hr; sor [BU, compressAdj, c2, BX] at this ⊢; rw [CF (C5 ys +
    1), CD 1 (C5 (C6 v)), ← CF]; ex zar this 1)
 it B; induction B with | nil => intro _; sp [compressAdj] | cons b bs ih =>
  it c1; hv hb := IsAdjFree.of_nodup (c1 b B7); cases bs with
  | nil => E(so [A4, List.flatten_nil, Bk, DR, Nat.sub_self, Cr]; rw [compressAdj_eq_self_of_isAdjFree hb])
  | cons c cs => E(hv hih := ih fun d hd => c1 d (Ae b hd); hv hmb := hm b (Bu (c :: cs)) hb; so [A4, B9, BX] at hih ⊢;
  rw [B6] at hih ⊢; hv hmb' : C5 b + C5 (C6 (c ++ Bu cs)) ≤ C5 (C6 (b ++ (c ++ Bu cs))) + 1 := by(simpa [A4]
   using hmb); ex zlt (zal hih _) (zlt (CX (CF _ _ _).symm) (zlt (zar hmb' cs.length) (CX (rfa C5 (C6 (b ++ (c ++ Bu
   cs))) + 1 + cs.length = C5 (C6 (b ++ (c ++ Bu cs))) + (cs.length + 1))))))
private theorem o4 {L : List ℕ} {N : ℕ} (c4 : ∀ x ∈ L, x < N) (hm : ∀ x < N, x ∈ L) : C5 (firstAppearOrder L) =
 N := by(ob ⟨c3, c1⟩ := s7 L; hv c2 : (firstAppearOrder L).toFinset = Finset.range N := by(ext x; so
 [List.mem_toFinset, Finset.mem_range, c1]; ex ⟨c4 x, hm x⟩); rw [← List.toFinset_card_of_nodup c3, c2,
 Finset.card_range])
private theorem r0 {N c : ℕ} {L : List ℕ} (ha : ∀ x ∈ L, x < N) (hc : ∀ x < N, L.count x = c) : C5 L = N * c := by
 hv hs : ∀ l : List ℕ, (∀ x ∈ l, x < N) → l.length = ∑ x ∈ Finset.range N, l.count x := fun l => by
  induction l with | nil => E(intros; simp) | cons a as ih => E(it hl; hv c1 : (∑ x ∈ Finset.range N, (a :: as).count
  x) = (∑ x ∈ Finset.range N, as.count x) + ∑ x ∈ Finset.range N, if a = x then 1 else 0 := by(rw [← AT]; ex Bf rfl fun
   x _ => by(bc h : a = x <;> sp [h])); rw [BX, c1, ← ih fun y hy => hl y (Ae a hy), Ac a (fun _ _ h => by(sp
   [h.symm])) (fun h => Ck (Finset.mem_range.mpr (hl a B7)) h)]; simp)
 rw [hs L ha, Bf rfl fun x hx => hc x (Finset.mem_range.mp hx)]; simp
private theorem g4 (m : ℕ) : C5 (baseS2 m) = 2 ∧ Br (baseS2 m) ∧ CA 2 (Bu (baseS2 m)) ∧ (∀ b ∈ baseS2 m, (C5 b) = m) ∧
 (∀ x ∈ (Bu (baseS2 m)), x < m) ∧ (∀ x < m, (baseS2 m).flatten.count x = 2) := by
 hv c3 : Bu (baseS2 m) = BD m ++ (BD m).reverse := by(sp [baseS2]); rf ⟨rfl, fun b hb => by(so [baseS2, List.mem_cons,
  List.not_mem_nil, or_false] at hb; rc hb with rfl | rfl; { ex lnr }; { ex List.nodup_reverse.mpr lnr }), ?_, fun b hb
  => by(so [baseS2, List.mem_cons, List.not_mem_nil, or_false] at hb; rc hb with rfl | rfl <;> simp), fun x hx => by(rw
  [c3, Bp, Bh, List.mem_range] at hx; rc hx with h | h <;> ex h), fun x hx => by(rw [c3, BM, List.count_reverse]; hv h1
  : (BD m).count x = 1 := CV (AB ((lnr : (BD m).Nodup)) x) (D9 (List.mem_range.mpr hx)); rw [h1])⟩; it a b hab hs;
 rw [c3] at hs
 hv c8 : ∀ {x y : ℕ}, ([x, y] : List ℕ).Sublist (BD m) → x < y := fun {x y} h => by
  hv hp : ∀ k, ([x, y] : List ℕ).Sublist (BD k) → x < y := fun k => by
   induction k with | zero => it h; simp at h | succ k ih =>
    it h; rw [List.range_succ] at h; rc A8 h with ⟨u1, u2, hu, c7, c6⟩; cases u2 with
    | nil => E(rw [Bk] at hu; ex ih (hu ▸ c7))
    | cons z zs => E(hv c9 : zs = [] := AC (Cg (Cw (by(have := c6.length_le; so [BX, List.length_nil] at this; ex
     this)))); sb c9; hv d0 : z = k := by(smu c6.subset B7); rw [d0] at hu; cases u1 with
     | nil => simp at hu
     | cons w ws => cases ws with
     | nil => simp at hu; rw [hu.1, hu.2]; ex List.mem_range.mp (c7.subset (List.mem_singleton.mpr rfl))
     | cons _ _ => have := Ay C5 hu; simp at this)
  ex hp m h
 hv d1 : ∀ {x y : ℕ}, ([x, y] : List ℕ).Sublist (BD m).reverse → y < x := fun h => by(hv hr := h.reverse; rw [DQ] at hr;
  ex c8 by(smu hr)); rc A8 hs with ⟨w1, w2, hw, c5, c4⟩; hv hsum : w1.length + w2.length = 4 := by(have := Ay C5 hw;
  rw [B9, altWord_length] at this; ex this.symm); hv c2 : ∀ (l : List ℕ) x y, l.Nodup → ¬ (aw x y 3).Sublist l := fun l
   x y hnd h => by(hv h1 := h.count_le x; hv h2 := AB hnd x; so [altWord, List.count_cons_self, List.count_cons,
   List.count_nil] at h1; rw [Ce] at h1; eK (zlt (CG 2 _) (zlt h1 h2) : 2 ≤ 1) (znle rfl)); hv hle2 : ∀ {L w₁ w₂ : List
   ℕ} {x y : ℕ}, L.Nodup → ([x, y, x, y] : List ℕ) = w₁ ++ w₂ → w₁.Sublist L → w₁.length ≤ 2 := fun {L w₁ w₂ x y} hnd
   hwa hsubL => by(bn hg; hv hsub : (aw x y 3).Sublist w₁ := by(hv h34 : 3 ≤ w₁.length := CQ hg; hv hlen4 : w₁.length +
   w₂.length = 4 := by(have := congrArg List.length hwa; rw [List.length_append] at this; ex
  this.symm); rc Nat.lt_or_eq_of_le (hlen4 ▸ CG _ _ : w₁.length ≤ 4) with hlt4 | h4; E(hv h3 : w₁.length = 3 := CV (Cz
  hlt4) h34; hv heq : ([x, y, x, y] : List ℕ) = aw x y 3 ++ [y] := rfl; rw [(D6 (hwa.symm.trans heq) (by(sp [altWord,
   h3]))).1]); E(hv hw20 : w₂.length = 0 := Nat.add_left_cancel (hlen4.trans h4.symm); hv hw2n : w₂ = [] := AC hw20; rw
   [hw2n, Bk] at hwa; rw [← hwa]; ex B0 x y 3 1)); ex c2 L x y hnd (hsub.trans hsubL)); hv hl1 : w1.length ≤ 2 := hle2
   lnr hw c5; hv hl2 : w2.length ≤ 2 := by(hv hwr : ([b, a, b, a] : List ℕ) = w2.reverse ++
   w1.reverse := by(have := congrArg List.reverse hw; rw [List.reverse_append] at this; ex this); ex
   List.length_reverse ▸ hle2 lnr hwr (DQ _ ▸ c4.reverse)); hv hw1 : w1.length = 2 := CV hl1 (Cc (show 2 + 2 ≤
   w1.length + 2 from by(rw [rf0 2 + 2 = 4, ← hsum]; ex zal hl2 _))); have ⟨e1, e2⟩ := D6 (hw.symm.trans (show aw a b 4
   = [a, b] ++ [a, b] from rfl)) (by(sp [hw1])); eK (c8 (e1 ▸ c5)) (Nat.not_lt_of_gt (d1 (e2 ▸ c4)))
private theorem b8 {z Q : ℕ} (hz : 1 ≤ z) : let M := z * Q
 (C5 (chunkedS2 z M)) = 2 * Q ∧ Br (chunkedS2 z M) ∧ Bu (chunkedS2 z M) = Bu (baseS2 M) ∧ (∀ b ∈ chunkedS2 z M, C5 b ≤
  z) := by(let M := z * Q; hv h1 := y3 hz (BD M); hv h2 := y3 hz (BD M).reverse; hv c4 : C5 (x5 z M) = Q := by(unfold
  x5; sp [M, Nat.mul_div_cancel_left Q hz, Nat.mul_mod_right z Q]); hv c6 : C5 (cL z (BD M)) = Q := by(simpa [c4]
  using Ay C5 h1.2.1); hv c5 : C5 (cL z (BD M).reverse) = Q := by(simpa [c4] using Ay C5 h2.2.1); hv c3 : ∀ {L : LL ℕ}
  {b : List ℕ},
 b ∈ L → b.Sublist (Bu L) := fun hb => by(rc List.mem_iff_append.mp hb with ⟨_, _, hl⟩; rw [hl, Az, A4]; ex (zsal _
 _).trans (zsar _ _)); rf ⟨by(ds [chunkedS2]; rw [B9, c6, c5, ntm]), fun b hb => by(unfold chunkedS2 at hb; rc B8 hb
 with c2 | c1; { ex List.nodup_range.sublist (h1.1 ▸ c3 c2) };
 { ex (List.nodup_reverse.mpr lnr).sublist (h2.1 ▸ c3 c1) }), by(ds [chunkedS2, baseS2]; rw [Az, h1.1, h2.1]; sp [M]),
 fun b hb => by(unfold chunkedS2 at hb; rc B8 hb with c2 | c1; { ex (h1.2.2.1 b c2).2 }; { ex (h2.2.2.1 b c1).2 })⟩)
private theorem r6 (μ : ℕ) : let S := Be μ [0]
 (C5 S) = μ ∧ Br S ∧ (∀ s, CA s (Bu S)) ∧ NoBaBracketBa S ∧ (∀ b ∈ S, C5 b = 1) ∧ (∀ x ∈ (Bu S), x < 1)
  ∧ (∀ x < 1, S.flatten.count x = μ) := by
 hv hfl : Bu (Be μ [0]) = Be μ 0 := by induction μ with | zero => rfl | succ n ih => sp [List.replicate_succ, ih]
 rf ⟨DS, fun b hb => by(rw [(AV hb).2]; ex List.nodup_singleton 0), fun s a b hab hs => by(rw [hfl] at hs; ex hab (((AV
  (hs.subset by(spA))).2).trans ((AV (hs.subset by(spA))).2).symm)), fun i hi _ _ _ hs => by(rw
  [List.getElem_replicate] at hs; have := hs.length_le; simp at this), fun b hb => by(rw [(AV hb).2]; rfl), fun x hx =>
  by(rw [hfl] at hx; rw [(AV hx).2]; ex CC 0), fun x hx => by(rw [Cg (Cz hx), hfl, List.count_replicate]; simp)⟩
private theorem ch_le2p (n r : ℕ) : C7 n r ≤ 2 ^ n := by
 induction n generalizing r with
 | zero => cases r <;> simp
 | succ n ih => cases r with
  | zero => simp [zop] | succ r => rw [Am, BL, BP _ 2, ntm, B2]; ex CB (ih r) (ih (r + 1))
/-- Nivasch (2010) §7 full structural invariant for `nivEven t k m`: blocked, `IsAltFree (2t+2)`, counts & ratio. -/
theorem nivEven_props : ∀ (t k m : ℕ), 1 ≤ m → let S := nivEven t k m
 let B := (nivEvenBN t k m).1; let N := (nivEvenBN t k m).2; (C5 S) = B ∧ 1 ≤ B ∧ 1 ≤ N ∧ Br S ∧ CA (2 * t + 2) (Bu S)
  ∧ (1 ≤ t → NoBaBracketBa S) ∧ (∀ b ∈ S, C5 b = m) ∧ (∀ x ∈ (Bu S), x < N) ∧ (∀ x < N, S.flatten.count x = 2 ^ C7 k t)
  ∧ 2 ^ C7 k t * N = m * B ∧ (t = 1 → 2 ^ k ∣ B)
 | 0, k, m, hm => by(so [nivEven, nivEvenBN]; ob ⟨hl, hnd, ha, hw, hap, hc⟩ := g4 m; ex ⟨hl, zbl, hm, hnd, ha, fun h =>
  Ck h (Cb _), hw, hap, fun x hx => by(simpa [Nat.choose_zero_right] using hc x hx), by(rw [Nat.choose_zero_right, Co,
   BP]), fun h => Ck h (zneq rfl)⟩)
 | t + 1, 0, m, hm => by
  so [nivEven, nivEvenBN]
  rf ⟨rfl, le_refl 1, hm, fun b hb => by(rw [AX hb]; ex lnr), fun a b _ hs => by
        so [List.flatten_singleton] at hs; hv h3 := by(rw [show 2 * (t + 1) + 2 + 2 = 3 + (2 * t + 3) from by(rw [nma,
         nmo, show 2 * t + 2 + 2 + 2 = 3 + (2 * t + 3) from by(rwac 2 * t + 2 + 2 + 2 => (2 + 2 + 2) + 2 * t; rwf 2 + 2
         + 2 => 3 + 3; ac_rfl)])] at hs; ex (B0 a b 3 (2 * t + 3)).trans hs); hv hc := h3.count_le a; so [altWord,
         List.count_cons, beq_self_eq_true, beq_iff_eq] at hc
        hv hle1 := AB ((lnr : (BD m).Nodup)) a; split_ifs at hc <;> ex Ck (zlt (CG 2 _) (by(rw [Ce] at hc; ex zlt hc
         hle1)) : 2 ≤ 1) (znle rfl), fun _ i hi _ _ _ _ => by(so [DR] at hi; have : i = 0 := Cg (Cz hi); sb this;
         simp), fun b hb => by(rw [AX hb]; simp), fun x hx => by(smu hx), fun x hx => by(so [List.flatten_singleton,
         Nat.choose_zero_succ, Nat.pow_zero]; ex CV (AB ((lnr : (BD m).Nodup)) x) (D9 (List.mem_range.mpr hx))),
      by sp [Nat.choose_zero_succ], fun _ => bS⟩
 | _ + 1, _ + 1, 0, hm => Ck hm (Cb _)
 | t + 1, k + 1, 1, _ => by(let μ := 2 ^ C7 (k + 1) (t + 1); ob ⟨hl, hnd, ha, hnb, hw, hap, hc⟩ := r6 μ; so [nivEven,
  nivEvenBN]; ex ⟨hl, zop _ 2 (CC 1), le_refl 1, hnd, ha _, fun _ => hnb, hw, hap, hc, bS, fun ht => by(have : t =
   0 := Nat.succ.inj ht; sb this; sp [Ak])⟩)
 | t + 1, k + 1, m + 2, _ => by
  ob ⟨h0l, h0Bp, h0Np, h0nd, h0a, h0nb, h0w, h0ap, h0c, h0r, _⟩ := nivEven_props (t + 1) (k + 1) (m + 1) (CC _);
   let S0 := nivEven (t + 1) (k + 1) (m + 1); let f := (nivEvenBN (t + 1) (k + 1) (m + 1)).1;
  let N0 := (nivEvenBN (t + 1) (k + 1) (m + 1)).2; ob ⟨hml, hmBp, hmNp, hmnd, hma, _, hmw, hmap, hmc, hmr,
   _⟩ := nivEven_props t k f h0Bp; let Smid := nivEven t
   k f; let Bmid := (nivEvenBN t k f).1; let g := (nivEvenBN t k f).2; ob ⟨htl, htBp, htNp, htnd, hta, htnb, htw, htap,
    htc, htr, htd⟩ := nivEven_props (t + 1) k g hmNp; let Stop := nivEven (t + 1) k g;
   let Btop := (nivEvenBN (t + 1) k g).1; let Ntop := (nivEvenBN (t + 1) k g).2; let Ssub := composeBlocks Stop Smid;
    hv hol : C5 (firstAppearOrder (Bu Smid)) = g := o4 hmap fun x hx => DA by(rw [hmc x hx]; ex By (CC 1));
   let vp (β : List ℕ) (hβ : β ∈ Stop) := v8 (htnd β hβ) by(rw [htw β
    hβ, hol]); hv hmcm : ∀ x ∈ (Bu Smid), Smid.flatten.count x =
   2 ^ C7 k t := fun x hx => hmc x (hmap x hx); hv hpmu : 2 ^ C7 k (t + 1) * 2 ^ C7 k t = 2 ^ C7 (k + 1) (t +
    1) := by(rw [← Bx, CD (C7 k (t + 1)), ← Am k t]); hv c5 : C5 Ssub = Btop * Bmid := by(ds [Ssub, composeBlocks]; rw
    [B5]; hv hmap : (Stop.map fun β => C5 (substBlock β Smid)) = Be Btop Bmid := by(apply Bc by(rw [Bm, DS, htl]); it i
    hi h_; hv hi' : i < C5 Stop := by(smu hi); so [Ba, List.getElem_replicate]; ex (vp _ (zgm hi')).1.trans hml); rw
    [hmap, r3]);
   hv c4 : Br Ssub := fun b hb => by(rc A7 hb with ⟨β, hβ, hbβ⟩; ex (vp β hβ).2.1 hmnd b hbβ); hv c8 : ∀ b ∈ Ssub,
    C5 b = f := fun b hb => by(rc A7 hb with ⟨β, hβ, hbβ⟩; rc AK hbβ with ⟨j, hj, rfl⟩; hv hp := vp β hβ; rw [hp.2.2.2.1
    by(rw [htw β hβ, hol]) j (hp.1 ▸ hj)]; ex hmw Smid[j] (zgm (hp.1 ▸ hj))); hv c6 : ∀ x ∈ (Bu Ssub), x < Ntop :=
    fun x hx => by(rc A6 hx with ⟨b, hb, c9⟩; rc A7 hb with ⟨β, hβ, hbβ⟩; ex htap x (Af ⟨β, hβ, ((vp β hβ).2.2.2.2.1
    x).mp (Af ⟨b, hbβ, c9⟩)⟩))
  hv d4 : ∀ x < Ntop, Ssub.flatten.count x = 2 ^ C7 (k + 1) (t + 1) := fun x hx => by
   hv d9 : ∀ L : LL ℕ, (∀ β ∈ L, β.Nodup ∧ β.length = g) → (L.flatMap fun β => substBlock β Smid).flatten.count x =
    L.flatten.count x * 2 ^ C7 k t := fun L hL => by
    induction L with | nil => simp | cons β βs ih => E(ob ⟨hnd, d8⟩ := hL β B7; hv hp := v8 hnd by(rw [d8, hol]); so
     [List.flatMap_cons, Az, A4, BM]; rw [ih fun c hc => hL c (Ae β hc)]; bc h : x ∈ β; E(hv h1 : β.count x = 1 := CV
      (AB hnd x) (D9 h); rw [hp.2.2.2.2.2.1 _ hmcm x h, h1, nam, nom]); E(rw [AS fun hm => h ((hp.2.2.2.2.1 x).mp hm),
      AS h, Cl, Cl]))
   ds [Ssub, composeBlocks]; rw [d9 Stop fun β hβ => ⟨htnd β hβ, htw β hβ⟩, htc x hx, hpmu]
  hv d5 : CA (2 * (t + 1) + 2) (Bu Ssub) := by(rw [show Ssub = (Bt (C5 Stop)).flatMap fun q => substBlock Stop[q.1]
   Smid from by(ds [Ssub, composeBlocks]; (conv_lhs => rw [← AI Stop]); rw [List.flatMap_map])]; rf q5 (fun _ β =>
   substBlock β Smid) hta (htnb (CC _)) (fun q hq x hx => ((vp _ (zgm hq)).2.2.2.2.1 x).mp hx) ?_; it q hq a b c7 d2
   pref suff d6 d3 hpa hpb hsa hsb; hv hp := vp _ (zgm hq); hv hev : (2 * t + 4) % 2 = 0 := bS; simpa [show
   2 * (t + 1) + 2 + 2 = 2 * t + 4 + 2 by rw [nma, nmo, CF (2 * t) 2 2]] using (splice_no_altWord c7 d6 d3).1 (2 * t +
    4) (zlt (zbl : 2 ≤ 4) (CE 4 _)) hev (fun _ _ _ _ => hp.2.2.2.2.2.2.1 (2 * t + 2) hma a b c7) (hp.2.2.2.2.2.2.2 a b
     c7 d2)); hv c1 := m4 (s := 2 * (t + 1) + 2) (by(rw [nma, CF]; ex CE 4 _)) c4 d5 c6 (fun β hβ => by(rw [c8 β hβ,
     h0l])) d4 h0nd h0a (h0nb (CC _)) h0ap h0c; hv d7 : nivEven (t + 1) (k + 1) (m + 2) = shuffleBlocks Ntop N0 Ssub
     S0 := by(so [nivEven, S0, f, N0, Smid, g, Stop, Ntop, Ssub]); hv c3 : (nivEvenBN (t + 1) (k + 1) (m + 2)).1 = Btop
     * Bmid * f := by(so [nivEvenBN, f, Bmid, g, Btop]); hv c2 : (nivEvenBN (t + 1) (k + 1) (m + 2)).2 = Ntop + Btop *
     Bmid * N0 := by(so [nivEvenBN, f, N0, Bmid, g, Btop, Ntop]); rw [d7]; rf ⟨by(rw [c1.1, c5, h0l, c3]), by(rw [c3];
    ex Bz (Bz htBp hmBp) h0Bp), by(rw [c2]; ex zlt htNp (CG _ _)), c1.2.1, c1.2.2.1, fun _ => c1.2.2.2.1,
     c1.2.2.2.2.2.2.1 (m + 1) h0w (fun β hβ => by(rw [c8 β hβ, h0l])), by(rw [c2, ← c5]; ex c1.2.2.2.2.1), by(rw [c2, ←
     c5]; ex c1.2.2.2.2.2.1), ?_, ?_⟩; E(rw [c3, c2, nma]; hv d1 : 2 ^ C7 (k + 1) (t + 1) * Ntop = Btop * Bmid *
     f := by(rw [← hpmu, BP (2 ^ C7 k (t + 1)), nms, htr, rfa 2 ^ C7 k t * (g * Btop) = (2 ^ C7 k t * g) * Btop, hmr];
    dsimp only [Bmid]; ac_rfl); hv d0 : 2 ^ C7 (k + 1) (t + 1) * (Btop * Bmid * N0) = (m + 1) * (Btop * Bmid *
     f) := by(rw [rfa 2 ^ C7 (k + 1) (t + 1) * (Btop * Bmid * N0) = Btop * Bmid * (2 ^ C7 (k + 1) (t + 1) * N0), h0r];
    dsimp only [f]; ac_rfl); rw [d1, d0, rf0 m + 1 + 1 = (m + 1) + 1, nam (m + 1) 1, nam m 1, nom]; ac_rfl); E(it ht;
     have : t = 0 := Nat.succ.inj ht; sb this; rw [c3]; ob ⟨c, hc⟩ := htd rfl; change Btop = 2 ^ k * c at hc; hv e0 :
     Bmid = 2 := by(so [Bmid, nivEvenBN]); rw [hc, e0]; ex ⟨c * f, by(rw [BL]; ac_rfl)⟩)
private theorem o3 (k e : ℕ) (h : e ≤ 2 ^ (k + 4)) : 2 ^ e ≤ ackP (k + 2) 2 := by(hv he : 2 ^ (2 ^ (k + 4)) = ackP 0 (2
 ^ (k + 4) - 1) := by(rw [C8, CH (zop (k + 4) 2 (CC 1))]); rw [BW, BR]; ex zlt (zlt (zpr (CC 1) h) he.le) (zlt (Bb (Cn
 (k + 1)) _) (zlm _ (By (CC 1)))))
private theorem k8 : (∀ (k m : ℕ), 1 ≤ m → 4 * (nivEvenBN 1 k m).1 ≤ ackP k (m + 2)) ∧ (∀ (t k m : ℕ), 1 ≤ m → 4 *
 (nivEvenBN t k m).1 ≤ ackP (k + 1) (2 * m + 1)) := by
 hv h1 : ∀ (k m : ℕ), 1 ≤ m → 4 * (nivEvenBN 1 k m).1 ≤ ackP k (m + 2) := fun k => by
  induction k with
  | zero => E(intro m _; so [nivEvenBN, C8]; smu zpr (CC 1) (zlt (CE 2 m) (CL _)))
  | succ k ihk => E(it m hm; induction m with | zero => eK hm (Cb _) | succ m ihm => cases m with
   | zero => E(rw [nivEvenBN, Ak, show 4 * 2 ^ (k + 1) = ackP (k + 1) 1 from by(rw [BR, Bx 2 (k + 1) 2, BP])]; ex Bo
    (k + 1) (CE 1 _))
   | succ m' => E(let f := (nivEvenBN 1 (k + 1) (m' + 1)).1; hv c3 := (nivEven_props 1 (k + 1) (m' + 1) (CC _)).2.1;
   hv hfl : 4 * f ≤ ackP (k + 1) (m' + 3) := ihm (CC _); let w := ackP (k + 1) (m' + 3); rw [show (nivEvenBN 1 (k + 1)
    (m' + 2)).1 = (nivEvenBN 1 k f).1 * 2 * f from by(so [nivEvenBN, f]), BW, rfa 4 * ((nivEvenBN 1 k f).1 * 2 * f) =
    (2 * f) * (4 * (nivEvenBN 1 k f).1)]; hv hf3 : f + 3 ≤ 4 * f := by(rw [show 4 * f = f + 3 * f from by(nth_rw 2 [←
    nom f]; rw [← nam])]; ex zal (zlt (zbl : 3 ≤ 3 * 1) (zml 3 c3)) f); ex zlt (zmm (zlt (zmr f (zbl : 2 ≤ 4)) hfl)
    (ihk f c3)) (zml w (Bo k (CI (zlt hf3 hfl))))))
 rf ⟨h1, fun t => ?_⟩
 induction t with
 | zero => E(it k m hm; so [nivEvenBN]; ex zlt (by(sp [C8]): 4 * 2 ≤ ackP 0 2) (zlt (Bb (Cn (k + 1)) 2) (Bo (k + 1) (zlt
 (zbl : 2 ≤ 2 * 1 + 1) (zar (zml 2 hm) 1)))))
 | succ t iht => E(it k; induction k with
  | zero => E(it m hm; so [nivEvenBN]; ex zlt (by(sp [BR]): 4 * 1 ≤ ackP 1 1) (Bo 1 (CE 1 _)))
  | succ k ihk => E(it m hm; induction m with | zero => eK hm (Cb _) | succ m ihm => cases m with
   | zero => E(rw [nivEvenBN]; hv d0 : C7 (k + 1) (t + 1) ≤ 2 ^ (k + 1) := by(ex ch_le2p (k + 1) (t + 1)); hv hpow2 : 2
    ^ (k + 1) + 2 ≤ 2 ^ (k + 4) := by(hv hk4 : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by(rw [show k + 4 = (k + 1) + 3
     from by(rw [CF]), Bx, BP]); hv hop := zop (k + 1) 2 (CC 1); rw [hk4, show 8 * 2 ^ (k + 1) = 2 ^ (k + 1) + 7 * 2 ^
     (k + 1) from by(nth_rw 2 [← nom (2 ^ (k + 1))]; rw [← nam])]; ex zal (zlt (zbl : 2 ≤ 7 * 1) (zml 7 hop)) _); ex
     zlt (show 4 * 2 ^ C7 (k + 1) (t + 1) ≤ 2 ^ (2 ^ (k + 1) + 2) from by(rw [Bx, BP _ (2 ^ 2)]; ex zml 4 (zpr (CC 1)
     d0))) (zlt (o3 k _ hpow2) (Bo (k + 2) (zbl : 2 ≤ 3))))
   | succ m' => E(let f := (nivEvenBN (t + 1) (k + 1) (m' + 1)).1; let c1 := (nivEvenBN t k f).1;
   let g := (nivEvenBN t k f).2; let c2 := (nivEvenBN
    (t + 1) k g).1; hv c3 := (nivEven_props (t + 1) (k + 1) (m' + 1) (CC _)).2.1; hv c8 := (nivEven_props t k f
     c3).2.2.1; hv hgl : g ≤ f * c1 := by(hv hrel : 2 ^ C7 k t * g = f * c1 := (nivEven_props t k f
     c3).2.2.2.2.2.2.2.2.2.1; ex hrel ▸ zlm g (zop (C7 k t) 2 (CC 1))); let w1 := ackP (k + 2) (2 * m' + 3);
     let w2 := ackP (k + 2) (2 * m' + 4); hv c9 : 4 * f ≤ w1 := ihm (CC _); hv h2f : 2 * f + 2 ≤ 4 * f := by(rw [show 4
     * f = 2 * f + 2 * f from by(rw [← nam])]; ex zal (zlt (zbl : 2 ≤ 2 * 1) (zml 2 c3)) _); hv c5 : 4 * c1 ≤ ackP (k +
     1) (w1 - 1) := zlt (iht k f c3) (Bo (k + 1) (CI (zlt h2f c9))); hv c7 : w2 = w1 * ackP (k + 1) (w1 - 1) := BW (k +
     1) (2 * m' + 3); hv c6 : 4 * (f * c1) ≤ w2 := by(rw [c7]; ex zlt by(rw [← nms]; ex zml (4 * f) (zlm c1 (zbl : 1 ≤
     4))) (zmm c9 c5)); hv h2g : 2 * g + 2 ≤ 4 * g := by(rw [show 4 * g = 2 * g + 2 * g from by(rw [← nam])]; ex zal
     (zlt (zbl : 2 ≤ 2 * 1) (zml 2 c8)) _); hv c4 : 4 * c2 ≤ ackP (k + 1) (w2 - 1) := zlt (ihk g c8) (Bo (k + 1) (CI
     (zlt h2g (zlt (zml 4 hgl) c6)))); rw [show (nivEvenBN (t + 1) (k + 1) (m' + 2)).1 = c2 * c1 * f from by(so
     [nivEvenBN, f, c1, g, c2]), show 2 * (m' + 2) + 1 = (2 * m' + 4) + 1 from by(rw [nma, CF]), BW, rfa 4 * (c2 * c1 *
     f) = (c1 * f) * (4 * c2)]; ex zmm by(rw [BP f c1] at c6; ex zlt (zlm _ (CC 3)) c6) c4)))
private def y8 (Stop S4 Sm : LL ℕ) (q : ℕ) (β : List ℕ) : LL ℕ := substBlock (β.filter fun x => decide (q = y2 x Stop))
 S4 ++ substBlock (β.filter fun x => decide (q ≠ y2 x Stop ∧ q ≠ y6 x Stop)) Sm ++ substBlock (β.filter fun x => decide
 (q ≠ y2 x Stop ∧ q = y6 x Stop)) S4
private theorem r4 {N4 : ℕ} {c1 S4 Sm : LL ℕ} (c4 : Br c1) (c6 : ∀ b ∈ c1, C5 b ≤ N4) (c2 : (firstAppearOrder (Bu
 S4)).length = N4) (c3 : C5 (firstAppearOrder (Bu Sm)) = N4) (q : ℕ) (hq : q < C5 c1) : ∀ x ∈ (y8 c1 S4 Sm q
 c1[q]).flatten, x ∈ c1[q] := fun x hx => by(hv c5 : ∀ {S_mid : LL ℕ}, C5 (firstAppearOrder (Bu S_mid)) = N4 → ∀ (p : ℕ
 → Bool), ∀ a, a ∈ (Bu (substBlock (c1[q].filter p) S_mid)) ↔ a ∈ c1[q].filter p := fun ho p => (v8 ((c4 c1[q] (zgm
 hq)).filter p) by(rw [ho]; ex zlt (List.length_filter_le _ _) (c6
 c1[q] (zgm hq)))).2.2.2.2.1; so [y8, Az, Bp] at hx; rc hx with (h1 | h2) | h3; ex (Ax ((c5 c2 _ x).mp h1)).1; ex (Ax
 ((c5 c3 _ x).mp h2)).1; ex (Ax ((c5 c2 _ x).mp h3)).1)
private theorem b3 {i z B4 N4 d0 c8 : ℕ} {c1 S4 Sm e1 : LL ℕ} (g1 : e1.length = z) (g2 : C5 S4 = B4) (c9 : Br S4) (d9 :
 ∀ b ∈ S4, C5 b = z) (f1 : C5 Sm = 2 * (B4 / 2 ^ (i + 2))) (d7 : Br Sm) (e9 : ∀ b ∈ Sm, (C5 b) ≤ z) (e7 : C5 c1 = d0)
 (c4 : Br c1) (d5 : ∀ b ∈ c1, C5 b ≤ N4) (d6 : ∀ x ∈ (Bu c1), x < c8) (e8 : ∀ x < c8, c1.flatten.count x = pettieMu5 (i
 + 1)) (c7 : C5 (firstAppearOrder (Bu S4)) = N4) (d2 : C5 (firstAppearOrder (Bu Sm)) = N4) (e0 : ∀ x ∈ (Bu S4),
 S4.flatten.count x = 2 ^ (i + 2)) (f2 : ∀ x ∈ (Bu Sm), Sm.flatten.count x = 2) (hmg2 : 2 ≤ pettieMu5 (i + 1)) (hmst :
 2 * (pettieMu5 (i + 1) - 2) + 2 * 2 ^ (i + 2) = pettieMu5 (i + 2)) : let c5 := composeBlocks3 c1 S4 Sm S4
 (C5 c5) = d0 * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) ∧ Br c5 ∧ (∀ b ∈ c5, C5 b ≤ e1.length) ∧ (∀ x ∈ (Bu c5), x < c8) ∧ (∀
  x < c8, c5.flatten.count x = pettieMu5 (i + 2)) := by
 hv d8 : composeBlocks3 c1 S4 Sm S4 = (Bt (C5 c1)).flatMap fun q => y8 c1 S4 Sm q.1 c1[q.1] := rfl; hv c3 : ∀ {S_mid :
  LL ℕ}, C5 (firstAppearOrder (Bu S_mid)) = N4 → ∀ (q : ℕ) (hq : q < C5 c1) (p : ℕ → Bool), (substBlock (c1[q].filter
  p) S_mid).length = S_mid.length ∧ (Br S_mid → Br (substBlock (c1[q].filter p) S_mid)) ∧ (∀ b ∈ substBlock
  (c1[q].filter p) S_mid, ∃ c ∈ S_mid, C5 b ≤ c.length) ∧ (∀ a, a ∈ (Bu (substBlock (c1[q].filter p) S_mid)) ↔ a ∈
  c1[q].filter p) ∧ (∀ μ, (∀ x ∈ (Bu S_mid), S_mid.flatten.count x = μ) → ∀ a ∈ c1[q].filter p, (substBlock
  (c1[q].filter p) S_mid).flatten.count a = μ) := fun ho q hq p =>
  let hp := (v8 ((c4 c1[q] (zgm hq)).filter p) by(rw [ho]; ex zlt (List.length_filter_le _ _) (d5 c1[q] (zgm hq))));
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩; rf ⟨?_, ?_, ?_, ?_, ?_⟩; E(R(rw [d8, B5]; rw [show ((Bt (C5
  c1)).map fun q => C5 (y8 c1 S4 Sm q.1 c1[q.1])) = Be d0 (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) from Bc by(sp [e7]) fun q
  hq _ => by(hv hq' : q < C5 c1 := by(smu hq); so [Ba, DG, DW, List.getElem_replicate, y8, B9]; rw [(c3 c7 q hq' _).1,
  (c3 d2 q hq' _).1, (c3 c7 q hq' _).1, g2, f1, ntm B4]; ac_rfl), r3])); E(it b hb; rw [d8] at hb; rc A7 hb with ⟨q, _,
  d4⟩; so [y8, Bp] at d4; rc d4 with (h1 | h2) | h3; { ex (c3 c7 q.1 q.isLt _).2.1 c9 b h1 };
  { ex (c3 d2 q.1 q.isLt _).2.1 d7 b h2 }; { ex (c3 c7 q.1 q.isLt _).2.1 c9 b h3 }); E(it b hb; rw [g1]; rw [d8] at hb;
  rc A7 hb with ⟨q, _, d4⟩; so [y8, Bp] at d4; rc d4 with (h1 | h2) | h3; E(ob ⟨c, hc, d3⟩ := (c3 c7 q.1 q.isLt _).2.2.1
  b h1; ex zlt d3 (d9 c hc).le); E(ob ⟨c, hc, d3⟩ := (c3 d2 q.1 q.isLt _).2.2.1 b h2; ex zlt d3 (e9 c hc)); E(ob ⟨c, hc,
  d3⟩ := (c3 c7 q.1 q.isLt _).2.2.1 b h3; ex zlt d3 (d9 c hc).le)); E(it x hx; rw [d8, BB] at hx; rc A7 hx with ⟨q, _,
  c2⟩; ex d6 x (Af ⟨c1[q.1], zgm q.isLt, r4 c4 d5 c7 d2 q.1 q.isLt x c2⟩))
 · it x hx; hv j2 : c1.flatten.count x = pettieMu5 (i + 1) := e8 x hx; hv h0 : x ∈ (Bu c1) := DA (j2.symm ▸ BE (CC 1)
    hmg2); hv e6 := t6.1 h0; hv e5 := u8.1 h0; hv j1 := t6.2.1 e6; hv h7 := u8.2.1 e5
   hv h4 : c1.flatten.count x = ∑ q : Fin (C5 c1), (if x ∈ c1[q.1] then 1 else 0) := by
    hv h1 : ∀ L : LL ℕ, L.flatten.count x = (L.map (List.count x)).sum := fun L => by induction L with
    | nil => simp | cons _ _ ih => sp [BM, ih]
    hv e2 : (Bt (C5 c1)).toFinset = fsu := by(ext q; simp); rw [h1 c1, show c1.map (List.count x) = (Bt (C5 c1)).map
     fun q => c1[q.1].count x from by((conv_lhs => rw [← AI c1, A0]); rfl), ← DK _ (Au _), e2]; rf Bf rfl fun q _ =>
     ?_; bc c2 : x ∈ c1[q.1]; E(sor [c2]; ex CV (AB (c4 _ (zgm q.isLt)) x) (D9 c2)); E(sor [c2]; ex AS c2)
   hv hltfl : y2 x c1 < y6 x c1 := by(bn hg; hv hle := t6.2.2 e5 h7; hv heq : y2 x c1 = y6 x c1 := CV hle (CP hg);
    hv hle1 : c1.flatten.count x ≤ 1 := by(rw [h4, Ac (⟨y2 x c1, e6⟩ : Fin (C5 c1))]; E(si <;> simp); E(intro q _ hne;
   have : x ∉ c1[q.1] := fun hm => hne (DX (CV (zlt (u8.2.2 q.isLt hm) (CX heq.symm)) (t6.2.2 q.isLt hm))); sp [this]);
   E(it h; eK (Bn _) h)); rw [j2] at hle1; eK (zlt hmg2 hle1) (znle rfl)); hv j3 : ∀ q : Fin (C5 c1), (y8 c1 S4 Sm q.1
    c1[q.1]).flatten.count x = if x ∉ c1[q.1] then 0 else if q.1 = y2 x c1 then 2 ^ (i + 2) else if q.1 = y6 x c1 then
    2 ^ (i + 2) else 2 := fun q => by( hv hz : ∀ {S_mid} (ho : C5 (firstAppearOrder (Bu S_mid)) = N4) (p : ℕ → Bool),
    (p x = false) → (substBlock (c1[q.1].filter p) S_mid).flatten.count x = 0 := fun ho p hp => AS fun m =>
    by(have := ((c3 ho q.1 q.isLt p).2.2.2.1 x).mp m; sp [hp] at this); hv hc : ∀ {S_mid} (ho : C5 (firstAppearOrder
    (Bu S_mid)) = N4) (p : ℕ → Bool) μ, (∀ z ∈ (Bu S_mid), S_mid.flatten.count z = μ) → p x = true → x ∈ c1[q.1] →
    (substBlock (c1[q.1].filter p) S_mid).flatten.count x = μ := fun ho p μ hμ hp hx => (c3 ho q.1 q.isLt p).2.2.2.2 _
    hμ x (List.mem_filter.mpr ⟨hx, hp⟩); hv hz0 : ∀ {S_mid} (ho : C5 (firstAppearOrder (Bu S_mid)) = N4) (p : ℕ →
    Bool), x ∉ c1[q.1] → (substBlock (c1[q.1].filter p) S_mid).flatten.count x = 0 := fun ho p hx => AS fun m => hx (Ax
    (((c3 ho q.1 q.isLt p).2.2.2.1 x).mp m)).1; so [y8, Az, BM]; bc c2 : x ∈ c1[q.1]; E(so [show (x ∉ c1[q.1]) ↔ False
    from iff_false_intro (not_not.mpr c2), ↓reduceIte]; bc c6 : q.1 = y2 x c1; E(rw [ite_eq_left c6, hc c7 _ _ e0 (BZ
    c6) c2, hz d2 _ (decide_eq_false fun h => h.1 c6), hz c7 _ (decide_eq_false fun h => h.1 c6)]; sp [Cr]); E(sor
    [show (q.1 = y2 x c1) ↔ False from iff_false_intro c6]; bc d1 : q.1 = y6 x c1; E(rw [ite_eq_left d1, hz c7 _
    (decide_eq_false c6), hz d2 _ (decide_eq_false fun h => h.2 d1), hc c7 _ _ e0 (BZ ⟨c6, d1⟩) c2]; sp [Cl]); E(sor
    [show (q.1 = y6 x c1) ↔ False from iff_false_intro d1]; rw [hz c7 _ (decide_eq_false c6), hc d2 _ _ f2 (BZ ⟨c6,
    d1⟩) c2, hz c7 _ (decide_eq_false fun h => d1 h.2)]))); E(so [show (x ∉ c1[q.1]) ↔ True from iff_true_intro c2,
    ↓reduceIte]; rw [hz0 c7 _ c2, hz0 d2 _ c2, hz0 c7 _ c2]));  hv e3 : (composeBlocks3 c1 S4 Sm S4).flatten.count x =
    ∑ q : Fin (C5 c1), (y8 c1 S4 Sm q.1 c1[q.1]).flatten.count x := by(rw [d8, BB, r5]; hv e2 : (Bt (C5 c1)).toFinset =
    fsu := by(ext q; simp); rw [← e2, DK _ (Au _)]); let qf : Fin (C5 c1) := ⟨y2 x c1, e6⟩;
   let ql : Fin (C5 c1) := ⟨y6 x c1, e5⟩; hv e4 : qf ≠ ql := fun h => Ck (Ay Fin.val h) (DM hltfl); hv h8 : ∀ q : Fin
    (C5 c1), (y8 c1 S4 Sm q.1 c1[q.1]).flatten.count x + (if q = qf ∨ q = ql then 2 else 0) = 2 * (if x ∈ c1[q.1] then
    1 else 0) + (if q = qf ∨ q = ql then 2 ^ (i + 2) else 0) := fun q => by(rw [j3 q];
     bc h1 : q = qf; { sb h1; sp [qf, j1]; ex CD _ 2 }; E(bc h2 : q = ql;
     { sb h2; sp [ql, h7, show ql.val ≠ y2 x c1 from CW hltfl]; ex CD _ 2 }; E(hv j0 : q.1 ≠ y2 x c1 := fun h => h1 (DX
     h); hv h9 : q.1 ≠ y6 x c1 := fun h => h2 (DX h); bc c2 : x ∈ c1[q.1] <;> sp [h1, h2, j0, h9, c2])));
      hv h5 := Finset.sum_congr (s₁ := fsu) (s₂ := fsu) rfl fun q _ => h8 q; rw [AT, AT, ← e3, nat_sum_mul_left, ← h4]
      at h5;
    hv h6 : ∀ c : ℕ, (∑ q : Fin (C5 c1), if q = qf ∨ q = ql then c else 0) = 2 * c := fun c => by(rw [show (∑ q : Fin
     (C5 c1), if q = qf ∨ q = ql then c else 0) = ∑ _q ∈ ({qf, ql} : Finset (Fin (C5 c1))), c from by(rw [←
     Finset.sum_filter]; ex Bf by(ext q; simp) fun _ _ => rfl), Finset.sum_pair e4, ntm]); rw [h6 2, h6 (2 ^ (i + 2)),
     j2] at h5;
     hv h2p : 2 * pettieMu5 (i + 1) = 2 * (pettieMu5 (i + 1) - 2) + 4 := by(rw [rf0 4 = 2 * 2, ← nma, CH hmg2]); rw
      [h2p, rfa 2 * (pettieMu5 (i + 1) - 2) + 4 + 2 * 2 ^ (i + 2) = (2 * (pettieMu5 (i + 1) - 2) + 2 * 2 ^ (i + 2)) + 2
      * 2, hmst] at h5; ex Cf h5
private theorem a9 {N4 : ℕ} {c1 S4 Sm : LL ℕ} (e9 : CA 4 (Bu S4)) (h6 : CA 2 (Bu Sm)) (d6 : Br c1) (h5 : CA 5 (Bu c1))
 (e8 : NoBaBracketBa c1) (e7 : ∀ b ∈ c1, C5 b ≤ N4) (h0 : C5 (firstAppearOrder (Bu S4)) = N4) (h9 : C5
 (firstAppearOrder (Bu Sm)) = N4) : CA 5 (Bu (composeBlocks3 c1 S4 Sm S4)) := by
 rf q5 (y8 c1 S4 Sm) h5 e8 (r4 d6 e7 h0 h9) ?_; it q hq a b d1 j5 c3 c2 d8 d7 j9 j7 j8 j6; hv g2 : ∀ {S_mid : List
  (List ℕ)}, C5 (firstAppearOrder (Bu S_mid)) = N4 → ∀ (p : ℕ → Bool), (∀ x, x ∈ (Bu (substBlock (c1[q].filter p)
  S_mid)) ↔ x ∈ c1[q].filter p) ∧ (∀ r, CA r (Bu S_mid) → CA r (Bu (substBlock (c1[q].filter p) S_mid))) ∧ (∀ x y, x ≠
  y → ([x, y] : List ℕ).Sublist (c1[q].filter p) → ∃ u v : List ℕ, Bu (substBlock (c1[q].filter p) S_mid) = u ++ x :: v
  ∧ y ∉ u) := fun ho p => let hp := v8 ((d6 c1[q] (zgm hq)).filter p) by(rw [ho]; ex zlt (List.length_filter_le _ _)
  (e7 c1[q] (zgm hq)));
  ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩; let pf := g2 h0 (fun x => decide (q = y2 x c1));
  let pm := g2 h9 (fun x => decide (q ≠ y2 x c1 ∧ q ≠ y6 x c1));
  let pl := g2 h0 (fun x => decide (q ≠ y2 x c1 ∧ q = y6 x c1));
  let Mf := Bu (substBlock (c1[q].filter fun x => decide (q = y2 x c1)) S4);
  let Mm := (substBlock (c1[q].filter fun x => decide (q ≠ y2 x c1 ∧ q ≠ y6 x c1)) Sm).flatten;
  let Ml := (substBlock (c1[q].filter fun x => decide (q ≠ y2 x c1 ∧ q = y6 x c1)) S4).flatten; rw [show (Bu (y8 c1 S4
   Sm q c1[q])) = Mf ++ Mm ++ Ml from by(sp [y8, Mf, Mm, Ml])]
 hv f2 : ∀ (L1 L2 : List ℕ), ((a ∉ L2 ∧ b ∉ L1) ∨ (b ∉ L2 ∧ a ∉ L1)) → ¬ (aw a b 3).Sublist (L1 ++ L2) ∧ ¬ (aw b a
  3).Sublist (L1 ++ L2) := fun L1 L2 hd => by
  hv hc : ∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → ¬ (aw u v 3).Sublist (L1 ++ L2) := fun u v huv hs => by
   rc A8 hs with ⟨w1, w2, hw, e0, d9⟩; hv h3 : w1.length + w2.length = 3 := by(rw [← B9, ← hw]; rfl); bc hl :
    w1.length ≤ 1
   · hv e2 : u ∈ L2 ∧ v ∈ L2 := by(cases w1 with
    | nil => E(rw [Bl] at hw; ex ⟨d9.subset (hw ▸ by(spA)), d9.subset (hw ▸ by(spA))⟩)
    | cons _ xs => E(have : xs = [] := by(simp at hl; ex hl); sb this; rw [DU] at hw; ex ⟨d9.subset ((Bg hw).2.symm ▸
     by(spA)), d9.subset ((Bg hw).2.symm ▸ by(spA))⟩))
     rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rc hd with ⟨h, _⟩ | ⟨h, _⟩ <;> ex h (by first | ex e2.1 | ex e2.2)
   · hv e3 : u ∈ L1 ∧ v ∈ L1 := by(cases w2 with
    | nil => E(rw [Bk] at hw; ex ⟨e0.subset (hw ▸ by(spA)), e0.subset (hw ▸ by(spA))⟩)
    | cons _ xs => E(hv h2w : 2 ≤ w1.length := CQ hl; hv hle3 : 2 + (C5 xs + 1) ≤ 2 + 1 := zlt (zar h2w _) h3.le; hv hxs
     : xs = [] := AC (Cg (Cw (Nat.le_of_add_le_add_left (a := 2) hle3))); sb hxs; hv hw1l : w1.length = 2 := by(so [BX,
      List.length_nil] at h3; ex Cf h3); hv e4 : w1 = [u, v] := (D6 (hw.symm.trans (rfl : aw u v 3 = [u, v] ++ [u]))
      (by(sp [hw1l]))).1; ex ⟨e0.subset (e4 ▸ bS), e0.subset (e4 ▸ bS)⟩))
     rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rc hd with ⟨_, h⟩ | ⟨_, h⟩ <;> ex h (by first | ex e3.1 | ex e3.2)
  ex ⟨hc a b (Ah ⟨rfl, rfl⟩), hc b a (Ai ⟨rfl, rfl⟩)⟩
 hv h4 : ∀ (p : ℕ → Bool), p a = true → p b = true → ([a, b] : List ℕ).Sublist (c1[q].filter p) := fun p h1 h2 =>
  by(simpa [h1, h2] using j5.filter p); hv j1 : ∀ x, x = a ∨ x = b → q = y6 x c1 → x ∉ c2 := fun x hx hql => by(hv j3 :
  x ∉ (Bu (c1.drop (q + 1))) := fun hm => by(rc A6 hm with ⟨_, hc, e1⟩; rc AK hc with ⟨r, hr, rfl⟩; rw [BY] at hr;
  rw [lgd] at e1; hv hle := u8.2.2 (CD r (q + 1) ▸ DE hr) e1; eK hle (CK (hql ▸ BE (Ct q) (CG _ _)))); rc hx with rfl |
  rfl; ex j8 j3; ex j6 j3); hv j2 : ∀ x, x = a ∨ x = b → q = y2 x c1 → x ∉ c3 := fun x hx hqf => by(hv j0 : x ∉ (Bu
  (c1.take q)) := fun hm => by(rc A6 hm with ⟨_, hc, e1⟩; rc AK hc with ⟨r, hr, rfl⟩; rw [BV] at hr; rw [lgt] at e1;
  hv hle := t6.2.2 (BE hr (Nat.min_le_right _ _)) e1; eK hle (CK (hqf ▸ (D4 hr).1))); rc hx with rfl | rfl; ex j9 j0;
  ex j7 j0); hv d5 : ∀ A B C : List ℕ, a ∉ B → b ∉ B → ∀ u v n, (u = a ∧ v = b ∨ u = b ∧ v = a) → (aw u v n).Sublist (A
  ++ B ++ C) → (aw u v n).Sublist (A ++ C) := fun A B C haB hbB u v n huv hs => by(rw [A5] at hs; rc A8 hs with ⟨w1, w2,
  hw, e0, d9⟩; rc A8 d9 with ⟨u1, u2, hu, f1, j4⟩; hv g1 : u1 = [] := by(rc u1 with _ | ⟨z, _⟩; rfl; exfalso; rc
  mem_altWord (hw ▸ zmar w1 (hu ▸ zmal u2 B7)) with rfl | rfl <;> rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> O2(ex haB
  (f1.subset B7); ex hbB (f1.subset B7))); sb g1; rw [Bl] at hu; ex hw ▸ e0.append (hu ▸ j4)); hv c4 : ∀ x, q = y2 x c1
  → x ∉ Mm ++ Ml := fun x hx h => by(rc B8 h with h1 | h2; { have := (pm.1 x).mp h1; sp [hx] at this };
  { have := (pl.1 x).mp h2; sp [hx] at this }); hv c6 : ∀ x, q ≠ y2 x c1 → x ∉ Mf := fun x hx h => by(have := (pf.1
  x).mp h; sp [hx] at this); hv c5 : ∀ x, q ≠ y2 x c1 → q = y6 x c1 → x ∉ Mf ++ Mm := fun x h1 h2 h => by(rc B8 h with
  ha | hb; { ex c6 x h1 ha }; { have := (pm.1 x).mp hb; sp [h2] at this }); hv c7 : ∀ x, q ≠ y6 x c1 → x ∉ Ml := fun x
  hx h => by(have := (pl.1 x).mp h; sp [hx] at this); hv mk : ∀ {n M}, ¬ (aw a b n).Sublist M ∧ ¬ (aw b a n).Sublist M
   → (∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → (aw u v 7).Sublist (c3 ++ (Mf ++ Mm ++ Ml) ++ c2) → (aw u v n).Sublist
   M) → ¬ (aw a b 7).Sublist (c3 ++ (Mf ++ Mm ++ Ml) ++ c2) ∧ ¬ (aw b a 7).Sublist (c3 ++ (Mf ++ Mm ++ Ml) ++
   c2) := fun h g => ⟨fun hs => h.1 (g a b (Ah ⟨rfl, rfl⟩) hs), fun hs => h.2 (g b a (Ai ⟨rfl, rfl⟩) hs)⟩
 bc d0 : q = y2 a c1 <;> bc c9 : q = y2 b c1
 · ex mk ((splice_no_altWord (M := Mf) d1 d8 d7).2.1 (pf.2.2 a b d1 (h4 _ (BZ d0) (BZ c9))) (pf.2.1 4 e9 a b d1) (Ah
    ⟨j2 a (Ah rfl) d0, j2 b (Ai rfl) c9⟩)) fun u v huv hs => d5 (c3 ++ Mf) (Mm ++ Ml) c2 (c4 a d0) (c4 b c9) u v 7 huv
    (by(so [A5] at hs ⊢; ex hs))
 · hv d2 := f2 Mf (Mm ++ Ml) (Ah ⟨c4 a d0, c6 b c9⟩); rw [A5 Mf]; ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2
 · hv d2 := f2 Mf (Mm ++ Ml) (Ai ⟨c4 b c9, c6 a d0⟩); rw [A5 Mf]; ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2
 · bc d4 : q = y6 a c1 <;> bc d3 : q = y6 b c1
   · ex mk ((splice_no_altWord (M := Ml) d1 d8 d7).2.1 (pl.2.2 a b d1 (h4 _ (BZ ⟨d0, d4⟩) (BZ ⟨c9, d3⟩))) (pl.2.1 4 e9
      a b d1) (Ai ⟨j1 a (Ah rfl) d4, j1 b (Ai rfl) d3⟩)) fun u v huv hs => by(have := d5 c3 (Mf ++ Mm) (Ml ++ c2) (c5 a
      d0 d4) (c5 b c9 d3) u v 7 huv (by(so [A5] at hs ⊢; ex hs)); rw [← A5] at this; ex this)
   · hv d2 := f2 (Mf ++ Mm) Ml (Ai ⟨c7 b d3, c5 a d0 d4⟩); ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2
   · hv d2 := f2 (Mf ++ Mm) Ml (Ah ⟨c7 a d4, c5 b c9 d3⟩); ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2
   · ex mk ((splice_no_altWord (M := Mm) d1 d8 d7).1 4 (zbl : 2 ≤ 4) rfl (fun _ _ _ _ => pm.2.1 2 h6 a b d1) (pm.2.2 a
      b d1 (h4 _ (BZ ⟨d0, d4⟩) (BZ ⟨c9, d3⟩)))) fun u v huv hs => d5 (c3 ++ Mm) Ml c2 (c7 a d4) (c7 b d3) u v 6 huv
      (by(hv h1 := d5 c3 Mf (Mm ++ Ml ++ c2) (c6 a d0) (c6 b c9) u v 6 huv (by(so [A5] at hs ⊢; ex (B0 u v 6 1).trans
      hs)); so [A5] at h1 ⊢; ex h1))
private theorem b4_step (i B4 : ℕ) : 2 * B4 + 2 * (B4 / 2 ^ (i + 2)) ≤ 3 * B4 := by(hv h4 : 4 ≤ 2 ^ (i + 2) := by(smu
 zpr (CC 1) (CE 2 i)); hv hm := zlt (zml (B4 / 2 ^ (i + 2)) h4) (Nat.div_mul_le_self B4 (2 ^ (i + 2))); rw [show 3 * B4
 = 2 * B4 + B4 from by(nth_rw 3 [← nom B4]; rw [← nam])]; ex zal (zlt (CX (BP 2 _)) (zlt (zml (B4 / 2 ^ (i + 2)) (zbl :
 2 ≤ 4)) hm)) _)
private theorem b1 {i j z B4 N4 Btop : ℕ} (hzp : 1 ≤ z) (_hB4p : 1 ≤ B4) (hS4r : 2 ^ C7 (i + 2) 1 * N4 = z * B4) (hSba
 : 6 * z ≤ ackP (i + 3) (2 * (j + 1) + 2)) (hSta : 6 * Btop ≤ ackP (i + 2) (2 * N4 + 2)) (hB4b : 4 * B4 ≤ ackP (i + 2)
 (z + 2)) : 6 * (Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) * z) ≤ ackP (i + 3) (2 * (j + 2) + 2) := by(let w1 := ackP (i
 + 3) (2 * j + 4); let w2 := ackP (i + 3) (2 * j + 5); hv hza : 6 * z ≤ w1 := by(dsimp only [w1]; rwa [show 2 * (j + 1)
 + 2 = 2 * j + 4 from by(rw [nma, CF])] at hSba); hv hz3 : z + 3 ≤ w1 := zlt (by(rw [show 6 * z = z + 5 * z
 from by(nth_rw 2 [← nom z]; rw [← nam])]; ex zal (zlt (zbl : 3 ≤ 5 * 1) (zml 5 hzp)) z)) hza; hv hB4a : 4 * B4 ≤ ackP
 (i + 2) (w1 - 1) := zlt hB4b (Bo (i + 2) (CI hz3)); hv hfac := b4_step i B4; hv hw2 : w2 = w1 * ackP (i + 2) (w1 -
 1) := BW (i + 2) (2 * j + 4); hv hw2g : 4 ≤ w2 := by(rw [hw2]; ex zlt (zbl : 4 ≤ 2 * 2) (zmm (C3 _ _) (C3 _ _)));
 hv hN4 : N4 ≤ z * B4 := by(rw [Ak] at hS4r; ex hS4r ▸ zlm N4 (zop (i + 2) 2 (CC 1))); hv h6N4 : 6 * N4 ≤ w2 := by(rw
 [hw2]; ex zlt (zlt (zml 6 hN4) by(rw [← nms]; ex zml (6 * z) (zlm B4 (zbl : 1 ≤ 4)))) (zmm hza hB4a)); hv h3Bz : 3 *
 B4 * z ≤ w2 := by(rw [hw2]; ex zlt (show 3 * B4 * z ≤ (6 * z) * (4 * B4) from by(rwac (6 * z) * (4 * B4) => (6 *
 4) * B4 * z; ex zmr z (zmr B4 (zbl)))) (zmm hza hB4a)); hv h2N4 : 2 * N4 + 3 ≤ w2 := by(rc Nat.eq_zero_or_pos N4 with
 rfl | hNp; { ex zlt (zbl : 3 ≤ 4) hw2g }; ex zlt (by(rw [show 6 * N4 = 2 * N4 + 4 * N4 from by(rw [← nam])]; ex zal
 (zlt (zbl : 3 ≤ 4 * 1) (zml 4 hNp)) _)) h6N4); hv hBta : 6 * Btop ≤ ackP (i + 2) (w2 - 1) := zlt hSta (Bo (i + 2) (CI
  h2N4)); rw [show 2 * (j + 2) + 2 = (2 * j + 5) + 1 from by(rw [nma, CF]), BW, rfa 6 * (Btop * (2 * B4 + 2 * (B4 / 2 ^
  (i + 2))) * z) = ((2 * B4 + 2 * (B4 / 2 ^ (i + 2))) * z) * (6 * Btop)]; ex zlt (zmr _ (zmr z hfac)) (zmm h3Bz hBta))
private theorem p5_j4 : ∀ k, 2 * k + 5 ≤ 3 ^ (k + 2)
 | 0 => zbl
 | n + 1 => by(rw [show n + 1 + 2 = (n + 2) + 1 from by rfl, BL, nma, nmo, Ce (2 * n) 2 5]; ex zlt (CB (p5_j4 n) (zbl :
  2 ≤ 4)) (by(rw [show 3 ^ (n + 2) * 3 = 3 ^ (n + 2) + 2 * 3 ^ (n + 2) from by(nth_rw 2 [← nom (3 ^ (n + 2))]; rw [←
   nam, BP])]; ex zal (zlt (zbl : 4 ≤ 2 * 3 ^ 2) (zml 2 (zpr (CC 2) (CE 2 n)))) _)))
private theorem p5_hk : ∀ k, k + 3 ≤ 2 ^ (k + 2)
 | 0 => zbl
 | n + 1 => by(rw [show n + 1 + 2 = (n + 2) + 1 from by rfl, BL]; ex zlt (zar (p5_hk n) 1) (by(rw [BP _ 2, ntm]; ex zal
  (zop (n + 2) 2 (CC 1)) _)))
/-- Pettie (2015) §6 Lemmas 6.1 & 6.2 full structural invariant for `pettieS5 i j` (`i, j ≥ 1`). -/
theorem pettieS5_props : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j → let S := pettieS5 i j
 let B := (pettieS5BN i j).1; let N := (pettieS5BN i j).2; (C5 S) = B ∧ 1 ≤ B ∧ 1 ≤ N ∧ Br S ∧ CA 5 (Bu S) ∧
  NoBaBracketBa S ∧ (∀ b ∈ S, C5 b ≤ j) ∧ (∀ x ∈ (Bu S), x < N) ∧ (∀ x < N, S.flatten.count x = pettieMu5 i) ∧ j * B ≤
  pettieXi i * N ∧ 6 * B ≤ ackP (i + 1) (2 * j + 2)
 | 0, _, hi, _ => Ck hi (Cb _)
 | 1, j, _, hj => by(so [pettieS5, pettieS5BN];
 ob ⟨hl, hBp, hNp, hnd, ha4, hnb, hw, hap, hc, hr, _⟩ := nivEven_props 1 1 j hj; rf ⟨hl, hBp, hNp, hnd, fun a b hab
  hs => ha4 a b hab ((B0 a b 6 1).trans hs), hnb (le_refl 1), fun b hb => (hw b hb).le, hap, fun x hx => by(simpa [rf0
  pettieMu5 1 = 2, Ak] using hc x hx), by(rwf pettieXi 1 => 6; so [Ak, Co] at hr; ex hr ▸ zmr _ (zbl : 2 ≤ 6)), ?_⟩; rw
  [show 2 * j + 2 = (2 * j + 1) + 1 from by(rfl), BW 1 (2 * j + 1)]; hv hge : j + 2 ≤ ackP 2 (2 * j + 1) -
  1 := by(hv hak := Bb (zbl : 0 ≤ 2) (2 * j + 1); rw [C8] at hak; hv hj2 : j + 3 ≤ 4 * 2 ^ (2 * j) := by(rw [show 4 * 2
  ^ (2 * j) = 2 ^ (2 * j) + 3 * 2 ^ (2 * j) from by(nth_rw 2 [← nom (2 ^ (2 * j))]; rw [← nam])]; ex CB (zlt (zlm j
  (zbl : 1 ≤ 2)) (x4 (2 * j))) (zlt (zbl : 3 ≤ 3 * 1) (zml 3 (zop (2 * j) 2 (CC 1))))); ex CI (zlt hj2 (by(rw [show 2 ^
  (2 * j + 2) = 4 * 2 ^ (2 * j) from by(rw [Bx, BP])] at hak; ex hak)))); ex zlt (zmr _ (zbl : 6 ≤ 2 * 4)) (zlt (by(rw
  [nms]; ex zml 2 (k8.1 1 j hj))) (zmm (C3 2 (2 * j + 1)) (Bo 1 hge))))
 | _ + 2, 0, _, hj => Ck hj (Cb _)
 | i + 2, 1, _, _ => by(let μ := pettieMu5 (i + 2);
 have hμe : μ = (2 * i + 1) * 2 ^ (i + 2) + 4 := by(ds [μ, pettieMu5]; rw [show 2 * (i + 2) - 3 = 2 * i + 1 from by(rw
  [nma]; ex D1 (zbl : 3 ≤ 4) (2 * i))]); ob ⟨hl, hnd, ha, hnb, hw, hap, hc⟩ := r6 μ; so [pettieS5, pettieS5BN]; rf ⟨hl,
  show 1 ≤ μ from hμe ▸ CE 1 _, le_refl 1, hnd, ha 5, hnb, fun b hb => (hw b hb).le, hap, hc, ?_, ?_⟩; R(so [nom, nmo];
 change μ ≤ 3 ^ (i + 2) * 2 ^ C7 (i + 3) 2; hv hch : i + 3 ≤ C7 (i + 3) 2 := by(have := x7 (i + 3); rwf i + 3 - 1 => i
  + 2 at this; ex CO (by(rw [this, BP]; ex zml (i + 3) (CE 2 i))) (zbt)); hv h3 : 2 * i + 5 ≤ 3 ^ (i + 2) := by(ex
  p5_j4 i); hv n8 := zop (i + 2) 2 (CC 1); rw [hμe]; ex zlt (show (2 * i + 1) * 2 ^ (i + 2) + 4 ≤ (2 * i + 5) * 2 ^ (i
  + 2) from by(rw [← CF (2 * i) 1 4, nam (2 * i + 1) 4]; ex zal (zml 4 n8) _)) (zmm h3 (zpr (CC 1) (zlt (CG (i + 2) 1)
  hch)))); R(hv j2 : 2 * i + 5 ≤ 2 ^ (i + 3) := by(hv hi3 := p5_hk i; hv hpow : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := by(rw
  [BL, BP]); ex zlt (zal (CL 5) (2 * i)) (by(rw [ntm i, rfa i + i + 6 = (i + 3) + (i + 3), hpow, ntm]; ex CB hi3
  hi3))); have hμl : 6 * μ ≤ 2 ^ (2 * i + 8) := by(hv n8 := zop (i + 2) 2 (CC 1); rw [show 2 ^ (2 * i + 8) = 8 * (2 ^
  (i + 3) * 2 ^ (i + 2)) from by(rw [show 2 * i + 8 = (i + 3) + (i + 2) + 3 from by(rw [ntm]; ac), Bx, Bx, rf0 2 ^ 3 =
  8]; ac)]; ex zlt (by(rw [hμe, ← CF (2 * i) 1 4, nam (2 * i + 1) 4, nma 8, ← nms 8 4, nma 6]; ex CB (zmr _ (zbl : 6 ≤
  8)) (zlt (zbl : 6 * 4 ≤ 32 * 1) (zml 32 n8)))) (zml 8 (zmr _ j2))); hv p2 : 2 * i + 8 ≤ 2 ^ (i + 5) := by(hv h4 : 4 ≤
  2 ^ (i + 2) := by(smu zpr (CC 1) (CE 2 i)); rw [rf0 i + 5 = (i + 2) + 3, Bx, BP (2 ^ (i + 2)) (2 ^ 3), show 8 * 2 ^
  (i + 2) = 2 * 2 ^ (i + 2) + 6 * 2 ^ (i + 2) from by(rw [rf0 (8 : ℕ) = 2 + 6, nam])]; ex zlt (by(sp [nma])) (CB (zml 2
  (x4 (i + 2))) (zlt (zbl : 4 ≤ 6 * 4) (zml 6 h4)))); ex zlt hμl (zlt (o3 (i + 1) (2 * i + 8) p2) (Bo (i + 3) (zbl : 2
  ≤ 4)))))
 | i + 2, j + 2, _, _ => by(ob ⟨e8, c4, hSbNp, e6, n1, e7, k2, e9, n0, e5, d3⟩ := pettieS5_props (i + 2) (j + 1) (CC _)
  (CC _); let h6 := pettieS5 (i + 2) (j + 1); let z := (pettieS5BN (i + 2) (j + 1)).1;
  let c2 := (pettieS5BN (i + 2) (j + 1)).2; ob ⟨n3, h0, g2, f1, n5, _, n2, c9, g1, c6, n4⟩ := nivEven_props 1 (i + 2) z
   c4; let S4 := nivEven 1 (i + 2) z; let B4 := (nivEvenBN 1 (i + 2) z).1; let N4 := (nivEvenBN 1 (i + 2) z).2; hv p1 :
   N4 = z * (B4 / 2 ^ (i + 2)) := by(ob ⟨q, hq⟩ := n4 rfl; change B4 = 2 ^ (i + 2) * q at hq; hv hp : 0 < 2 ^ (i +
   2) := By (CC 1); rw [show B4 / 2 ^ (i + 2) = q from by(rw [hq, Nat.mul_div_cancel_left q hp])]; rw [Ak] at c6;
   change 2 ^ (i + 2) * N4 = z * B4 at c6; ex Nat.eq_of_mul_eq_mul_left hp by(rw [c6, hq]; ac_rfl)); ob ⟨e3, c8, c3,
   e2⟩ := b8 (Q := B4 / 2 ^ (i + 2)) c4; rw [← p1] at e3 c8 c3 e2; let Sm := chunkedS2 z N4; ob ⟨j5, d9, hStNp, c7, j7,
   d7, d6, d8, j6, d5, d1⟩ := pettieS5_props (i + 1) N4 (CC _) g2; let h5 := pettieS5 (i + 1) N4;
  let c5 := (pettieS5BN (i + 1) N4).1; let c1 := (pettieS5BN (i + 1) N4).2; let d4 := composeBlocks3 h5 S4 Sm S4; hv n7
   : C5 (firstAppearOrder (Bu S4)) = N4 := o4 c9 fun x hx => DA by(rw [g1 x hx]; ex By (CC 1)); ob ⟨_, _, _, hg4m,
   hg4a, hg4c⟩ := g4 N4; hv n6 : C5 (firstAppearOrder (Bu Sm)) = N4 := o4 (fun x hx => by(rw [c3] at hx; ex hg4a x hx))
   (fun x hx => by(rw [c3]; ex DA by(rw [hg4c x hx]; ex CC 1))); hv f2 : ∀ x ∈ (Bu S4), S4.flatten.count x = 2 ^ (i +
   2) := fun x hx => by(simpa [Ak] using g1 x (c9 x hx)); hv e4 : ∀ x ∈ (Bu Sm), Sm.flatten.count x = 2 := fun x hx =>
   by(rw [c3] at hx ⊢; ex hg4c x (hg4a x hx)); hv j1 : 2 ≤ pettieMu5 (i + 1) := by(unfold pettieMu5; si;
  { ex le_refl 2 }; { ex zlt (zbl : 2 ≤ 4) (CE 4 _) });
  hv j0 : 2 * (pettieMu5 (i + 1) - 2) + 2 * 2 ^ (i + 2) = pettieMu5 (i + 2) := by( unfold pettieMu5; sor [show ¬ i + 2
   ≤ 1 from znle rfl]; bc p0 : i = 0; E(sb p0; rfl); hv hi1 : 1 ≤ i := Cd p0; sor [show ¬ i + 1 ≤ 1 from fun h => p0
   (Cg (Cw h))]; hv h2i_eq : (2 * i - 1) + 2 = 2 * i + 1 := by(rw [rf0 2 = 1 + 1, ← CF, CH (zlt (zbl : 1 ≤ 2 * 1) (zml
   2 hi1))]); rw [rf0 2 * (i + 1) - 3 = 2 * i - 1, show 2 * (i + 2) - 3 = 2 * i + 1 from by(rw [nma]; ex D1 (zbl : 3 ≤
   4) (2 * i)), rf0 (2 * i - 1) * 2 ^ (i + 1) + 4 - 2 = (2 * i - 1) * 2 ^ (i + 1) + 2, nma, show 2 * ((2 * i - 1) * 2 ^
   (i + 1)) = (2 * i - 1) * 2 ^ (i + 2) from by(rw [rf0 i + 2 = (i + 1) + 1, BL _ (i + 1)]; ac_rfl), ← h2i_eq, nam];
   ac_rfl); ob ⟨d2, e0, j8, e1, j9⟩ := b3 e8 n3 f1 n2 e3 c8 e2 j5 c7 d6 d8 j6 n7 n6 f2 e4 j1 j0; hv k1 : CA 5 (Bu
   d4) := a9 n5 by(rw [c3]; ex (g4 N4).2.2.1) c7 j7 d7 d6 n7 n6; hv d0 := m4 (s := 5) (zbl : 4 ≤ 5) e0 k1 e1 j8 j9 e6
   n1 e7 e9 n0; let h := c5 * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))); hv n9 : pettieS5 (i + 2) (j + 2) = shuffleBlocks c1 c2
   d4 h6 := by(so [pettieS5, h6, z, c2, S4, N4, Sm, h5, c1, d4]); hv h8 : (pettieS5BN (i + 2) (j + 2)).1 = h *
   z := by(so [pettieS5BN, z, B4, N4, c5, h]); hv h7 : (pettieS5BN (i + 2) (j + 2)).2 = c1 + h * c2 := by(so
   [pettieS5BN, z, c2, B4, N4, c5, c1, h]); rw [n9]; rf ⟨by(rw [d0.1, d2, e8, h8]), by(rw [h8]; ex Bz (Bz d9 (BE (Bz
   (CC 1) h0) (CG _ _))) c4), by(rw [h7]; ex zlt hStNp (CG _ _)), d0.2.1, d0.2.2.1, d0.2.2.2.1, d0.2.2.2.2.2.2.2 (j +
   1) k2, by(rw [h7]; dsimp only [h]; rw [← d2]; ex d0.2.2.2.2.1), by(rw [h7]; dsimp only [h]; rw [← d2]; ex
   d0.2.2.2.2.2.1), ?_, by(rw [h8]; ex b1 c4 h0 c6 d3 d1 (k8.1 (i + 2) z c4))⟩; rw [h8, h7]; hv h9 : pettieXi (i + 2) =
   3 * 2 ^ (i + 2) * pettieXi (i + 1) := by(unfold pettieXi; rw [BL 3 (i + 1), Am (i + 1 + 1) 1, Ak, rf0 i + 1 + 1 = i
   + 2, Bx 2 (i + 2)]; ac_rfl); hv j3 := b4_step i B4; hv h1 : h * z ≤ pettieXi (i + 2) * c1 := by( rw [Ak] at c6;
   change 2 ^ (i + 2) * N4 = z * B4 at c6; hv ha := zmr z (zml c5 j3); rw [show c5 * (3 * B4) * z = 3 * 2 ^ (i + 2) *
   (N4 * c5) from
     by rw [show c5 * (3 * B4) * z = 3 * c5 * (z * B4) from by ac_rfl, ← c6]; ac_rfl] at ha;
    rw [h9, nms (3 * 2 ^ (i + 2)) (pettieXi (i + 1)) c1]; ex zlt ha (zml _ d5)); hv h2 : (j + 1) * (h * z) ≤ pettieXi
     (i + 2) * (h * c2) := by(rw [Nat.mul_left_comm _ h]; rw [Nat.mul_left_comm (pettieXi (i + 2))]; ex zml h e5); rw
     [nam (j + 1) 1, nom, CD, nma]; ex CB h1 h2)
private theorem u5 {s shift c_mul k₀ : ℕ} (hs : 1 ≤ s) (c1 f : ℕ → ℕ) (c9 : ∀ {a b}, a ≤ b → f a ≤ f b) (c5 : ∀ k ≥ k₀,
 1 ≤ c1 k) (d0 : ∀ M : ℕ, ∃ k ≥ k₀, M < c1 k) (d2 : ∀ k ≥ k₀, 2 * c1 k ≤ ackP (k + shift) 2) (d1 : ∀ k ≥ k₀, f k * c1 k
 ≤ c_mul * B1 s (c1 k)) : ∀ n ≥ c1 k₀, f (Av (2 * n) - (shift + 2)) * n ≤ 2 * c_mul * B1 s n := by
 it n hn; classical
 hv c3 : ∃ k, k₀ ≤ k ∧ n < c1 k := d0 n; let kh := Nat.find c3; hv c4 : k₀ ≤ kh ∧ n < c1 kh := Nat.find_spec c3;
  hv hgt : k₀ < kh := by(bn hle; hv heq : kh = k₀ := CV (CP hle) c4.1; rw [heq] at c4; eK hn (CK c4.2));
  let k := kh - 1; hv c2 : k₀ ≤ k := CI hgt; hv c8 : c1 k ≤ n := by(bn hg; ex Nat.find_min c3 (Nat.sub_lt (Ca (Cn k₀)
   hgt) (CC 0)) ⟨c2, CQ hg⟩); hv d4 : 2 * n ≤ ackP (k + 1 + shift) 2 := by(hv h := d2 kh c4.1; rw [show k + 1 + shift =
   kh + shift from by(rw [CH (zlt (DI (Cn _)) hgt)])]; ex zlt (zml 2 c4.2.le) h); hv hia : Av (2 * n) ≤ k + shift +
   2 := by(hv h := (invAck_le_succ_iff (2 * n) (k + 1 + shift)).mpr d4; rwa [rfa k + 1 + shift + 1 = k + shift + 2]
   at h); let q := n / c1 k; hv c6 : 1 ≤ q := Nat.div_pos c8 (c5 k c2); hv d3 : n ≤ 2 * (q * c1 k) := by(hv hr := D0 n
   (c1 k); hv hm := Nat.mod_lt n (c5 k c2); hv c7 := zlm (c1 k) c6; dsimp only [q] at c7 ⊢; rw [BP] at hr; nth_rw 1 [←
   hr]; rw [ntm]; ex zal (zlt hm.le c7) (n / c1 k * c1 k)); hv hk_sub : Av (2 * n) - (shift + 2) ≤ k := by(rw
   [Nat.sub_le_iff_le_add, ← CF]; ex hia); hv ha := zmm (c9 hk_sub) d3; rwac f k * (2 * (q * c1 k)) => 2 * q * (f k *
   c1 k) at ha; hv hb := zlt ha (zml _ (d1 k c2)); rw [rfa 2 * q * (c_mul * B1 s (c1 k)) = 2 * c_mul * (q * B1 s (c1
   k))] at hb; ex zlt hb (zml _ (dsLambda_mul_le hs (c1 k) (Nat.div_mul_le_self n (c1 k))))
private theorem a3 {s N : ℕ} {B : LL ℕ} (c1 : Br B) (ha : CA s (Bu B)) (c2 : ∀ x ∈ (Bu B), x < N) : C5 (Bu B) ≤ B1 s N
 + (C5 B - 1) := by(hv h1 := b0 B c1; hv h2 := x2 (An ha) (S := Finset.range N) fun x hx => Finset.mem_range.mpr (c2 x
 ((compressAdj_sublist (Bu B)).subset (DT hx))); rw [Finset.card_range] at h2; ex zlt h1 (zar h2 _))
private theorem t7 : ∀ (t k m : ℕ), 1 ≤ m → m ≤ (nivEvenBN t k m).2
 | 0, _, _, _ => by(sp [nivEvenBN])| _ + 1, 0, _, _ => by(sp [nivEvenBN])
 | _ + 1, _ + 1, 0, hm => Ck hm (Cb _) | _ + 1, _ + 1, 1, _ => by(sp [nivEvenBN])
 | t + 1, k + 1, m + 2, _ => by(let f := (nivEvenBN (t + 1) (k + 1) (m + 1)).1;
 let N0 := (nivEvenBN (t + 1) (k + 1) (m + 1)).2; let Bmid := (nivEvenBN t k f).1; let g := (nivEvenBN t k f).2;
  let Btop := (nivEvenBN (t + 1) k g).1; let Ntop := (nivEvenBN (t + 1) k g).2; hv h0 := nivEven_props (t + 1) (k + 1)
  (m + 1) (CC _); hv hm := nivEven_props t k f h0.2.1; hv ht := nivEven_props (t + 1) k g hm.2.2.1; hv h0g : m + 1 ≤
  N0 := t7 (t + 1) (k + 1) (m + 1) (CC _); hv hNe : (nivEvenBN (t + 1) (k + 1) (m + 2)).2 = Ntop + Btop * Bmid *
  N0 := by(so [nivEvenBN, f, N0, Bmid, g, Btop, Ntop]); hv hmul : N0 ≤ Btop * Bmid * N0 := zlm N0 (Bz ht.2.1 hm.2.1);
  hv hNp : 1 ≤ Ntop := ht.2.2.1; rw [hNe]; ex zlt (zar h0g 1) (by(rw [CD _ 1]; ex CB hNp hmul)))
/-- Nivasch (2010) §7 (`doi:10.1145/1706591.1706597`): even-order lower bound `n * 2^{C(α(2n)-4, t)} ≤ 4 * λ_{2t+2}(n)`.
-/
theorem nivasch10_even_order_lower (t : ℕ) (ht : 1 ≤ t) : ∃ N₀ : ℕ, ∀ n ≥ N₀, n * 2 ^ C7 (Av (2 * n) - 4) t ≤ 4 * B1
 (2 * t + 2) n := by
 let Nseq : ℕ → ℕ := fun k => (nivEvenBN t k 2).2; let f : ℕ → ℕ := fun k => 2 ^ C7 k t
 hv hNu : ∀ M : ℕ, ∃ k ≥ 1, M < Nseq k := fun M => by
  rf ⟨t + M + 1, CE 1 _, ?_⟩; ob ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (CH ht).symm⟩; let k := t' + 1 + M
  hv hch : M + 1 ≤ C7 (k + 1) (t' + 1) := by
   hv ha : ∀ r : ℕ, r + 1 ≤ C7 (t' + 1 + r) (t' + 1) := fun r => by induction r with
   | zero => simp
   | succ r ih => E(rw [rfa t' + 1 + (r + 1) = (t' + 1 + r) + 1, Am]; so [B2]; rw [show r + 1 + 1 = 1 + (r + 1) from CD
    (r + 1) 1]; ex CB (Nat.choose_pos (zlt (CL t') (CG (t' + 1) r))) ih)
   hv h1 := ha (M + 1); rw [show t' + 1 + (M + 1) = k + 1 from by(ds [k]; ac_rfl)] at h1; ex Nat.le_of_succ_le h1
  let f1 := (nivEvenBN (t' + 1) (k + 1) 1).1; let g1 := (nivEvenBN t' k f1).2; let Ntop := (nivEvenBN (t' + 1) k g1).2;
  hv hf1 : f1 = 2 ^ C7 (k + 1) (t' + 1) := by(so [f1, nivEvenBN]); hv hfp : 1 ≤ f1 := by(rw [hf1]; ex zop _ 2 (CC 1));
  hv hg1 := t7 t' k f1 hfp; hv hnt := t7 (t' + 1) k g1 (zlt hfp hg1); hv hNe : Nseq (k + 1) = Ntop + (nivEvenBN (t' +
   1) k g1).1 * (nivEvenBN t' k f1).1 * (nivEvenBN (t' + 1) (k + 1) 1).2 := by(dsimp only [Nseq, f1, g1, Ntop];
   conv_lhs => rw [nivEvenBN]); hv h1 := x4 (C7 (k + 1) (t' + 1)); rw [hNe]; ex BE (zlt hch h1 : M + 1 ≤ 2 ^ C7 (k + 1)
   (t' + 1)) (zlt (hf1 ▸ hg1) (zlt hnt (CG Ntop _)))
 hv hNa : ∀ k ≥ 1, 2 * Nseq k ≤ ackP (k + 2) 2 := fun k _ => by(hv hrel := (nivEven_props t k 2 (CC
  1)).2.2.2.2.2.2.2.2.2.1; hv h4B := k8.2 t k 2 (CC 1); hv h2N : 2 * Nseq k ≤ 4 * (nivEvenBN t k
  2).1 := by(hv h1 := zlm (Nseq k) (zop (C7 k t) 2 (CC 1)); dsimp only [Nseq] at h1 ⊢; rw [hrel] at h1; ex zlt (zml 2
  h1) (CX (nms 2 2 _).symm)); hv h5 : ackP (k + 1) 5 ≤ ackP (k + 2) 2 := by(rw [BW (k + 1) 1, BR (k + 2)]; hv h16 : 16
  ≤ 2 ^ (k + 2 + 2) := by(smu zpr (CC 1) (CE 4 k : 4 ≤ k + 2 + 2)); ex zlt (Bo (k + 1) (CI (zlt (zbl : 6 ≤ 16) h16)))
  (zlm _ (zlt (zbl : 1 ≤ 16) h16))); ex zlt h2N (zlt h4B h5))
 hv hNl : ∀ k ≥ 1, f k * Nseq k ≤ 2 * B1 (2 * t + 2) (Nseq k) := fun k _ => by
  ob ⟨hl, _, _, hnd, ha, _, hw, hap, _, hr, _⟩ := nivEven_props t k 2 (CC 1)
  hv hfl : C5 (Bu (nivEven t k 2)) = 2 * (nivEvenBN t k 2).1 := by
   rw [← hl]; generalize nivEven t k 2 = L at hw; induction L with | nil => simp | cons b bs ih => R(sp [hw b B7, ih fun
    x hx => hw x (Ae _ hx)]; rw [nma, nmo, CD])
  hv hbl := a3 hnd ha hap; rw [hfl, hl] at hbl; change 2 ^ C7 k t * (nivEvenBN t k 2).2 ≤ 2 * B1 (2 * t + 2) (nivEvenBN
   t k 2).2; nth_rw 1 [ntm] at hbl; hv hle1 : (nivEvenBN t k 2).1 ≤ B1 (2 * t + 2) (nivEvenBN t k 2).2 := Cc (zlt hbl
   (zal (CM _ 1) _) : (nivEvenBN t k 2).1 + (nivEvenBN t k 2).1 ≤ B1 (2 * t + 2) (nivEvenBN t k 2).2 + (nivEvenBN t k
   2).1); rw [hr]; ex zml 2 hle1
 rf ⟨Nseq 1, fun n hn => ?_⟩; simpa [f, BP] using u5 (s := 2 * t + 2) (shift := 2) (c_mul := 2) (k₀ := 1) (CC _) Nseq f
  (fun h => zpr (CC 1) (Ad t h)) (fun k _ => (nivEven_props t k 2 (CC 1)).2.2.1) hNu hNa hNl n hn
/-- Tight order-4 asymptotic `λ_4(n) = Θ(n · 2^{α(n)})` (Agarwal–Sharir–Shor '89, Nivasch '10, Pettie '15). -/
theorem lambda4_theta : ∃ N₀ : ℕ, ∀ n ≥ N₀, n * 2 ^ Av (2 * n) ≤ 64 * B1 4 n ∧ B1 4 n ≤ 2336 * n * 2 ^ Av (2 *
 n) := by(ob ⟨N₁, c1⟩ := nivasch10_even_order_lower 1 (le_refl 1); rf ⟨max N₁ (ackP 3 2 + 1), fun n hn => ⟨?_,
 agarwal_sharir_shor_lambda4_upper n⟩⟩; hv hn2 : ackP 3 2 < 2 * n := BE (Nat.lt_of_succ_le (le_trans (le_max_right N₁
 _) hn)) (zlm n (zbl : 1 ≤ 2)); hv hia4 : 4 ≤ Av (2 * n) := by(bn hlt; hv hle3 : Av (2 * n) ≤ 3 := Cz (CQ hlt);
 hv h1 := (invAck_le_succ_iff (2 * n) 2).mp hle3; hv h2 := Bb (zbl : 2 ≤ 3) 2; eK hn2 (Cj (zlt h1 h2))); hv h := c1 n
 (le_trans (le_max_left _ _) hn); rw [Ak] at h; hv hp : 2 ^ Av (2 * n) = 16 * 2 ^ (Av (2 * n) - 4) := by(nth_rw 1 [← CH
 hia4]; rw [Bx, BP]); rw [hp]; have := zml 16 h; rw [rfa n * (16 * 2 ^ (Av (2 * n) - 4)) = 16 * (n * 2 ^ (Av (2 * n) -
 4)), show 64 * B1 4 n = 16 * (4 * B1 4 n) from by(rw [← nms])]; ex this)
private theorem b7 : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j → (pettieS5BN i j).1 ≤ (pettieS5BN i (j + 1)).1
 | 0, _, hi, _ => Ck hi (Cb _)
 | 1, j, _, hj => by cases j with | zero => eK hj (Cb _) | succ j' => E(hv hBe : (pettieS5BN 1 (j' + 2)).1 = (nivEvenBN
   1 0 (nivEvenBN 1 1 (j' + 1)).1).1 * 2 * (nivEvenBN 1 1 (j' + 1)).1 := by(so [pettieS5BN, nivEvenBN]);
    hv hpos := (nivEven_props 1 0 (nivEvenBN 1 1 (j' + 1)).1 (nivEven_props 1 1 (j' + 1) (CC _)).2.1).2.1; rw [hBe,
    pettieS5BN]; ex zlm _ (Bz hpos (CC 1)))
 | i + 2, j, _, hj => by cases j with | zero => eK hj (Cb _) | succ j' => E(let z := (pettieS5BN (i + 2) (j' + 1)).1;
  let B4 := (nivEvenBN 1 (i + 2) z).1; let N4 := (nivEvenBN 1 (i + 2) z).2; let Btop := (pettieS5BN (i + 1) N4).1;
   hv h4 := nivEven_props 1 (i + 2) z (pettieS5_props (i + 2) (j' + 1) (CC _) (CC _)).2.1; hv ht := pettieS5_props (i +
   1) N4 (CC _) h4.2.2.1; rw [show (pettieS5BN (i + 2) (j' + 2)).1 = Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) * z
   from by(so [pettieS5BN, z, B4, N4, Btop])]; ex zlm z (Bz ht.2.1 (BE (Bz (CC 1) h4.2.1) (CG _ _))))
private theorem lam5_ha : ∀ n : ℕ, n * n + 2 * n + 2 ≤ 2 ^ (n + 4)
 | 0 => zbl | 1 => zbl
 | m + 2 => by(let k := m + 1; hv h1 : 1 ≤ k * k := Bz (CC m) (CC m); hv h2 : (k + 1) * (k + 1) + 2 * (k + 1) + 2 ≤ 2 *
  (k * k + 2 * k + 2) := by(rw [nam k 1, nma k, nom, nmo, nma 2, rf0 2 * 1 = 2, ntm (k * k + 2 * k + 2)]; rwac k * k +
   k + (k + 1) + (2 * k + 2) + 2 => (k * k + 2 * k + 2) + (k + k + 2 + 1); rw [rfa k * k + 2 * k + 2 + (k * k + 2 * k +
   2) = (k * k + 2 * k + 2) + (2 * k + 2 + k * k), ← ntm k]; ex zal (zal h1 _) _); rw [rf0 m + 2 + 4 = (k + 4) + 1, BL,
   BP (2 ^ (k + 4)) 2]; ex zlt h2 (zml 2 (lam5_ha k)))
/-- Pettie (2015) Thm 1.2 & §6 (`doi:10.1145/2794075`): order-5 lower bound `n α(2n) 2^{α(2n)} ≤ 128 λ_5(n)`. -/
theorem pettie15_lambda5_lower : ∃ N₀ : ℕ, ∀ n ≥ N₀, n * Av (2 * n) * 2 ^ Av (2 * n) ≤ 128 * B1 5 n := by
 let Nseq : ℕ → ℕ := fun i => (pettieS5BN i (pettieXi i)).2; let f : ℕ → ℕ := fun i => i * 2 ^ i; hv hxip : ∀ i : ℕ, 1
  ≤ pettieXi i := fun _ => Bz (By (CC 2)) (By (CC 1));
  hv hBN : ∀ i ≥ 3, (pettieS5BN i (pettieXi i)).1 ≤ Nseq i := fun i hi => CO (pettieS5_props i (pettieXi i) (zlt (zbl :
   1 ≤ 3) hi) (hxip i)).2.2.2.2.2.2.2.2.2.1 (hxip i)
 hv hBm : ∀ i ≥ 2, pettieMu5 i ≤ (pettieS5BN i (pettieXi i)).1 := fun i hi => by
  hv hm : ∀ j, 1 ≤ j → (pettieS5BN i 1).1 ≤ (pettieS5BN i j).1 := fun j hj => by
   induction j with
   | zero => eK hj (Cb _)
   | succ j ih => cases j with
    | zero => ex le_refl _ | succ j' => ex zlt (ih (CC _)) (b7 i (j' + 1) (zlt (CL 1) hi) (CC _))
  hv hb : (pettieS5BN i 1).1 = pettieMu5 i := by(obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, (CH hi).symm⟩; so
   [pettieS5BN]); rw [← hb]; ex hm (pettieXi i) (hxip i)
 hv hNu : ∀ M : ℕ, ∃ i ≥ 3, M < Nseq i := fun M => ⟨M + 3, CE 3 M, by(hv h1 : 2 ^ (M + 3) ≤ pettieMu5 (M +
  3) := by(unfold pettieMu5; sor [show ¬ M + 3 ≤ 1 from znle rfl]; ex zlt (zlm _ (CI (by(rw [nma]; ex CE 4 _)))) (CG _
  4)); ex BE (BE (Nat.lt_add_of_pos_right (CC 2)) (x4 (M + 3))) (zlt h1 (zlt (hBm _ (CE 2 _)) (hBN _ (CE 3 M)))))⟩
 hv hNa : ∀ i ≥ 3, 2 * Nseq i ≤ ackP (i + 3) 2 := fun i hi => by
  hv hi1 : 1 ≤ i := zlt (zbl : 1 ≤ 3) hi; ob ⟨hl, _, _, _, _, _, hw, hap, hc, _, hack⟩ := pettieS5_props i (pettieXi i)
   hi1 (hxip i)
  hv hfl : (pettieS5 i (pettieXi i)).flatten.length ≤ pettieXi i * (pettieS5BN i (pettieXi i)).1 := by
   rw [← hl]; generalize pettieS5 i (pettieXi i) = L at hw; induction L with | nil => simp | cons b bs ih =>
    so [A4, List.length_append, List.length_cons]; rw [nma, nmo, CD (pettieXi i * C5 bs)]; ex CB (hw b
     List.mem_cons_self) (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))
  hv hm2 : 2 ≤ pettieMu5 i := by(unfold pettieMu5; sor [CK (BE (zbt : 1 < 3) hi)]; ex zlt (zbl : 2 ≤ 4) (CE 4 _));
   hv h2N : 2 * Nseq i ≤ pettieXi i * (pettieS5BN i (pettieXi i)).1 := zlt (zmr (Nseq i) hm2 : 2 * Nseq i ≤ pettieMu5 i
   * Nseq i) (by(dsimp only [Nseq]; rw [BP (pettieMu5 i), ← r0 hap hc]; ex hfl));
   hv hxac : 2 * pettieXi i + 3 ≤ ackP (i + 2) 2 := by(hv hch : C7 (i + 1) 2 ≤ i * i := by(have := x7 (i + 1); rw [B6]
    at this; ex CO (by(rw [this]; ex zlt (zmr i (by(rw [ntm]; ex zal hi1 i))) (CX (nms 2 i i)))) (zbt)); hv h3 : 3 ^ i
    ≤ 2 ^ (2 * i) := zlt (zpl (zbl : 3 ≤ 4) i) (by(rw [rf0 (4 : ℕ) = 2 ^ 2, ← Nat.pow_mul])); hv hxp : pettieXi i ≤ 2 ^
    (i * i + 2 * i) := by(unfold pettieXi; rw [CD (i * i), Bx]; ex zmm h3 (zpr (CC 1) hch)); hv h4p : 4 ≤ 2 ^ (i * i +
    2 * i) := by(smu zpr (CC 1) (zlt (zbl : 2 ≤ 2 * 3) (zlt (zml 2 hi) (CE _ _)))); hv h2j3 : 2 * pettieXi i + 3 ≤ 2 ^
    (i * i + 2 * i + 2) := by(rw [Bx]; so [Nat.reducePow]; ex zlt (CB (zml 2 hxp) (zlt (zbl : 3 ≤ 4) h4p)) (by(nth_rw 2
    [← nom (2 ^ (i * i + 2 * i))]; rw [← nam, BP _ 4]; ex zmr _ (zbl : 2 + 1 ≤ 4)))); ex zlt h2j3 (o3 i _ (lam5_ha
    i))); hv hBa : (pettieS5BN i (pettieXi i)).1 ≤ ackP (i + 1) (ackP (i + 2) 2 - 1) := zlt (zlm _ (zbt : 0 < 6)) (zlt
    hack (Bo (i + 1) (CI hxac))); hv hs3 : ackP (i + 2) 3 ≤ ackP (i + 3) 2 := by(rw [BW (i + 2) 1, BR (i + 3)]; hv h32
    : 32 ≤ 2 ^ (i + 3 + 2) := by(smu zpr (CC 1) (CE 5 i : 5 ≤ i + 3 + 2)); ex zlt (Bo (i + 2) (CI (zlt (zbl : 4 ≤ 32)
    h32))) (zlm _ (zlt (zbl : 1 ≤ 32) h32))); ex zlt h2N (zlt (zlt (zmm (zlt (zlm _ (zbl : 1 ≤ 2)) (zlt (CG _ 3) hxac))
    hBa) (BW (i + 1) 2).symm.le) hs3)
 hv hNl : ∀ i ≥ 3, f i * Nseq i ≤ 1 * B1 5 (Nseq i) := fun i hi => by(ob ⟨hl, _, _, hnd, ha, _, _, hap, hc, _,
  _⟩ := pettieS5_props i (pettieXi i) (zlt (zbl : 1 ≤ 3) hi) (hxip i); hv hmg : i * 2 ^ i + 1 ≤ pettieMu5
  i := by(unfold pettieMu5; sor [CK (BE (zbt : 1 < 3) hi)]; ex CB (zmr (2 ^ i) (CI (by(rw [ntm]; ex zal hi i)))) (zbl :
  1 ≤ 4)); hv hmu := zml (Nseq i) hmg; rw [nma, nmo] at hmu; hv hsum : Nseq i * (i * 2 ^ i) + Nseq i ≤ B1 5 (Nseq i) +
  Nseq i := zlt (zlt hmu (by(rw [← r0 hap hc, ← hl]; ex a3 hnd ha hap))) (zal (zlt (CM _ 1) (hBN i hi)) _); dsimp only
  [Nseq, f]; rw [nom, BP]; ex Cc hsum); rf ⟨max (Nseq 3) (ackP 8 2 + 1), fun n hn => ?_⟩; hv hia : 10 ≤ Av (2 *
  n) := by(bn hlt; hv h8 := (invAck_le_succ_iff (2 * n) 8).mp (Cz (CQ hlt)); eK (BE (Nat.lt_of_succ_le (le_trans
  (le_max_right (Nseq 3) _) hn)) (zlm n (zbl : 1 ≤ 2))) (Cj h8)); hv hsc := u5 (s := 5) (shift := 3) (c_mul := 1)
  (k₀ := 3) (CC 4) Nseq f (fun h => zmm h (zpr (CC 1) h)) (fun i hi => (pettieS5_props i (pettieXi i) (zlt (zbl : 1 ≤
  3) hi) (hxip i)).2.2.1) hNu hNa hNl n (le_trans (le_max_left _ _) hn); ds [f] at hsc; hv hp : 2 ^ Av (2 * n) = 32 * 2
  ^ (Av (2 * n) - 5) := by(nth_rw 1 [← CH (zlt (zbl : 5 ≤ 10) hia)]; rw [Bx, BP]); hv hia10 : Av (2 * n) ≤ 2 * (Av (2 *
  n) - 5) := by(rw [Nat.mul_sub, rf0 2 * 5 = 10]; ex CI (by(rw [ntm (invAck (2 * n))]; ex zal hia _))); hv h1 := zmr
  (32 * 2 ^ (Av (2 * n) - 5)) (zml n hia10); rw [hp, rfa n * (2 * (Av (2 * n) - 5)) * (32 * 2 ^ (Av (2 * n) - 5)) = (2
  * 32) * ((Av (2 * n) - 5) * 2 ^ (Av (2 * n) - 5) * n), show 128 * B1 5 n = (2 * 32) * (2 * B1 5 n) from by(rw [←
  nms])] at *; ex zlt h1 (zml 64 hsc)
/-- Pettie (2015) Thm 1.2 (`doi:10.1145/2794075`): exact order-5 asymptotic `λ_5(n) = Θ(n α(n) 2^{α(n)})`. -/
theorem pettie15_thm1_2_lambda5_theta : ∃ (C_lo C_up N₀ : ℕ), 0 < C_lo ∧ 0 < C_up ∧ ∀ n ≥ N₀, n * Av (2 * n) * 2 ^ Av
 (2 * n) ≤ C_lo * B1 5 n ∧ B1 5 n ≤ C_up * n * Av (2 * n) * 2 ^ Av (2 * n) := by(ob ⟨N₁,
 hlb⟩ := pettie15_lambda5_lower; ob ⟨Cu, hCu, hup⟩ := pettie15_thm7_9_lambda5_upper; ex ⟨128, Cu, max N₁ 1, CC _, hCu,
 fun n hn => ⟨hlb n (le_trans (le_max_left _ _) hn), hup n⟩⟩)
/-- Unified higher-order Davenport–Schinzel hierarchy (Agarwal–Sharir–Shor '89, Nivasch '10, Pettie '11/'15, `s ≥ 4`).
-/
theorem agarwal_sharir_shor_nivasch_pettie_general_bounds (s : ℕ) (hs : 4 ≤ s) : let t := (s - 2) / 2
 ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀, n * 2 ^ C7 (Av (2 * n) - 4) t ≤ 4 * B1 s n ∧ B1 s n ≤ C * n *
  (Av (2 * n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ C7 (Av (2 * n) + t + 4) t := by
 dsimp only; set t := (s - 2) / 2; hv ht : 1 ≤ t := Nat.div_pos (CI hs) (CC 1); ob ⟨N₀,
  c3⟩ := nivasch10_even_order_lower t ht; hv hs2 : 2 ≤ s := zlt (zbl : 2 ≤ 4) hs; hv hm_eq : ∀ r, s % 2 = r → (s - 2) %
  2 = r := fun r h => by(nth_rw 1 [← CZ hs2] at h; rw [Nat.add_mod] at h; smu h); bc hev : s % 2 = 0; E(hv h2s : 2 * t
  + 2 = s := by(hv hm := D0 (s - 2) 2; rw [hm_eq 0 hev, Cr] at hm; ex (congrArg (· + 2) hm).trans (CH hs2)); ob ⟨C, hC,
  c2⟩ := agarwal_sharir_shor_pettie_upper.1 t ht; rf ⟨C, N₀, hC, fun n hn => ⟨by(rw [← h2s]; ex c3 n hn), ?_⟩⟩; hv hp :
  1 ≤ (Av (2 * n)) ^ ((t + 1) * (t + 2) / 2) := zop _ _ (invAck_pos _); rw [← h2s]; ex zlt (c2 n) (zlt (zmr _ (nmo (C *
  n)).symm.le) (zmr _ (zml _ hp)))); E(hv h2s : 2 * t + 3 = s := by(hv hm := D0 (s - 2) 2; rw [hm_eq 1 (odd_mod_one
  hev)] at hm; rw [show 2 * t + 3 = 2 * t + 1 + 2 from by(rw [CF]), hm, CH hs2]); ob ⟨C, hC,
  c2⟩ := agarwal_sharir_shor_pettie_upper.2 t ht; ex ⟨C, N₀, hC, fun n hn => ⟨zlt (c3 n hn) (zml 4 (dsLambda_mono_order
  (by(rw [← h2s]; ex CL _)) n)), by(rw [← h2s]; ex c2 n)⟩⟩)
end PNP.DavenportSchinzelHigherOrderPettieCore
