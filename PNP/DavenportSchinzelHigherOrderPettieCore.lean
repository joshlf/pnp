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
set_option autoImplicit false
namespace PNP.DavenportSchinzelHigherOrderPettieCore
open Finset
open scoped BigOperators
open PNP.DavenportSchinzelOrder3HartSharirCore
local syntax "by(" withoutPosition(sepBy1(tactic, ";")) ")" : term
local macro_rules | `(term| by( $ts;* )) => `(term| (by $ts;*))
private abbrev zmar {α : Type*} {a : α} (l₁ : List α) {l₂ : List α} (h : a ∈ l₂) := List.mem_append_right l₁ h
private abbrev zmal {α : Type*} {a : α} {l₁ : List α} (l₂ : List α) (h : a ∈ l₁) := List.mem_append_left l₂ h
local macro "ob " p:Lean.Parser.Tactic.rcasesPatMed " := " t:term : tactic => `(tactic| obtain $p := $t)
private abbrev zpr {a m n : Nat} (ha : 0 < a) (h : m ≤ n) : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha h
local macro "hv " h:ident " : " ty:term " := " t:term : tactic => `(tactic| have $h : $ty := $t)
private abbrev zpl {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := Nat.pow_le_pow_left h n
private abbrev zrm (n : Nat) {m : Nat} (h : 0 < m) : n ≤ n * m := Nat.le_mul_of_pos_right n h
private abbrev zlm (n : Nat) {m : Nat} (h : 0 < m) : n ≤ m * n := Nat.le_mul_of_pos_left n h
private abbrev zsa {α} {l₁ l₂ r₁ r₂ : List α} := @List.Sublist.append α l₁ l₂ r₁ r₂ local notation "lmm" => List.map_map
local macro "no " "[" t:term,* "]" : tactic => `(tactic| nlinarith only [$t,*]) local notation "lc1" => List.mem_cons.mp
private abbrev zop (n m : Nat) (h : 0 < m) : 1 ≤ m ^ n := Nat.one_le_pow n m h local notation "lfc" => List.flatten_cons
local macro "bc " h:ident " : " t:term : tactic => `(tactic| by_cases $h : $t) local notation "laa" => List.append_assoc
local macro "lo " "[" t:term,* "]" : tactic => `(tactic| linarith only [$t,*]) local notation "lgt" => List.getElem_take
private abbrev zss {α} {a : α} {l : List α} := @List.singleton_sublist α a l local notation "lf1" => List.mem_flatten.mp
local macro "hv " h:ident " := " t:term : tactic => `(tactic| have $h := $t) local notation "lF1" => List.mem_flatMap.mp
private abbrev zfcl {α} {s t : Finset α} := @Finset.card_le_card α s t private abbrev zlt {a b c} := @Nat.le_trans a b c
private abbrev znn {α} {l : List α} := @List.ne_nil_of_length_pos α l local notation "ls1" => List.sublist_append_iff.mp
private abbrev zlp {α} {l : List α} := @List.length_pos_of_ne_nil α l local notation "lnj" => List.Nodup.getElem_inj_iff
private abbrev zgm {α} {l : List α} {n} := @List.getElem_mem α l n private abbrev zmr {a b} := @Nat.mul_le_mul_right a b
local notation "pnsd" => pettie_nivasch_superblock_decomposition private abbrev zmm {a b c d} := @Nat.mul_le_mul a b c d
local macro "bn " h:ident : tactic => `(tactic| by_contra $h) local macro "sb " h:ident : tactic => `(tactic| subst $h)
local macro "it " xs:ident+ : tactic => `(tactic| intro $xs*) local macro "rf " t:term : tactic => `(tactic| refine $t)
local macro "ex " t:term : tactic => `(tactic| exact $t) private abbrev zsar {α} := @List.sublist_append_right α
private abbrev zsal {α} := @List.sublist_append_left α local notation "ln1" => List.nodup_iff_count_le_one.mp
private abbrev zar {a b} := @Nat.add_le_add_right a b local notation "lz0" => List.eq_nil_of_length_eq_zero
local notation "usas" => unique_slice_altWord_sublist private abbrev zml {a b} := @Nat.mul_le_mul_left a b
private abbrev zal {a b} := @Nat.add_le_add_left a b local notation "li2" => List.idxOf_lt_length_iff.mpr
local macro "zS" : term => `(term| (by simp; omega)) local macro "cn" : tactic => `(tactic| constructor)
local notation "dbbr" => ds_blocked_base_row_bound local notation "hsl3" => hart_sharir_lambda3_upper
local notation "ldgc" => List.drop_eq_getElem_cons local notation "lgqs" => List.getElem?_eq_some_iff
local notation "lgqg" => List.getElem?_eq_getElem local notation "fdl2" => Finset.disjoint_left.mpr
local macro "nl" : tactic => `(tactic| nlinarith) local macro "si" : tactic => `(tactic| split_ifs)
local notation "isdf" => isDSSeqFinB_eq_true_iff local notation "mgfr" => map_getElem_finRange_eq
local notation "defn" => decide_eq_false_iff_not local macro "ln" : tactic => `(tactic| linarith)
local notation "lg1" => List.mem_iff_getElem.mp local notation "ldis" => le_dsLambda_of_isDSSeq
local notation "ltll" => List.take_of_length_le local notation "lltl" => List.length_take_of_le
local notation "fcbl" => Finset.card_biUnion_le local macro "zD" : term => `(term| (by decide))
local notation "lcc" => List.Sublist.cons_cons local notation "lcs" => List.sublist_cons_self
local notation "lcz" => List.count_eq_zero.mpr local notation "fsa" => Finset.sum_add_distrib
local notation "fb2" => Finset.mem_biUnion.mpr local notation "lmrp" => List.mem_replicate.mp
local macro "zO" : term => `(term| (by omega)) local macro "dc" : tactic => `(tactic| decide)
local notation "lt2" => List.mem_toFinset.mpr local notation "lo1" => List.mem_singleton.mp
local notation "ltd" => List.take_append_drop local notation "fb1" => Finset.mem_biUnion.mp
local notation "ff2" => Finset.mem_filter.mpr local notation "lmgq" => List.mem_of_getElem?
local notation "llfr" => List.length_finRange local notation "fses" => Finset.sum_eq_single
local notation "nclc" => Nat.choose_le_choose local macro "zP" : term => `(term| (by simp))
local macro "om" : tactic => `(tactic| omega) local notation "lm1" => List.mem_cons_of_mem
local notation "lf2" => List.mem_flatten.mpr local notation "lF2" => List.mem_flatMap.mpr local notation "Oil" => Or.inl
local notation "lr2" => List.mem_reverse.mpr local notation "liF2" => List.mem_filter.mpr local notation "Oir" => Or.inr
local notation "ff1" => Finset.mem_filter.mp local notation "nc1" => Nat.choose_one_right local notation "sLo" => supLoc
local notation "ncs" => Nat.choose_succ_succ local notation "cads" => compressAdj_isDSSeq local notation "sFs" => supFst
local notation "casl" => compressAdj_sublist local notation "lgr" => List.getElem_reverse local notation "sLt" => supLst
local notation "llfl" => List.length_flatten local notation "llrv" => List.length_reverse local notation "aw" => altWord
local notation "lFis" => List.filter_sublist local notation "lnfr" => List.nodup_finRange local notation "iak" => invAck
local notation "lfmc" => List.filterMap_cons local notation "lmge" => List.mem_of_getElem
local notation "lFma" => List.flatMap_append local notation "lfiF" => List.filter_flatMap
local notation "fsubu" => Finset.subset_univ local notation "ndms" => Nat.div_mul_le_self
local macro "rg" : tactic => `(tactic| ring) local notation "lr1" => List.mem_reverse.mp
local notation "liF1" => List.mem_filter.mp local notation "la2" => List.mem_append.mpr local notation "cAg" => congrArg
local notation "lfa" => List.flatten_append local notation "asa" => altWord_sublist_add local notation "dsl" => dsLambda
local notation "nsa" => Nat.succ_eq_add_one local notation "ials" => invAck_le_succ_iff
local notation "lra" => List.reverse_append local notation "llF" => List.length_flatMap
local notation "lmfm" => List.mem_filterMap local notation "lfrs" => List.finRange_succ
local notation "lfia" => List.filter_append local notation "lfmn" => List.filterMap_nil
local notation "ldds" => List.dedup_sublist local notation "nasc" => Nat.add_sub_cancel
local notation "lm0" => List.mem_cons_self local notation "la1" => List.mem_append.mp local notation "iap" => invAck_pos
local notation "lla" => List.length_append local notation "lgi" => List.getElem_idxOf local notation "bie" => beq_iff_eq
local notation "fmf" => flatMap_flatten_eq local notation "mff" => map_filter_flatten local notation "lrg" => List.range
local notation "nll" => Nat.lt_of_lt_of_le local notation "odet" => of_decide_eq_true local notation "sgs" => supGlobSet
local notation "lFmc" => List.flatMap_cons local notation "lcfi" => List.count_filter local notation "hPs" => hasPrevSup
local notation "fmf0" => Finset.mem_filter local notation "osie" => Option.some.injEq local notation "hNs" => hasNextSup
local notation "lgd" => List.getElem_drop local notation "lsr" => List.Sublist.refl local notation "nps" => Nat.pow_succ
local notation "lcp" => List.count_append local notation "dte" => decide_eq_true_eq local notation "nmpw" => Nat.mul_pow
local notation "lrc" => List.reverse_cons local notation "lmrv" => List.map_reverse local notation "nmc" => Nat.mul_comm
local notation "lFic" => List.filter_cons local notation "lsln" => List.sublist_nil local notation "ac1" => ackP_col_one
local notation "fvnn" => Fin.val_ne_of_ne local notation "lM2" => List.mem_map.mpr local notation "lmc" => List.map_cons
local notation "lca" => List.cons_append local notation "llt" => List.length_take local notation "ass" => ackP_succ_succ
local notation "llc" => List.length_cons local notation "lld" => List.length_drop local notation "det" => decide_eq_true
local notation "lgm" => List.getElem_map local notation "lnr" => List.nodup_range local notation "aml" => ackP_mono_left
local notation "leg" => List.ext_getElem local notation "bat" => Bool.and_eq_true local notation "lrp" => List.replicate
local notation "fsc" => Finset.sum_congr local notation "dsli" => dsLambda_le_iff local notation "lci" => List.cons.inj
local notation "lmr" => List.mem_reverse local notation "lndc" => List.nodup_cons local notation "nms" => Nat.mul_assoc
local notation "lmF" => List.map_flatMap local notation "fcu" => Finset.card_univ local notation "lmt" => List.map_take
local notation "fcf" => Fintype.card_fin local notation "lM1" => List.mem_map.mp local notation "lan" => List.append_nil
local notation "lna" => List.nil_append local notation "llm" => List.length_map local notation "fmu" => Finset.mem_univ
local notation "amr" => ackP_mono_right local notation "laia" => le_ackP_invAck local notation "lma" => List.mem_append
local notation "logn" => lt_or_gt_of_ne local notation "lmdd" => List.mem_dedup local notation "fcm" => Finset.card_map
local notation "osi" => Option.some.inj local notation "oms" => Option.map_some local notation "indb" => IsNodupBlocked
local notation "lmd" => List.map_drop local notation "lfr" => List.finRange local notation "lfl" => List.flatten
local notation "shb" => supHatBlocks local notation "pmi" => Prod.mk.inj local notation "npa" => Nat.pow_add
local notation "npp" => Nat.pow_pos local notation "nmp" => Nat.mul_pos local notation "nma" => Nat.mul_add
local notation "nam" => Nat.add_mul local notation "iam" => invAck_mono local notation "ag2" => ackP_ge_two
local notation "DEq" => DecidableEq local notation "lln" => List.length local notation "fsu" => Finset.univ
local notation "cma" => compressAdj local notation "nch" => Nat.choose local notation "ak0" => ackP_zero
local notation "sls" => supLocSet local notation "iaf" => IsAltFree
private abbrev zfsl {ι α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α] {s : Finset ι} {f g : ι → α}
 (h : ∀ i ∈ s, f i ≤ g i) := Finset.sum_le_sum h
local macro "so " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic =>
 `(tactic| simp only [$s,*] $(l)?)
local macro "sp " "[" s:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic =>
 `(tactic| simp [$s,*] $(l)?)
local macro "rc " g:Lean.Parser.Tactic.elimTarget,+ " with " p:Lean.Parser.Tactic.rcasesPatLo : tactic =>
 `(tactic| rcases $g,* with $p)
local macro "ob " p:Lean.Parser.Tactic.rcasesPatMed " : " ty:term " := " t:term : tactic =>
 `(tactic| obtain $p : $ty := $t)
private theorem q9 : ∀ w : List (Fin 2), IsAdjFree w → w = aw (0 : Fin 2) 1 w.length ∨ w = aw (1 : Fin 2) 0 w.length
 | [], _ => Oil rfl | [⟨0, _⟩], _ => Oil rfl | [⟨1, _⟩], _ => Oir rfl | [⟨_ + 2, h⟩], _ => by(om)
 | x :: y :: rest, h => by(hv c1 := (List.isChain_cons_cons.mp h).1; hv c2 := q9 (y :: rest) (List.isChain_cons_cons.mp
   h).2; hv f2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, _⟩ => by(rc (by om : v = 0 ∨ v = 1) with rfl | rfl <;> [ex Oil
   rfl; ex Oir rfl]); rc c2 with h0 | h1 <;> rc f2 x with rfl | rfl <;> rc f2 y with rfl | rfl; ex absurd rfl c1;
   ex by(sp [altWord] at h0); ex Oir (cAg (1 :: ·) h0); ex absurd rfl c1; ex absurd rfl c1; ex Oil (cAg (0 :: ·) h1);
   ex by(sp [altWord] at h1); ex absurd rfl c1)
private theorem m7 {α : Type*} : ∀ (k m : Nat) (a b : α), k ≤ m → (aw a b m).take k = aw a b k
 | 0, _, _, _, _ => rfl | _ + 1, 0, _, _, h => by(om) | k + 1, m + 1, a, b, h => by(sp [altWord, m7 k m b a zO])
private theorem u9 {α : Type*} {a b : α} (hab : a ≠ b) : ∀ k : Nat, IsAdjFree (aw a b k)
 | 0 => by sp [altWord, IsAdjFree] | 1 => by sp [altWord, IsAdjFree]
 | k + 2 => by(so [altWord, IsAdjFree, List.isChain_cons_cons]; ex ⟨hab, u9 hab.symm (k + 1)⟩)
/-- Exact two-symbol Davenport–Schinzel length `λ_s(2) = s + 1` for every order `s : Nat`. -/
theorem dsLambda_two_symbols_eq (s : Nat) : dsLambda s 2 = s + 1 := by(apply dsLambda_eq_of_bound_and_witness s 2 (s +
 1); ex by(intro w ⟨h1, h2⟩; bn hgt; hv hle : s + 2 ≤ w.length := by(om); rc q9 w h1 with hw | hw; ex h2 0 1 zD (hw ▸ m7
 (s + 2) w.length (0 : Fin 2) 1 hle ▸ List.take_sublist _ _); ex h2 1 0 zD (hw ▸ m7 (s + 2) w.length (1 : Fin 2) 0 hle ▸
 List.take_sublist _ _)); ex by(rf ⟨aw (0 : Fin 2) 1 (s + 1), ⟨u9 zD (s + 1), ?_⟩, altWord_length 0 1 (s + 1)⟩; intro a
 b _ hs; hv hl := hs.length_le; so [altWord_length] at hl; om))
/-- Concrete `decide`-checked witnesses over `Fin 3` separating orders `3, 4, 5, 6`. -/
theorem ds_higher_order_decide_witnesses :
 let w3 : List (Fin 3) := [0, 1, 0, 2, 0, 2, 1, 2]
 let w4 : List (Fin 3) := [0, 1, 0, 1, 2, 1, 2, 0, 2, 0]
 let w5 : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2]
 let w6 : List (Fin 3) := [0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 2, 0]
 (isDSSeqFinB 3 3 w3 = true ∧ isDSSeqFinB 3 2 w3 = false ∧ w3.length = 8) ∧ (isDSSeqFinB 3 4 w4 = true ∧ isDSSeqFinB 3 3
  w4 = false ∧ w4.length = 10) ∧ (isDSSeqFinB 3 5 w5 = true ∧ isDSSeqFinB 3 4 w5 = false ∧ w5.length = 14) ∧
  (isDSSeqFinB 3 6 w6 = true ∧ isDSSeqFinB 3 5 w6 = false ∧ w6.length = 16) := by dc
/-- Concrete lower-bound inequalities on `dsLambda s 3` for `s ∈ {3, 4, 5, 6}`. -/
theorem dsLambda_three_symbols_lower_witnesses : 8 ≤ dsLambda 3 3 ∧ 10 ≤ dsLambda 4 3 ∧ 14 ≤ dsLambda 5 3 ∧ 16 ≤
 dsLambda 6 3 := by(hv h := ds_higher_order_decide_witnesses; ex ⟨ldis 3 3 _ ((isdf 3 3 _).mp h.1.1), ldis 4 3 _ ((isdf
 3 4 _).mp h.2.1.1), ldis 5 3 _ ((isdf 3 5 _).mp h.2.2.1.1), ldis 6 3 _ ((isdf 3 6 _).mp h.2.2.2.1)⟩)
/-- Unlabeled binary derivation tree topology whose leaves align left-to-right with blocks. -/
inductive BTree where | leaf : BTree | bin (l r : BTree) : BTree
/-- Number of leaves in a binary derivation tree `t`. -/
def BTree.leafCount : BTree → Nat | .leaf => 1 | .bin l r => l.leafCount + r.leafCount
private theorem BTree.leafCount_pos : ∀ t : BTree, 1 ≤ t.leafCount
 | .leaf => le_refl 1 | .bin l _ => zlt l.leafCount_pos (Nat.le_add_right _ _)
/-- Left-right mirror reversal of a binary derivation tree. -/
def BTree.rev : BTree → BTree | .leaf => .leaf | .bin l r => .bin r.rev l.rev local notation "btr" => BTree.rev
@[simp] private theorem BTree.rev_leafCount : ∀ t : BTree, t.rev.leafCount = t.leafCount
 | .leaf => rfl | .bin l r => by(sp [BTree.rev, BTree.leafCount, l.rev_leafCount, r.rev_leafCount]; om)
@[simp] private theorem BTree.rev_rev : ∀ t : BTree, t.rev.rev = t
 | .leaf => rfl | .bin l r => by(sp [BTree.rev, l.rev_rev, r.rev_rev])
/-- Block-level and element-level mirror reversal of a blocked sequence `B`. -/
def revBlocks {α : Type*} (B : List (List α)) : List (List α) := B.reverse.map List.reverse
local notation "rvb" => revBlocks
private theorem y0 {α : Type*} (B : List (List α)) : (rvb B).length = B.length ∧ rvb (rvb B) = B ∧ (rvb B).flatten =
 B.flatten.reverse ∧ (∀ (k : Nat) (hk : k < B.length), (rvb B)[k]'by(sp [revBlocks, hk]) = (B[B.length - 1 -
 k]'by(om)).reverse) := by
 rf ⟨by(sp [revBlocks]), ?_, ?_, fun k hk => by(sp [revBlocks, lgr])⟩; ex by(unfold revBlocks; rw [← lmrv,
  List.reverse_reverse, lmm]; simp)
 · induction B with | nil => rfl | cons b bs ih =>
   so [revBlocks, lmrv] at ih ⊢; sp [lrc, lfa, ih]
private theorem w7 {α : Type*} {B : List (List α)} {l r : Nat} (h : B.length = l + r) : (rvb B).take r = rvb (B.drop l)
 ∧ (rvb B).drop r = rvb (B.take l) := by(hv c2 : B = B.take l ++ B.drop l := (ltd l B).symm; hv c1 : (B.drop l).length =
 r := by(simp; om); hv h1 : B.reverse.take r = (B.drop l).reverse := by((conv_lhs => rw [c2, lra]); rw
 [List.take_append_of_le_length by(sp [c1]), ltll by(sp [c1])]); hv h2 : B.reverse.drop r = (B.take
 l).reverse := by((conv_lhs => rw [c2, lra]); rw [List.drop_append_of_le_length by(sp [c1])]; sp [c1]); unfold
 revBlocks; rw [← lmt, ← lmd, h1, h2]; ex ⟨rfl, rfl⟩)
private theorem k9 {α : Type*} {B : List (List α)} {a : α} {i k : Nat} (hi : i < B.length) (hik : i < k) (ha : a ∈
 B[i]) : a ∈ (B.take k).flatten := by(hv c1 : i < (B.take k).length := by(simp; om); ex lf2 ⟨(B.take k)[i]'c1, zgm c1,
 by(simpa [lgt] using ha)⟩)
private theorem k7 {α : Type*} {B : List (List α)} {a : α} {i k : Nat} (hi : i < B.length) (hki : k ≤ i) (ha : a ∈
 B[i]) : a ∈ (B.drop k).flatten := by(hv c1 : i - k < (B.drop k).length := by(simp; om); rf lf2 ⟨(B.drop k)[i - k]'c1,
 zgm c1, ?_⟩; so [lgd]; convert ha using 2; om)
private theorem g6 {α : Type*} : ∀ G : List (List (List α)), (G.map lfl).flatten = G.flatten.flatten
 | [] => rfl | g :: gs => by(sp [g6 gs])
private theorem a5 {α : Type*} {L₁ L₂ : List (List α)} (h : L₁.Sublist L₂) : L₁.flatten.Sublist L₂.flatten := by
 induction h with
 | slnil => ex lsr [] | cons a _ ih => ex ih.trans (zsar a _) | cons_cons a _ ih => ex zsa (lsr a) ih
private theorem t9 {α : Type*} {B : List (List α)} {k v : Nat} (c1 : k ≤ B.length) (hkv : k ≤ v) : (B.take v).flatten =
 (B.take k).flatten ++ ((B.drop k).take (v - k)).flatten := by(rw [← lfa]; congr 1; (conv_lhs => rw [← ltd k B]); rw
 [List.take_append, lltl c1, ltll zS])
private theorem t8 {α : Type*} {B : List (List α)} {k v : Nat} (c1 : k ≤ B.length) (hvk : v < k) : (B.drop (v +
 1)).flatten = ((B.take k).drop (v + 1)).flatten ++ (B.drop k).flatten := by(rw [← lfa]; congr 1; (conv_lhs => rw [← ltd
 k B]); rw [List.drop_append, lltl c1, Nat.sub_eq_zero_of_le zO, List.drop_zero])
private theorem s5 {α : Type*} [AddCommMonoid α] (m : Nat) (f : Fin m → α) : ((lfr m).map f).sum = ∑ q : Fin m, f
 q := by(hv c1 : (lfr m).toFinset = fsu := by(ext q; simp); rw [← c1, List.sum_toFinset _ (lnfr _)])
private theorem a2 {α β : Type*} : ∀ (k : Nat) (x y : α × β), (aw x y k).map Prod.snd = aw x.2 y.2 k
 | 0, _, _ => rfl | k + 1, x, y => by(sp [altWord, a2 k y x])
/-- First block index `k` in `B` containing symbol `a`, if any. -/
def firstIdxOf {α : Type*} [DecidableEq α] (a : α) : List (List α) → Option Nat
 | [] => none | b :: bs => if a ∈ b then some 0 else (firstIdxOf a bs).map (· + 1)
local notation "fIo" => firstIdxOf
/-- Last block index `k` in `B` containing symbol `a`, if any. -/
def lastIdxOf {α : Type*} [DecidableEq α] (a : α) : List (List α) → Option Nat
 | [] => none | b :: bs => match lastIdxOf a bs with | some k => some (k + 1) | none => if a ∈ b then some 0 else none
local notation "lIo" => lastIdxOf
private theorem u4 {α : Type*} [DecidableEq α] (a : α) : ∀ bs : List (List α), lIo a bs = none → a ∉ bs.flatten
 | [], _ => by(simp)
 | b :: bs, h => by
  so [lastIdxOf] at h; cases h1 : lIo a bs with
  | some k => ex by(sp [h1] at h)
  | none => ex by(so [h1, ite_eq_right_iff, reduceCtorEq, imp_false] at h; ex fun hm => (la1 hm).elim h (u4 a bs h1))
private theorem x0 {α : Type*} [DecidableEq α] (a : α) : ∀ (B : List (List α)) (k : Nat), fIo a B = some k ↔ ∃ hk : k <
 B.length, a ∈ B[k] ∧ a ∉ (B.take k).flatten
 | [], _ => by(sp [firstIdxOf])
 | b :: bs, k => by
  so [firstIdxOf]; bc c1 : a ∈ b
  · so [c1, ↓reduceIte, osie]; rf ⟨by(rintro rfl; ex ⟨by(simp), c1, by(simp)⟩), fun ⟨_, _, hnot⟩ => ?_⟩
    cases k with | zero => rfl | succ _ => ex absurd by(rw [List.take_succ_cons, lfc]; ex zmal _ c1) hnot
  · so [c1, ↓reduceIte, Option.map_eq_some_iff]; cn; ex by(rintro ⟨k', hk', rfl⟩; ob ⟨c2, ha, hnot⟩ := (x0 a bs k').mp
     hk'; ex ⟨Nat.succ_lt_succ c2, ha, fun h => by(rw [List.take_succ_cons, lfc, lma] at h; ex h.elim c1 hnot)⟩)
    · rintro ⟨hk, ha, hnot⟩; cases k with | zero => ex absurd ha c1 | succ k' =>
      ex ⟨k', (x0 a bs k').mpr ⟨Nat.lt_of_succ_lt_succ hk, ha, fun h => hnot by(rw [List.take_succ_cons, lfc]; ex zmar _
       h)⟩, rfl⟩
private theorem x1 {α : Type*} [DecidableEq α] (a : α) : ∀ (B : List (List α)) (k : Nat), lIo a B = some k ↔ ∃ hk : k <
 B.length, a ∈ B[k] ∧ a ∉ (B.drop (k + 1)).flatten
 | [], _ => by(sp [lastIdxOf])
 | b :: bs, k => by
  so [lastIdxOf]; cases htl : lIo a bs with
  | some k' =>
   so [osie]; ob ⟨c4, ha, c2⟩ := (x1 a bs k').mp htl; cn; ex by(rintro rfl; ex ⟨Nat.succ_lt_succ c4, ha, by(simpa using
    c2)⟩)
   · rintro ⟨hk, ha_k, hnot_k⟩; cases k with
     | zero => ex absurd (lf2 ⟨bs[k'], zgm c4, ha⟩) by(simpa using hnot_k)
     | succ k₀ => ex by(ex cAg (· + 1) (osi (htl.symm.trans ((x1 a bs k₀).mpr ⟨Nat.lt_of_succ_lt_succ hk, ha_k, by(simpa
       using hnot_k)⟩))))
  | none =>
   hv c3 := u4 a bs htl; bc c1 : a ∈ b
   · so [c1, ↓reduceIte, osie]; rf ⟨by(rintro rfl; ex ⟨by(simp), c1, by(simpa using c3)⟩), fun ⟨hk, ha_k, _⟩ => ?_⟩
     cases k with | zero => rfl | succ k₀ => ex absurd (lf2 ⟨bs[k₀]'(Nat.lt_of_succ_lt_succ hk), zgm _, ha_k⟩) c3
   · so [c1, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]; intro hk ha_k _
     cases k with | zero => ex c1 ha_k | succ k₀ => ex c3 (lf2 ⟨bs[k₀]'(Nat.lt_of_succ_lt_succ hk), zgm _, ha_k⟩)
private theorem x6 {α : Type*} [DecidableEq α] (a : α) (B : List (List α)) : (∃ k, fIo a B = some k) ↔ a ∈
 B.flatten := by
 rf ⟨fun ⟨k, hk⟩ => let ⟨hlt, ha, _⟩ := (x0 a B k).mp hk; lf2 ⟨B[k], zgm hlt, ha⟩, fun hin => ?_⟩
 induction B with | nil => simp at hin | cons b bs ih =>
  rw [lfc, lma] at hin; bc c1 : a ∈ b; ex ⟨0, by(sp [firstIdxOf, c1])⟩; ex by(ob ⟨k, hk⟩ := ih (hin.resolve_left c1);
   ex ⟨k + 1, by(sp [firstIdxOf, c1, hk])⟩)
private theorem x3 {α : Type*} [DecidableEq α] (a : α) (B : List (List α)) : (∃ k, lIo a B = some k) ↔ a ∈
 B.flatten := by
 rf ⟨fun ⟨k, hk⟩ => let ⟨hlt, ha, _⟩ := (x1 a B k).mp hk; lf2 ⟨B[k], zgm hlt, ha⟩, fun hin => ?_⟩
 cases h : lIo a B with | some k => ex ⟨k, rfl⟩ | none => ex absurd hin (u4 a B h)
private theorem r7 {α : Type*} [DecidableEq α] (a : α) (B : List (List α)) : fIo a (rvb B) = (lIo a B).map (B.length - 1
 - ·) ∧ lIo a (rvb B) = (fIo a B).map (B.length - 1 - ·) := by
 hv hr := y0 B; hv hp : ∀ (k : Nat) (hk : k < B.length), (a ∈ (rvb B)[B.length - 1 - k]'by(rw [hr.1]; om) ↔ a ∈ B[k]) ∧
  (a ∈ ((rvb B).take (B.length - 1 - k)).flatten ↔ a ∈ (B.drop (k + 1)).flatten) ∧ (a ∈ ((rvb B).drop (B.length - 1 - k
  + 1)).flatten ↔ a ∈ (B.take k).flatten) := fun k hk => by(hv s1 := w7 (B := B) (l := k + 1) (r := B.length - 1 - k)
  zO; hv s2 := w7 (B := B) (l := k) (r := B.length - k) zO; rf ⟨?_, by(rw [s1.1, (y0 _).2.2.1, lmr]), by(rw [show
  B.length - 1 - k + 1 = B.length - k by om, s2.2, (y0 _).2.2.1, lmr])⟩; rw [hr.2.2.2 (B.length - 1 - k) zO, lmr];
  hv c1 : B.length - 1 - (B.length - 1 - k) = k := by(om); sp [c1]); cn
 · cases hl : lIo a B with
   | none => cases hf : fIo a (rvb B) with | none => rfl | some j =>
    ex absurd (lr1 (hr.2.2.1 ▸ (x6 a _).mp ⟨j, hf⟩)) (u4 a B hl)
   | some k => ex by(ob ⟨hk, ha, hn⟩ := (x1 a B k).mp hl; so [oms, x0]; ex ⟨by(rw [hr.1]; om), (hp k hk).1.mpr ha, fun
     h => hn ((hp k hk).2.1.mp h)⟩)
 · cases hf : fIo a B with
   | none => cases hl : lIo a (rvb B) with | none => rfl | some j =>
    ob ⟨k, hk⟩ := (x6 a B).mpr (lr1 (hr.2.2.1 ▸ (x3 a _).mp ⟨j, hl⟩)); rw [hf] at hk; cases hk
   | some k => ex by(ob ⟨hk, ha, hn⟩ := (x0 a B k).mp hf; so [oms, x1]; ex ⟨by(rw [hr.1]; om), (hp k hk).1.mpr ha, fun
     h => hn ((hp k hk).2.2.mp h)⟩)
private theorem g0 {α : Type*} [DecidableEq α] (a : α) : ∀ {B₁ B₂ : List (List α)}, B₁.length = B₂.length → (∀ (k : Nat)
 (h₁ : k < B₁.length) (h₂ : k < B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) → fIo a B₁ = fIo a B₂ ∧ lIo a B₁ = lIo a B₂
 | [], [], _, _ => ⟨rfl, rfl⟩ | _ :: _, [], h, _ => by simp at h | [], _ :: _, h, _ => by simp at h
 | b₁ :: bs₁, b₂ :: bs₂, h, hm => by(hv h0 : a ∈ b₁ ↔ a ∈ b₂ := hm 0 zP zP; hv ht := g0 a (Nat.succ.inj h) (fun k h₁
   h₂ => hm (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)); so [firstIdxOf, lastIdxOf, h0, ht.1, ht.2, and_self])
/-- Left-wing dove feathers of `a` inside subtree `t` on block slice `B`. -/
def leftWingFeathers {α : Type*} [DecidableEq α] (a : α) : BTree → List (List α) → List Nat
 | .leaf, _ => []
 | .bin l r, B =>
  let L := B.take l.leafCount; let R := B.drop l.leafCount
  if a ∈ L.flatten then leftWingFeathers a l L ++ match lastIdxOf a R with | some k => [l.leafCount + k] | none => []
  else (leftWingFeathers a r R).map (· + l.leafCount)
local notation "lwf" => leftWingFeathers
/-- Right-wing hawk feathers of `a` inside subtree `t` on block slice `B`. -/
def rightWingFeathers {α : Type*} [DecidableEq α] (a : α) : BTree → List (List α) → List Nat
 | .leaf, _ => []
 | .bin l r, B =>
  let L := B.take l.leafCount; let R := B.drop l.leafCount
  if a ∈ R.flatten then (match firstIdxOf a L with | some k => [k] | none => []) ++ (rightWingFeathers a r R).map (· +
   l.leafCount)
  else rightWingFeathers a l L
local notation "rwf" => rightWingFeathers
/-- Dove feathers of `a` in binary derivation tree `t` on block list `B`. -/
def treeDoveFeathers {α : Type*} [DecidableEq α] (a : α) : BTree → List (List α) → List Nat
 | .leaf, _ => []
 | .bin l r, B =>
  let L := B.take l.leafCount; let R := B.drop l.leafCount
  if a ∈ L.flatten ∧ a ∈ R.flatten then leftWingFeathers a l L
  else if a ∈ L.flatten then treeDoveFeathers a l L else (treeDoveFeathers a r R).map (· + l.leafCount)
local notation "tdf" => treeDoveFeathers
/-- Hawk feathers of `a` in binary derivation tree `t` on block list `B`. -/
def treeHawkFeathers {α : Type*} [DecidableEq α] (a : α) : BTree → List (List α) → List Nat
 | .leaf, _ => []
 | .bin l r, B =>
  let L := B.take l.leafCount; let R := B.drop l.leafCount
  if a ∈ L.flatten ∧ a ∈ R.flatten then (rightWingFeathers a r R).map (· + l.leafCount)
  else if a ∈ L.flatten then treeHawkFeathers a l L else (treeHawkFeathers a r R).map (· + l.leafCount)
local notation "thf" => treeHawkFeathers
private theorem v7 {α : Type*} [DecidableEq α] (a : α) : ∀ (u : BTree) (C : List (List α)), a ∉ C.flatten → tdf a u C =
 [] ∧ thf a u C = []
 | .leaf, _, _ => ⟨rfl, rfl⟩
 | .bin l r, C, hC => by(hv h1 : a ∉ (C.take l.leafCount).flatten := fun h => hC by(rw [← ltd l.leafCount C, lfa];
   ex zmal _ h); hv h2 : a ∉ (C.drop l.leafCount).flatten := fun h => hC by(rw [← ltd l.leafCount C, lfa]; ex zmar _ h);
   sp [treeDoveFeathers, treeHawkFeathers, h1, (v7 a r _ h2).1, (v7 a r _ h2).2])
private theorem m2 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) (B : List (List α)), B.length = t.leafCount → (∀
 k ∈ lwf a t B, k < t.leafCount) ∧ (∀ k ∈ rwf a t B, k < t.leafCount) ∧ (∀ k ∈ tdf a t B, k < t.leafCount) ∧ (∀ k ∈ thf
 a t B, k < t.leafCount)
 | .leaf, _, _ => by(sp [leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers])
 | .bin l r, B, h => by
  so [BTree.leafCount] at h; hv iL := m2 a l (B.take l.leafCount) zS; hv iR := m2 a r (B.drop l.leafCount) zS; rf ⟨?_,
   ?_, ?_, ?_⟩
  · it k hk; so [leftWingFeathers] at hk; split_ifs at hk
    · rc la1 hk with h1 | h2; ex by(have := iL.1 k h1; sp [BTree.leafCount]; om)
      · cases hl : lIo a (B.drop l.leafCount) with
        | none => ex by(sp [hl] at h2)
        | some j => ex by(sp [hl] at h2; ob ⟨hj, _, _⟩ := (x1 a _ j).mp hl; simp at hj; sp [BTree.leafCount]; om)
    ex by(rc lM1 hk with ⟨j, hj, rfl⟩; have := iR.1 j hj; sp [BTree.leafCount]; om)
  · it k hk; so [rightWingFeathers] at hk; split_ifs at hk
    · rc la1 hk with h1 | h2
      · cases hf : fIo a (B.take l.leafCount) with
        | none => ex by(sp [hf] at h1)
        | some j => ex by(sp [hf] at h1; ob ⟨hj, _, _⟩ := (x0 a _ j).mp hf; simp at hj; sp [BTree.leafCount]; om)
      ex by(rc lM1 h2 with ⟨j, hj, rfl⟩; have := iR.2.1 j hj; sp [BTree.leafCount]; om)
    ex by(have := iL.2.1 k hk; sp [BTree.leafCount]; om)
  ex by(it k hk; so [treeDoveFeathers] at hk; split_ifs at hk; ex by(have := iL.1 k hk; sp [BTree.leafCount]; om);
   ex by(have := iL.2.2.1 k hk; sp [BTree.leafCount]; om); ex by(rc lM1 hk with ⟨j, hj, rfl⟩; have := iR.2.2.1 j hj;
   sp [BTree.leafCount]; om)); ex by(it k hk; so [treeHawkFeathers] at hk; split_ifs at hk; ex by(rc lM1 hk with ⟨j, hj,
   rfl⟩; have := iR.2.1 j hj; sp [BTree.leafCount]; om); ex by(have := iL.2.2.2 k hk; sp [BTree.leafCount]; om);
   ex by(rc lM1 hk with ⟨j, hj, rfl⟩; have := iR.2.2.2 j hj; sp [BTree.leafCount]; om))
private theorem w8 {L₁ L₂ : List Nat} {n m v : Nat} (h1 : ∀ x ∈ L₁, x < m) (h2 : ∀ x ∈ L₂, x < m) (c2 : ∀ w < m, m - 1 -
 w ∈ L₁ ↔ w ∈ L₂) (hv : v < n + m) : (n + m - 1 - v ∈ L₁ ↔ v ∈ L₂.map (· + n)) ∧ (n + m - 1 - v ∈ L₁.map (· + n) ↔ v ∈
 L₂) := by(so [List.mem_map]; cn; ex by(bc c1 : v < n; ex by(ex ⟨fun h => by(have := h1 _ h; om), fun ⟨_, _,
 _⟩ => by(om)⟩); ex by(rw [show n + m - 1 - v = m - 1 - (v - n) by om, c2 (v - n) zO]; ex ⟨fun h => ⟨v - n, h, by(om)⟩,
 fun ⟨x, hx, _⟩ => by(convert hx using 1; om)⟩)); ex by(bc c1 : v < m; ex by(ex ⟨fun ⟨x, hx, _⟩ => (c2 v c1).mp
 by(convert hx using 1; om), fun h => ⟨m - 1 - v, (c2 v c1).mpr h, by(om)⟩⟩); ex by(ex ⟨fun ⟨x, hx, _⟩ => by(have := h1
 x hx; om), fun h => by(have := h2 v h; om)⟩)))
private theorem y1 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) (B : List (List α)), B.length = t.leafCount →
 ((lwf a t.rev (rvb B)).length = (rwf a t B).length ∧ (∀ v < t.leafCount, (t.leafCount - 1 - v) ∈ lwf a t.rev (rvb B) ↔
 v ∈ rwf a t B)) ∧ ((tdf a t.rev (rvb B)).length = (thf a t B).length ∧ (∀ v < t.leafCount, (t.leafCount - 1 - v) ∈ tdf
 a t.rev (rvb B) ↔ v ∈ thf a t B))
 | .leaf, _, _ => by(sp [BTree.rev, leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers])
 | .bin l r, B, h => by
  so [BTree.leafCount] at h; hv c4 := w7 (B := B) (l := l.leafCount) (r := r.leafCount) h; hv hL : (B.take
   l.leafCount).length = l.leafCount := by(simp; om); hv hR : (B.drop l.leafCount).length = r.leafCount := by(simp; om);
   hv iL := y1 a l (B.take l.leafCount) hL; hv iR := y1 a r (B.drop l.leafCount) hR; hv mL : a ∈ (rvb (B.take
   l.leafCount)).flatten ↔ a ∈ (B.take l.leafCount).flatten := by(rw [(y0 _).2.2.1, lmr]); hv mR : a ∈ (rvb (B.drop
   l.leafCount)).flatten ↔ a ∈ (B.drop l.leafCount).flatten := by(rw [(y0 _).2.2.1, lmr]); hv c8 := (r7 a (B.take
   l.leafCount)).2; rw [hL] at c8; hv c3 := m2 a l.rev (rvb (B.take l.leafCount)) by(rw [(y0 _).1, hL,
   BTree.rev_leafCount]); hv c1 := m2 a r.rev (rvb (B.drop l.leafCount)) by(rw [(y0 _).1, hR, BTree.rev_leafCount]);
   hv c7 := m2 a l (B.take l.leafCount) hL; hv c6 := m2 a r (B.drop l.leafCount) hR; so [BTree.rev_leafCount] at c3 c1;
   cn
  · so [BTree.rev, leftWingFeathers, rightWingFeathers, BTree.rev_leafCount, c4.1, c4.2, mR, c8]; bc c2 : a ∈ (B.drop
     l.leafCount).flatten
    · so [c2, ↓reduceIte]; rf ⟨by(sp [iR.1.1]; cases fIo a (B.take l.leafCount) <;> simp; om), fun v hv => ?_⟩;
       so [BTree.leafCount, lma] at hv ⊢; hv hm := (w8 c1.1 c6.2.1 iR.1.2 hv).1; bc hvL : v < l.leafCount
      · hv n1 : l.leafCount + r.leafCount - 1 - v ∉ lwf a r.rev (rvb (B.drop l.leafCount)) := fun h => by(have := c1.1 _
         h; om); hv n2 : v ∉ (rwf a r (B.drop l.leafCount)).map (· + l.leafCount) := fun h => by(rc lM1 h with ⟨_, _,
         _⟩; om); so [n1, n2, false_or, or_false]
        cases hf : fIo a (B.take l.leafCount) with
        | none => simp | some k => ob ⟨hk, _, _⟩ := (x0 a _ k).mp hf; simp; om
      · hv n1 : l.leafCount + r.leafCount - 1 - v ∉
         (match (fIo a (B.take l.leafCount)).map (l.leafCount - 1 - ·) with
           | some k => [r.leafCount + k] | none => []) := by(cases fIo a (B.take l.leafCount) <;> simp; om)
        hv n2 : v ∉ (match fIo a (B.take l.leafCount) with | some k => [k] | none => []) := by
         cases hf : fIo a (B.take l.leafCount) with
         | none => simp | some k => ob ⟨hk, _, _⟩ := (x0 a _ k).mp hf; simp; om
        so [n1, n2, or_false, false_or]; ex hm
    ex by(so [c2, ↓reduceIte, llm, iL.1.1, true_and]; ex fun v hv => by(so [BTree.leafCount] at hv ⊢; rw [Nat.add_comm]
     at hv ⊢; ex (w8 c3.1 c7.2.1 iL.1.2 hv).2))
  · so [BTree.rev, treeDoveFeathers, treeHawkFeathers, BTree.rev_leafCount, c4.1, c4.2, mL, mR]; bc c5 : a ∈ (B.take
     l.leafCount).flatten <;> bc c2 : a ∈ (B.drop l.leafCount).flatten; ex by(so [c5, c2, and_self, ↓reduceIte, llm,
     iR.1.1, true_and]; ex fun v hv => (w8 c1.1 c6.2.1 iR.1.2 hv).1); ex by(so [c5, c2, and_false, false_and,
     ↓reduceIte, llm, iL.2.1, true_and]; ex fun v hv => by(so [BTree.leafCount] at hv ⊢; rw [Nat.add_comm] at hv ⊢;
     ex (w8 c3.2.2.1 c7.2.2.2 iL.2.2 hv).2)); ex by(so [c5, c2, and_false, false_and, ↓reduceIte, llm, iR.2.1,
     true_and]; ex fun v hv => (w8 c1.2.2.1 c6.2.2.2 iR.2.2 hv).1)
    · so [c5, c2, and_false, ↓reduceIte, (v7 a l.rev _ by(rwa [mL])).1, (v7 a r _ c2).2,
          List.map_nil, List.length_nil, List.not_mem_nil, true_and, implies_true]
private theorem a4 {α : Type*} (a : α) {B₁ B₂ : List (List α)} (h : B₁.length = B₂.length) (hm : ∀ (k : Nat) (h₁ : k <
 B₁.length) (h₂ : k < B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) : a ∈ B₁.flatten ↔ a ∈ B₂.flatten := by(cn <;> intro hi <;>
 rc lf1 hi with ⟨b, hb, c1⟩ <;> ob ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; ex lf2 ⟨B₂[k]'(h ▸ hk), zgm _, (hm k hk (h ▸
 hk)).mp c1⟩; ex lf2 ⟨B₁[k]'(h.symm ▸ hk), zgm _, (hm k (h.symm ▸ hk) hk).mpr c1⟩)
private theorem v5 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) {B₁ B₂ : List (List α)}, B₁.length = t.leafCount
 → B₂.length = t.leafCount → (∀ (k : Nat) (h₁ : k < B₁.length) (h₂ : k < B₂.length), a ∈ B₁[k] ↔ a ∈ B₂[k]) → lwf a t B₁
 = lwf a t B₂ ∧ rwf a t B₁ = rwf a t B₂ ∧ tdf a t B₁ = tdf a t B₂ ∧ thf a t B₁ = thf a t B₂
 | .leaf, _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
 | .bin l r, B₁, B₂, h1, h2, hm => by(so [BTree.leafCount] at h1 h2; hv c6 : (B₁.take l.leafCount).length =
   l.leafCount := by(simp; om); hv c5 : (B₂.take l.leafCount).length = l.leafCount := by(simp; om); hv c4 : (B₁.drop
   l.leafCount).length = r.leafCount := by(simp; om); hv c3 : (B₂.drop l.leafCount).length = r.leafCount := by(simp;
   om); hv c2 : ∀ k (hk1 : k < (B₁.take l.leafCount).length) (hk2 : k < (B₂.take l.leafCount).length), a ∈ (B₁.take
   l.leafCount)[k] ↔ a ∈ (B₂.take l.leafCount)[k] := fun k _ _ => by(so [lgt]; ex hm k zO zO); hv c1 : ∀ k (hk1 : k <
   (B₁.drop l.leafCount).length) (hk2 : k < (B₂.drop l.leafCount).length), a ∈ (B₁.drop l.leafCount)[k] ↔ a ∈ (B₂.drop
   l.leafCount)[k] := fun k _ _ => by(so [lgd]; ex hm (l.leafCount + k) zO zO); hv iL := v5 a l c6 c5 c2; hv iR := v5 a
   r c4 c3 c1; so [leftWingFeathers, rightWingFeathers, treeDoveFeathers, treeHawkFeathers, a4 a (c6.trans c5.symm) c2,
   a4 a (c4.trans c3.symm) c1, (g0 a (c6.trans c5.symm) c2).1, (g0 a (c4.trans c3.symm) c1).2, iL.1, iL.2.1, iL.2.2.1,
   iL.2.2.2, iR.1, iR.2.1, iR.2.2.1, iR.2.2.2, and_self])
private theorem f8 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) (B : List (List α)), (lwf a t B).length ≤ (tdf a
 t B).length + 1
 | .leaf, _ => by(sp [leftWingFeathers, treeDoveFeathers])
 | .bin l r, B => by
  so [leftWingFeathers, treeDoveFeathers]; bc hL : a ∈ (B.take l.leafCount).flatten
  · bc hR : a ∈ (B.drop l.leafCount).flatten; ex by(so [hL, hR, and_self, ↓reduceIte, lla]; cases lIo a (B.drop
     l.leafCount) <;> simp)
    · hv hn : lIo a (B.drop l.leafCount) = none := by
       cases h : lIo a (B.drop l.leafCount) with | none => rfl | some k => ex absurd ((x3 a _).mp ⟨k, h⟩) hR
      so [hL, hR, and_false, ↓reduceIte, hn, lan]; ex f8 a l _
  ex by(so [hL, false_and, ↓reduceIte, llm]; ex f8 a r _)
private theorem a6 {α : Type*} [DecidableEq α] (a : α) (t : BTree) (B : List (List α)) (h : B.length = t.leafCount) :
 (rwf a t B).length ≤ (thf a t B).length + 1 := by(rw [← (y1 a t B h).1.1, ← (y1 a t B h).2.1]; ex f8 a t.rev (rvb B))
private theorem k0 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) (B : List (List α)), B.length = t.leafCount →
 (lwf a t B).length ≤ (B.filter (fun b => decide (a ∈ b))).length - 1
 | .leaf, _, _ => by(sp [leftWingFeathers])
 | .bin l r, B, h => by
  so [BTree.leafCount] at h; hv hsp : (B.filter (fun b => decide (a ∈ b))).length = ((B.take l.leafCount).filter (fun
   b => decide (a ∈ b))).length + ((B.drop l.leafCount).filter (fun b => decide (a ∈ b))).length := by((conv_lhs => rw
   [← ltd l.leafCount B, lfia, lla])); hv iL := k0 a l (B.take l.leafCount) zS; hv iR := k0 a r (B.drop l.leafCount) zS;
   hv hp : ∀ C : List (List α), a ∈ C.flatten → 1 ≤ (C.filter (fun b => decide (a ∈ b))).length := fun C hC => by(rc lf1
   hC with ⟨b, hb, c1⟩; ex zlp (List.ne_nil_of_mem (liF2 ⟨hb, det c1⟩))); so [leftWingFeathers]; bc hL : a ∈ (B.take
   l.leafCount).flatten
  · have := hp _ hL; cases hl : lIo a (B.drop l.leafCount) with
    | none => ex by(so [hL, ↓reduceIte, lan]; om) | some k => ex by(have := hp _ ((x3 a _).mp ⟨k, hl⟩); sp [hL]; om)
  ex by(so [hL, ↓reduceIte, llm]; om)
private theorem a8 {α : Type*} [DecidableEq α] (a : α) (t : BTree) (B : List (List α)) (h : B.length = t.leafCount) :
 (rwf a t B).length ≤ (B.filter (fun b => decide (a ∈ b))).length - 1 := by(rw [← (y1 a t B h).1.1]; hv h1 := k0 a t.rev
 (rvb B) by(rw [(y0 B).1, h, BTree.rev_leafCount]); hv hf : ((rvb B).filter (fun b => decide (a ∈ b))).length =
 (B.filter (fun b => decide (a ∈ b))).length := by(unfold revBlocks; rw [List.filter_map, llm]; rw [show ((fun b : List
 α => decide (a ∈ b)) ∘ List.reverse) = (fun b => decide (a ∈ b)) from funext fun _ => by(simp), List.filter_reverse,
 llrv]); rwa [hf] at h1)
private theorem f9 {α : Type*} [DecidableEq α] (a : α) : ∀ {B : List (List α)}, indb B → (B.filter (fun b => decide (a ∈
 b))).length = B.flatten.count a
 | [], _ => rfl
 | b :: bs, hB => by(hv c2 := f9 a (fun c hc => hB c (lm1 b hc)); so [lFic, lfc, lcp]; bc c1 : a ∈ b; ex by(have :
   b.count a = 1 := by(rw [List.Nodup.count (hB b lm0)]; sp [c1]); sp [c1, this, c2]; om); ex by(sp [c1, lcz c1, c2]))
private theorem y7 {α : Type*} [DecidableEq α] (a : α) : ∀ (t : BTree) (B : List (List α)) (v : Nat) (hv : v <
 B.length), B.length = t.leafCount → a ∈ B[v] → a ∈ (B.take v).flatten → v ∉ lwf a t B → a ∈ (B.drop (v + 1)).flatten
 | .leaf, _, v, _, h, _, hp, _ => by(have : v = 0 := by(sp [BTree.leafCount] at h; om); sb this; simp at hp)
 | .bin l r, B, v, hv, h, hav, hp, hnf => by(so [BTree.leafCount] at h; bc c3 : v < l.leafCount; ex by(hv c2 := k9 hv c3
   hav; hv hd := y7 a l (B.take l.leafCount) v zS zS by(simpa [lgt] using hav) by(rwa [List.take_take, Nat.min_eq_left
   (Nat.le_of_lt c3)]) (fun hh => hnf by(sp [leftWingFeathers, c2, hh])); rw [t8 zO c3]; ex zmal _ hd); ex by(let
   v' := v - l.leafCount; hv hv' : v' < (B.drop l.leafCount).length := by(simp; om); hv hav' : a ∈ (B.drop
   l.leafCount)[v'] := by(so [lgd]; convert hav using 2; om); hv c4 : (B.drop l.leafCount).drop (v' + 1) = B.drop (v +
   1) := by(rw [List.drop_drop]; congr 1; om); bc c2 : a ∈ (B.take l.leafCount).flatten; ex by(ob ⟨k, hk⟩ := (x3 a
   _).mpr (lf2 ⟨_, zgm hv', hav'⟩); ob ⟨c5, c6, c1⟩ := (x1 a _ k).mp hk; hv hne : v' ≠ k := fun he => hnf by(sp
   [leftWingFeathers, c2, hk]; right; om); hv hlt : v' < k := by(bn hge; ex c1 (k7 hv' zO hav')); rw [← c4]; ex k7 c5 zO
   c6); ex by(rw [t9 (by om : l.leafCount ≤ B.length) zO, lma] at hp; rw [← c4]; ex y7 a r (B.drop l.leafCount) v' hv'
   zS hav' (hp.resolve_left c2) fun hh => hnf by(sp [leftWingFeathers, c2]; ex ⟨v', hh, by(om)⟩))))
private theorem k5 {α : Type*} [DecidableEq α] (a : α) (t : BTree) (B : List (List α)) (v : Nat) (hv : v < B.length)
 (h : B.length = t.leafCount) (c2 : a ∈ B[v]) (hd : a ∈ (B.drop (v + 1)).flatten) (c1 : v ∉ rwf a t B) : a ∈ (B.take
 v).flatten := by(hv hr := y0 B; let v' := t.leafCount - 1 - v; hv hv' : v' < (rvb B).length := by(rw [hr.1]; om);
 hv s1 := w7 (B := B) (l := v + 1) (r := v') zO; hv s2 := w7 (B := B) (l := v) (r := v' + 1) zO; hv hav' : a ∈ (rvb
 B)[v']'hv' := by(rw [hr.2.2.2 v' zO, lmr]; simpa [show B.length - 1 - v' = v by om] using c2); hv ho := y7 a t.rev (rvb
 B) v' hv' by(rw [hr.1, h, BTree.rev_leafCount]) hav' by(rw [s1.1, (y0 _).2.2.1, lmr]; ex hd) (fun hh => c1 ((y1 a t B
 h).1.2 v zO |>.mp hh)); rwa [s2.2, (y0 _).2.2.1, lmr] at ho)
private theorem q4 {α : Type*} {a b : α} (hab : a ≠ b) : ∀ L : List α, a ∈ L → b ∈ L → [a, b].Sublist L ∨ [b, a].Sublist
 L
 | [], ha, _ => by(simp at ha)
 | x :: xs, ha, hb => by(rc lc1 ha with rfl | hax <;> rc lc1 hb with h | hbx; ex absurd h.symm hab; ex Oil (lcc a
   (zss.mpr hbx)); ex by(sb h; ex Oir (lcc b (zss.mpr hax))); ex (q4 hab xs hax hbx).imp (List.Sublist.cons x)
   (List.Sublist.cons x))
/-- Nesting predicate for `a, b` around prefix `P` and suffix `S`. -/
def AreNested {α : Type*} (a b : α) (P S : List α) : Prop :=
 ([a, b].Sublist P ∧ [b, a].Sublist S) ∨ ([b, a].Sublist P ∧ [a, b].Sublist S)
private theorem AreNested.mono {α : Type*} {a b : α} {P₁ P₂ S₁ S₂ : List α} (h : AreNested a b P₁ S₁) (hP : P₁.Sublist
 P₂) (hS : S₁.Sublist S₂) : AreNested a b P₂ S₂ :=
 h.imp (fun ⟨h1, h2⟩ => ⟨h1.trans hP, h2.trans hS⟩) (fun ⟨h1, h2⟩ => ⟨h1.trans hP, h2.trans hS⟩)
private theorem AreNested.symm {α : Type*} {a b : α} {P S : List α} (h : AreNested a b P S) : AreNested b a P
 S := Or.symm h
private theorem AreNested.of_reverse {α : Type*} {a b : α} {P S : List α} (h : AreNested a b S.reverse P.reverse) :
 AreNested a b P S := by(hv hr : ∀ (x y : α) (L : List α), [x, y].Sublist L.reverse → [y, x].Sublist L := fun _ _ _
 hs => by(simpa using List.reverse_sublist.mpr hs); ex h.imp (fun ⟨h1, h2⟩ => ⟨hr b a P h2, hr a b S h1⟩) (fun ⟨h1,
 h2⟩ => ⟨hr a b P h2, hr b a S h1⟩))
private theorem k3 {α : Type*} {l r : BTree} {B : List (List α)} {v : Nat} (hv : v < B.length) (h : B.length =
 l.leafCount + r.leafCount) : (B.take l.leafCount).length = l.leafCount ∧ (B.drop l.leafCount).length = r.leafCount ∧ (∀
 c1 : v < l.leafCount, (B.take l.leafCount).take v = B.take v ∧ (B.drop (v + 1)).flatten = ((B.take l.leafCount).drop (v
 + 1)).flatten ++ (B.drop l.leafCount).flatten ∧ ∀ x ∈ B[v], x ∈ (B.take l.leafCount)[v]'by(sp [h]; om) ∧ x ∈ (B.take
 l.leafCount).flatten) ∧ (∀ c2 : l.leafCount ≤ v, v - l.leafCount < (B.drop l.leafCount).length ∧ (B.take v).flatten =
 (B.take l.leafCount).flatten ++ ((B.drop l.leafCount).take (v - l.leafCount)).flatten ∧ (B.drop l.leafCount).drop (v -
 l.leafCount + 1) = B.drop (v + 1) ∧ ∀ x ∈ B[v], x ∈ (B.drop l.leafCount)[v - l.leafCount]'by(sp [h]; om) ∧ x ∈ (B.drop
 l.leafCount).flatten) :=
 ⟨by(simp; om), by(simp; om),
   fun c1 => ⟨by(rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt c1)]), t8 zO c1,
     fun x hx => ⟨by(simpa [lgt] using hx), k9 hv c1 hx⟩⟩,
   fun c2 => ⟨by(simp; om), t9 zO c2, by(rw [List.drop_drop]; congr 1; om),
     fun x hx => ⟨by(so [lgd]; convert hx using 2; om), k7 hv c2 hx⟩⟩⟩
private theorem v6 {α : Type*} [DecidableEq α] {a b : α} (c5 : a ≠ b) : ∀ (t : BTree) (B : List (List α)) (v : Nat)
 (hv : v < B.length) (Rt : List α), B.length = t.leafCount → a ∈ B[v] → b ∈ B[v] → a ∈ (B.take v).flatten → b ∈ (B.take
 v).flatten → v ∉ lwf a t B → v ∉ lwf b t B → a ∈ Rt → b ∈ Rt → AreNested a b (B.take v).flatten ((B.drop (v +
 1)).flatten ++ Rt)
 | .leaf, _, v, _, _, h, _, _, hp, _, _, _, _, _ => by(have : v = 0 := by(sp [BTree.leafCount] at h; om); sb this; simp
   at hp)
 | .bin l r, B, v, hv, Rt, h, hav, hbv, hap, hbp, hna, hnb, haR, hbR => by(so [BTree.leafCount] at h; ob ⟨hL, hR, sL,
   sR⟩ := k3 hv h; bc c8 : v < l.leafCount; ex by(ob ⟨c1, c4, hm⟩ := sL c8; rw [← c1, c4, laa]; ex v6 c5 l _ v zO
   ((B.drop l.leafCount).flatten ++ Rt) hL (hm a hav).1 (hm b hbv).1 (c1.symm ▸ hap) (c1.symm ▸ hbp) (fun hh => hna
   by(sp [leftWingFeathers, (hm a hav).2, hh])) (fun hh => hnb by(sp [leftWingFeathers, (hm b hbv).2, hh])) (zmar _ haR)
   (zmar _ hbR)); ex by(ob ⟨hv', c1, c4, hm⟩ := sR zO; let v' := v - l.leafCount; bc c3 : a ∈ (B.take
   l.leafCount).flatten <;> bc c2 : b ∈ (B.take l.leafCount).flatten; ex by(hv s1 := y7 a (.bin l r) B v hv by(sp
   [BTree.leafCount, h]) hav hap hna; hv s2 := y7 b (.bin l r) B v hv by(sp [BTree.leafCount, h]) hbv hbp hnb; rc q4 c5
   _ c3 c2 with h1 | h1; ex Oil ⟨h1.trans (c1 ▸ zsal _ _), zsa (zss.mpr s2) (zss.mpr haR)⟩; ex Oir ⟨h1.trans (c1 ▸ zsal
   _ _), zsa (zss.mpr s1) (zss.mpr hbR)⟩); ex by(hv c6 := (c1 ▸ lma).mp hbp |>.resolve_left c2; hv s2 := c4 ▸ y7 b r _
   v' hv' hR (hm b hbv).1 c6 (fun hh => hnb by(sp [leftWingFeathers, c2]; ex ⟨v', hh, by(om)⟩)); rw [c1]; ex Oil ⟨zsa
   (zss.mpr c3) (zss.mpr c6), zsa (zss.mpr s2) (zss.mpr haR)⟩); ex by(hv c7 := (c1 ▸ lma).mp hap |>.resolve_left c3;
   hv s1 := c4 ▸ y7 a r _ v' hv' hR (hm a hav).1 c7 (fun hh => hna by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(om)⟩));
   rw [c1]; ex Oir ⟨zsa (zss.mpr c2) (zss.mpr c7), zsa (zss.mpr s1) (zss.mpr hbR)⟩); ex by(rw [c1, ← c4]; ex (v6 c5 r _
   v' hv' Rt hR (hm a hav).1 (hm b hbv).1 ((c1 ▸ lma).mp hap |>.resolve_left c3) ((c1 ▸ lma).mp hbp |>.resolve_left c2)
   (fun hh => hna by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(om)⟩)) (fun hh => hnb by(sp [leftWingFeathers, c2];
   ex ⟨v', hh, by(om)⟩)) haR hbR).mono (zsar _ _) (lsr _))))
private theorem f4 {α : Type*} [DecidableEq α] {a b : α} : ∀ (u : BTree) (B : List (List α)) (v : Nat) (hv : v <
 B.length) (Lt Rt : List α), B.length = u.leafCount → a ∈ B[v] → b ∈ B[v] → a ∈ Lt → a ∈ (B.drop (v + 1)).flatten → v ∉
 rwf a u B → b ∈ Rt → b ∈ (B.take v).flatten → v ∉ lwf b u B → AreNested a b (Lt ++ (B.take v).flatten) ((B.drop (v +
 1)).flatten ++ Rt)
 | .leaf, _, v, _, _, _, h, _, _, _, _, _, _, hp, _ => by(have : v = 0 := by(sp [BTree.leafCount] at h; om); sb this;
   simp at hp)
 | .bin l r, B, v, hv, Lt, Rt, h, hav, hbv, haL, has, hna, hbR, hbp, hnb => by(so [BTree.leafCount] at h; ob ⟨hL, hR,
   sL, sR⟩ := k3 hv h; bc c7 : v < l.leafCount; ex by(ob ⟨c1, c2, hm⟩ := sL c7; hv c5 : v ∉ lwf b l (B.take
   l.leafCount) := fun hh => hnb by(sp [leftWingFeathers, (hm b hbv).2, hh]); bc c4 : a ∈ (B.drop l.leafCount).flatten;
   ex by(hv s1 := y7 b l _ v zO hL (hm b hbv).1 (c1.symm ▸ hbp) c5; rw [c2, laa]; ex Oil ⟨zsa (zss.mpr haL) (zss.mpr
   hbp), zsa (zss.mpr s1) (zss.mpr (zmal _ c4))⟩); ex by(rw [← c1, c2, laa]; ex f4 l _ v zO Lt ((B.drop
   l.leafCount).flatten ++ Rt) hL (hm a hav).1 (hm b hbv).1 haL ((c2 ▸ lma).mp has |>.resolve_right c4) (fun hh => hna
   by(sp [rightWingFeathers, c4, hh])) (zmar _ hbR) (c1.symm ▸ hbp) c5)); ex by(ob ⟨hv', c1, c2, hm⟩ := sR zO; let
   v' := v - l.leafCount; hv c6 : v' ∉ rwf a r (B.drop l.leafCount) := fun hh => hna by(sp [rightWingFeathers, (hm a
   hav).2]; ex Oir ⟨v', hh, by(om)⟩); bc c3 : b ∈ (B.take l.leafCount).flatten; ex by(hv p2 := k5 a r _ v' hv' hR (hm a
   hav).1 (c2.symm ▸ has) c6; rw [c1, ← laa]; ex Oir ⟨zsa (zss.mpr (zmar _ c3)) (zss.mpr p2), zsa (zss.mpr has) (zss.mpr
   hbR)⟩); ex by(rw [c1, ← laa, ← c2]; ex f4 r _ v' hv' (Lt ++ (B.take l.leafCount).flatten) Rt hR (hm a hav).1 (hm b
   hbv).1 (zmal _ haL) (c2.symm ▸ has) c6 hbR ((c1 ▸ lma).mp hbp |>.resolve_left c3) (fun hh => hnb by(sp
   [leftWingFeathers, c3]; ex ⟨v', hh, by(om)⟩)))))
private theorem w9 {α : Type*} [DecidableEq α] {a b : α} (c6 : a ≠ b) : ∀ (t : BTree) (B : List (List α)) (v : Nat)
 (hv : v < B.length) (Rt : List α), B.length = t.leafCount → a ∈ B[v] → b ∈ B[v] → a ∈ (B.take v).flatten → a ∈ (B.drop
 (v + 1)).flatten → v ∉ tdf a t B → v ∉ thf a t B → b ∈ (B.take v).flatten → b ∈ Rt → v ∉ lwf b t B → AreNested a b
 (B.take v).flatten ((B.drop (v + 1)).flatten ++ Rt)
 | .leaf, _, v, _, _, h, _, _, hp, _, _, _, _, _, _ => by(have : v = 0 := by(sp [BTree.leafCount] at h; om); sb this;
   simp at hp)
 | .bin l r, B, v, hv, Rt, h, hav, hbv, hap, has, hda, hha, hbp, hbR, hnb => by(so [BTree.leafCount] at h; ob ⟨hL, hR,
   sL, sR⟩ := k3 hv h; bc d0 : v < l.leafCount; ex by(ob ⟨c1, c2, hm⟩ := sL d0; hv c7 : v ∉ lwf b l (B.take
   l.leafCount) := fun hh => hnb by(sp [leftWingFeathers, (hm b hbv).2, hh]); rw [← c1, c2, laa]; bc c4 : a ∈ (B.drop
   l.leafCount).flatten; ex v6 c6 l _ v zO ((B.drop l.leafCount).flatten ++ Rt) hL (hm a hav).1 (hm b hbv).1 (c1.symm ▸
   hap) (c1.symm ▸ hbp) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, c4, hh])) c7 (zmal _ c4) (zmar _ hbR);
   ex w9 c6 l _ v zO ((B.drop l.leafCount).flatten ++ Rt) hL (hm a hav).1 (hm b hbv).1 (c1.symm ▸ hap) ((c2 ▸ lma).mp
   has |>.resolve_right c4) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, c4, hh])) (fun hh => hha by(sp
   [treeHawkFeathers, (hm a hav).2, c4, hh])) (c1.symm ▸ hbp) (zmar _ hbR) c7); ex by(ob ⟨hv', c1, c2, hm⟩ := sR zO; let
   v' := v - l.leafCount; bc c5 : a ∈ (B.take l.leafCount).flatten; ex by(hv c8 : v' ∉ rwf a r (B.drop
   l.leafCount) := fun hh => hha by(sp [treeHawkFeathers, c5, (hm a hav).2]; ex ⟨v', hh, by(om)⟩); bc c3 : b ∈ (B.take
   l.leafCount).flatten; ex by(hv p2 := k5 a r _ v' hv' hR (hm a hav).1 (c2.symm ▸ has) c8; rw [c1]; ex Oir ⟨zsa
   (zss.mpr c3) (zss.mpr p2), zsa (zss.mpr has) (zss.mpr hbR)⟩); ex by(rw [c1, ← c2]; ex f4 r _ v' hv' (B.take
   l.leafCount).flatten Rt hR (hm a hav).1 (hm b hbv).1 c5 (c2.symm ▸ has) c8 hbR ((c1 ▸ lma).mp hbp |>.resolve_left c3)
   (fun hh => hnb by(sp [leftWingFeathers, c3]; ex ⟨v', hh, by(om)⟩)))); ex by(hv c9 := (c1 ▸ lma).mp
   hap |>.resolve_left c5; bc c3 : b ∈ (B.take l.leafCount).flatten; ex by(rw [c1]; ex Oir ⟨zsa (zss.mpr c3) (zss.mpr
   c9), zsa (zss.mpr has) (zss.mpr hbR)⟩); ex by(rw [c1, ← c2]; ex (w9 c6 r _ v' hv' Rt hR (hm a hav).1 (hm b hbv).1 c9
   (c2.symm ▸ has) (fun hh => hda by(sp [treeDoveFeathers, c5]; ex ⟨v', hh, by(om)⟩)) (fun hh => hha by(sp
   [treeHawkFeathers, c5]; ex ⟨v', hh, by(om)⟩)) ((c1 ▸ lma).mp hbp |>.resolve_left c3) hbR (fun hh => hnb by(sp
   [leftWingFeathers, c3]; ex ⟨v', hh, by(om)⟩))).mono (zsar _ _) (lsr _)))))
private theorem s3 {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) : ∀ (n : Nat) (t : BTree), t.leafCount = n → ∀
 (B : List (List α)) (v : Nat) (hv : v < B.length), B.length = t.leafCount → a ∈ B[v] → b ∈ B[v] → a ∈ (B.take
 v).flatten → a ∈ (B.drop (v + 1)).flatten → b ∈ (B.take v).flatten → b ∈ (B.drop (v + 1)).flatten → v ∉ tdf a t B → v ∉
 thf a t B → v ∉ tdf b t B → v ∉ thf b t B → AreNested a b (B.take v).flatten (B.drop (v + 1)).flatten := fun n =>
 Nat.strong_induction_on n fun n ih t htn B v hv h hav hbv hap has hbp hbs hda hha hdb hhb => by
  hv stepL : ∀ (l r : BTree) (B : List (List α)) (v : Nat) (hv : v < B.length),
    l.leafCount + r.leafCount = n → B.length = l.leafCount + r.leafCount → v < l.leafCount →
    a ∈ B[v] → b ∈ B[v] → a ∈ (B.take v).flatten → a ∈ (B.drop (v + 1)).flatten →
    b ∈ (B.take v).flatten → b ∈ (B.drop (v + 1)).flatten →
    v ∉ tdf a (.bin l r) B → v ∉ thf a (.bin l r) B →
    v ∉ tdf b (.bin l r) B → v ∉ thf b (.bin l r) B →
    AreNested a b (B.take v).flatten (B.drop (v + 1)).flatten :=
   fun l r B v hv hlr h hvL hav hbv hap has hbp hbs hda hha hdb hhb => by
    ob ⟨hL, _, sL, _⟩ := k3 hv h; ob ⟨htk, hdr, hm⟩ := sL hvL; rw [← htk, hdr]; bc haR : a ∈ (B.drop
     l.leafCount).flatten <;> bc hbR : b ∈ (B.drop l.leafCount).flatten; ex v6 hab l _ v zO _ hL (hm a hav).1 (hm b
     hbv).1 (htk.symm ▸ hap) (htk.symm ▸ hbp) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun
     hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR, hh])) haR hbR
    · ex (w9 hab.symm l _ v zO _ hL (hm b hbv).1 (hm a hav).1 (htk.symm ▸ hbp)
            ((hdr ▸ lma).mp hbs |>.resolve_right hbR)
            (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR, hh]))
            (fun hh => hhb by(sp [treeHawkFeathers, (hm b hbv).2, hbR, hh])) (htk.symm ▸ hap) haR
            (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh]))).symm
    ex w9 hab l _ v zO _ hL (hm a hav).1 (hm b hbv).1 (htk.symm ▸ hap) ((hdr ▸ lma).mp has |>.resolve_right haR) (fun
     hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun hh => hha by(sp [treeHawkFeathers, (hm a hav).2,
     haR, hh])) (htk.symm ▸ hbp) hbR (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR, hh])); ex by(hv hl_lt :
     l.leafCount < n := by(have := r.leafCount_pos; om); ex (ih l.leafCount hl_lt l rfl _ v zO hL (hm a hav).1 (hm b
     hbv).1 (htk.symm ▸ hap) ((hdr ▸ lma).mp has |>.resolve_right haR) (htk.symm ▸ hbp) ((hdr ▸ lma).mp
     hbs |>.resolve_right hbR) (fun hh => hda by(sp [treeDoveFeathers, (hm a hav).2, haR, hh])) (fun hh => hha by(sp
     [treeHawkFeathers, (hm a hav).2, haR, hh])) (fun hh => hdb by(sp [treeDoveFeathers, (hm b hbv).2, hbR, hh])) (fun
     hh => hhb by(sp [treeHawkFeathers, (hm b hbv).2, hbR, hh]))).mono (lsr _) (zsal _ _))
  cases t with
  | leaf => ex by(have : v = 0 := by(sp [BTree.leafCount] at h; om); sb this; simp at hap)
  | bin l r => ex by(so [BTree.leafCount] at h htn; bc hvL : v < l.leafCount; ex stepL l r B v hv htn h hvL hav hbv hap
    has hbp hbs hda hha hdb hhb; ex by(hv hr := y0 B; let v' := l.leafCount + r.leafCount - 1 - v; hv hv' : v' < (rvb
    B).length := by(rw [hr.1]; om); hv s1 := w7 (B := B) (l := v + 1) (r := v') zO; hv s2 := w7 (B := B) (l := v)
    (r := v' + 1) zO; hv mB : ∀ x ∈ B[v], x ∈ (rvb B)[v']'hv' := fun x hx => by(rw [hr.2.2.2 v' zO, lmr]; simpa [show
    B.length - 1 - v' = v by om] using hx); hv hth : ∀ x, v ∉ tdf x (.bin l r) B → v' ∉ thf x (.bin r.rev l.rev) (rvb
    B) := fun x hdx hx => by(hv h1 := (y1 x (.bin r.rev l.rev) (rvb B) by(rw [hr.1, h]; sp [BTree.leafCount]; om)).2.2
    v' by(sp [BTree.leafCount]; om); hv hrr : btr (.bin r.rev l.rev) = .bin l r := by(sp [BTree.rev]); rw [hrr, hr.2.1]
    at h1; ex hdx by(convert h1.mpr hx using 1; sp [BTree.leafCount]; om)); hv htd : ∀ x, v ∉ thf x (.bin l r) B → v' ∉
    tdf x (.bin r.rev l.rev) (rvb B) := fun x hhx hx => hhx ((y1 x (.bin l r) B h).2.2 v by(sp [BTree.leafCount];
    om) |>.mp hx); hv hres := stepL r.rev l.rev (rvb B) v' hv' zS by(rw [hr.1, h]; simp; om) zS (mB a hav) (mB b hbv)
    by(rw [s1.1, (y0 _).2.2.1, lmr]; ex has) by(rw [s2.2, (y0 _).2.2.1, lmr]; ex hap) by(rw [s1.1, (y0 _).2.2.1, lmr];
    ex hbs) by(rw [s2.2, (y0 _).2.2.1, lmr]; ex hbp) (htd a hha) (hth a hda) (htd b hhb) (hth b hdb); rw [s1.1, s2.2,
    (y0 _).2.2.1, (y0 _).2.2.1] at hres; ex AreNested.of_reverse hres))
/-- Pettie (2015) Lemma 4.3: non-wingtip, non-feather leaf `v` containing `a ≠ b` implies `AreNested a b`. -/
theorem btree_lemma43_nested {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) : ∀ (t : BTree) (B : List (List α))
 (v : Nat) (hv : v < B.length), B.length = t.leafCount → a ∈ B[v] → b ∈ B[v] → a ∈ (B.take v).flatten → a ∈ (B.drop (v +
 1)).flatten → b ∈ (B.take v).flatten → b ∈ (B.drop (v + 1)).flatten → v ∉ treeDoveFeathers a t B → v ∉ treeHawkFeathers
 a t B → v ∉ treeDoveFeathers b t B → v ∉ treeHawkFeathers b t B → AreNested a b (B.take v).flatten (B.drop (v +
 1)).flatten :=
 fun t => s3 hab t.leafCount t rfl
/-- Substitute a list of child binary trees `subs` into the leaves of `tHat` left-to-right. -/
def composeTree : BTree → List BTree → BTree
 | .leaf, ts => ts.headD .leaf
 | .bin l r, ts => .bin (composeTree l (ts.take l.leafCount)) (composeTree r (ts.drop l.leafCount))
private theorem x9 : ∀ (tHat : BTree) (subs : List BTree), subs.length = tHat.leafCount → (composeTree
 tHat subs).leafCount = (subs.map BTree.leafCount).sum
 | .leaf, [t], _ => by
  sp [composeTree] | .leaf, [],
   h => by sp [BTree.leafCount] at h | .leaf, _ :: _ :: _, h => by sp [BTree.leafCount] at h
 | .bin l r, subs, h => by(so [BTree.leafCount] at h; so [composeTree, BTree.leafCount, x9 l (subs.take l.leafCount) zS,
   x9 r (subs.drop l.leafCount) zS]; (conv_rhs => rw [← ltd l.leafCount subs, List.map_append, List.sum_append]))
private theorem o6 {β : Type*} (c1 : BTree) (c2 : List BTree) (G : List (List β)) (hs : c2.length = c1.leafCount) (hG :
 G.length = c1.leafCount) (hm : ∀ q (hq : q < c1.leafCount), (c2[q]'(hs.symm ▸ hq)).leafCount = (G[q]'(hG.symm ▸
 hq)).length) : (composeTree c1 c2).leafCount = G.flatten.length := by(rw [x9 c1 c2 hs, llfl]; congr 1; apply leg by(sp
 [hs, hG]); intro q h1 _; sp [hm q by(sp [hs] at h1; ex h1)])
private theorem m6 : ∀ (c2 : BTree) (c1 : List BTree), c1.length = c2.leafCount → (composeTree c2 c1).rev = composeTree
 c2.rev (c1.reverse.map btr)
 | .leaf, [_], _ => by
  sp [composeTree, BTree.rev] | .leaf, [],
   h => by sp [BTree.leafCount] at h | .leaf, _ :: _ :: _, h => by sp [BTree.leafCount] at h
 | .bin l r, c1, h => by(so [BTree.leafCount] at h; hv hL : (c1.take l.leafCount).length = l.leafCount := by(simp; om);
   hv hR : (c1.drop l.leafCount).length = r.leafCount := by(simp; om); hv h1 : c1 = c1.take l.leafCount ++ c1.drop
   l.leafCount := (ltd _ _).symm; hv s1 : c1.reverse.take r.leafCount = (c1.drop
   l.leafCount).reverse := by((conv_lhs => rw [h1, lra]); rw [List.take_append_of_le_length by(sp [hR]), ltll by(sp
   [hR])]); hv s2 : c1.reverse.drop r.leafCount = (c1.take l.leafCount).reverse := by((conv_lhs => rw [h1, lra]); rw
   [List.drop_append_of_le_length by(sp [hR])]; sp [hR]); so [composeTree, BTree.rev, BTree.rev_leafCount, ← lmt, ← lmd,
   s1, s2, m6 l _ hL, m6 r _ hR])
private theorem v2 {β : Type*} (L : List β) {k q : Nat} (hq : q < L.length) (hk : k ≤ q) : (L.drop k)[q - k]'by(simp;
 om) = L[q]'hq := by sp [lgd]; congr 1; om
private theorem t2 {α : Type*} (a : α) (l r : BTree) (c1 : List BTree) (G : List (List (List α))) (hs : c1.length =
 l.leafCount + r.leafCount) (hG : G.length = l.leafCount + r.leafCount) (hm : ∀ q (h : q < l.leafCount + r.leafCount),
 (c1[q]'(hs.symm ▸ h)).leafCount = (G[q]'(hG.symm ▸ h)).length) : (c1.take l.leafCount).length = l.leafCount ∧ (c1.drop
 l.leafCount).length = r.leafCount ∧ (G.take l.leafCount).length = l.leafCount ∧ (G.drop l.leafCount).length =
 r.leafCount ∧ (∀ q (h : q < l.leafCount), ((c1.take l.leafCount)[q]'by(simp; om)).leafCount = ((G.take
 l.leafCount)[q]'by(simp; om)).length) ∧ (∀ q (h : q < r.leafCount), ((c1.drop l.leafCount)[q]'by(simp; om)).leafCount =
 ((G.drop l.leafCount)[q]'by(simp; om)).length) ∧ G.flatten.take (composeTree l (c1.take l.leafCount)).leafCount =
 (G.take l.leafCount).flatten ∧ G.flatten.drop (composeTree l (c1.take l.leafCount)).leafCount = (G.drop
 l.leafCount).flatten ∧ (a ∈ (G.take l.leafCount).flatten.flatten ↔ a ∈ ((G.map lfl).take l.leafCount).flatten) ∧ (a ∈
 (G.drop l.leafCount).flatten.flatten ↔ a ∈ ((G.map lfl).drop l.leafCount).flatten) := by(hv sL : (c1.take
 l.leafCount).length = l.leafCount := by(simp; om); hv sR : (c1.drop l.leafCount).length = r.leafCount := by(simp; om);
 hv gL : (G.take l.leafCount).length = l.leafCount := by(simp; om); hv gR : (G.drop l.leafCount).length =
 r.leafCount := by(simp; om); hv mL : ∀ q (h : q < l.leafCount), ((c1.take l.leafCount)[q]'(sL.symm ▸ h)).leafCount =
 ((G.take l.leafCount)[q]'(gL.symm ▸ h)).length := fun q h => by(so [lgt]; ex hm q zO); hv mR : ∀ q (h : q <
 r.leafCount), ((c1.drop l.leafCount)[q]'(sR.symm ▸ h)).leafCount = ((G.drop l.leafCount)[q]'(gR.symm ▸
 h)).length := fun q h => by(so [lgd]; ex hm (l.leafCount + q) zO); hv lc := o6 l (c1.take l.leafCount) (G.take
 l.leafCount) sL gL mL; hv fl : G.flatten = (G.take l.leafCount).flatten ++ (G.drop l.leafCount).flatten := by(rw [←
 lfa, ltd]); ex ⟨sL, sR, gL, gR, mL, mR, by(rw [lc, fl, List.take_left]), by(rw [lc, fl, List.drop_left]), by(rw [← lmt,
 g6]), by(rw [← lmd, g6])⟩)
private theorem g3 {α : Type*} [DecidableEq α] (a : α) (G : List (List (List α))) (k q : Nat) (hk : k ≤ G.length) : (fIo
 a (G.map lfl) = some q → q < k → fIo a ((G.take k).map lfl) = some q ∧ a ∈ ((G.map lfl).take k).flatten) ∧ (fIo a
 (G.map lfl) = some q → k ≤ q → fIo a ((G.drop k).map lfl) = some (q - k) ∧ a ∉ ((G.map lfl).take k).flatten) ∧ (lIo a
 (G.map lfl) = some q → q < k → lIo a ((G.take k).map lfl) = some q ∧ a ∉ ((G.map lfl).drop k).flatten) ∧ (lIo a (G.map
 lfl) = some q → k ≤ q → lIo a ((G.drop k).map lfl) = some (q - k) ∧ a ∈ ((G.map lfl).drop k).flatten) := by(rf ⟨fun hf
 hqk => ?_, fun hf hkq => ?_, fun hl hqk => ?_, fun hl hkq => ?_⟩; ex by(ob ⟨hq, ha, hp⟩ := (x0 a _ q).mp hf; ex ⟨(x0 a
 _ q).mpr ⟨by(simp; om), by(simpa using ha), by(rwa [lmt, List.take_take, Nat.min_eq_left (Nat.le_of_lt hqk)])⟩, k9 hq
 hqk ha⟩); ex by(ob ⟨hq, ha, hp⟩ := (x0 a _ q).mp hf; hv hn : a ∉ ((G.map lfl).take k).flatten := fun h => hp ((a5
 (List.take_sublist _ _)).subset by(rwa [show (G.map List.flatten).take k = ((G.map List.flatten).take q).take
 k by rw [List.take_take, Nat.min_eq_left hkq]] at h)); rf ⟨(x0 a _ (q - k)).mpr ⟨by(simp at hq ⊢; om), by(so [lgm, lgd,
 show k + (q - k) = q by om]; simpa using ha), fun h => hp by(rw [t9 zS hkq, ← lmd]; ex zmar _ h)⟩, hn⟩); ex by(ob ⟨hq,
 ha, hs⟩ := (x1 a _ q).mp hl; hv hn : a ∉ ((G.map lfl).drop k).flatten := fun h => hs ((a5 (List.drop_sublist _
 _)).subset by(rwa [show (G.map List.flatten).drop k = ((G.map List.flatten).drop (q + 1)).drop (k - (q +
 1)) by rw [List.drop_drop]; congr 1; om] at h)); rf ⟨(x1 a _ q).mpr ⟨by(simp; om), by(simpa using ha), fun h => hs
 by(rw [t8 zS hqk, ← lmt]; ex zmal _ h)⟩, hn⟩); ex by(ob ⟨hq, ha, hs⟩ := (x1 a _ q).mp hl; ex ⟨(x1 a _ (q - k)).mpr
 ⟨by(simp at hq ⊢; om), by(so [lgm, lgd, show k + (q - k) = q by om]; simpa using ha), by(rwa [lmd, List.drop_drop, show
 k + (q - k + 1) = q + 1 by om])⟩, k7 hq hkq ha⟩))
private theorem m5 {α : Type*} [DecidableEq α] (a : α) : ∀ (c2 : BTree) (c1 : List BTree) (G : List (List (List α)))
 (qf : Nat) (hq : qf < G.length) (hs : c1.length = c2.leafCount) (hG : G.length = c2.leafCount), (∀ q (h : q <
 c2.leafCount), (c1[q]'(hs.symm ▸ h)).leafCount = (G[q]'(hG.symm ▸ h)).length) → fIo a (G.map lfl) = some qf → (lwf a
 (composeTree c2 c1) G.flatten).length = (lwf a c2 (G.map lfl)).length + (lwf a (c1[qf]'(hs.symm ▸ hG ▸ hq))
 G[qf]).length
 | .leaf, c1, G, qf, _, hs, hG, _, _ => by
  have : qf = 0 := by(sp [BTree.leafCount] at hG; om); sb this
  match c1, G, hs, hG with | [_], [_], _, _ => sp [composeTree, leftWingFeathers]
 | .bin l r, c1, G, qf, hq, hs, hG, hm, hfst => by
  so [BTree.leafCount] at hs hG; ob ⟨sL, sR, gL, gR, mL, mR, c6, d2, c4, c3⟩ := t2 a l r c1 G hs hG hm; hv sh := g3 a G
   l.leafCount qf zO; so [composeTree, leftWingFeathers, c6, d2]; bc c7 : qf < l.leafCount
  · ob ⟨d1, c5⟩ := sh.1 hfst c7; hv ih := m5 a l _ _ qf zO sL gL mL d1; so [lgt, lmt] at ih; so [c4.mpr c5, c5,
     ↓reduceIte, lla]
    hv ho :
     (match lIo a (G.drop l.leafCount).flatten with
       | some k => [(composeTree l (c1.take l.leafCount)).leafCount + k] | none => []).length =
     (match lIo a ((G.map lfl).drop l.leafCount) with | some k => [l.leafCount + k] | none => []).length := by
     bc hR : a ∈ (G.drop l.leafCount).flatten.flatten; ex by(ob ⟨k1, c9⟩ := (x3 a _).mpr hR; ob ⟨k2, c8⟩ := (x3 a _).mpr
      (c3.mp hR); sp [c9, c8])
     · hv h1 : lIo a (G.drop l.leafCount).flatten = none := by cases h : lIo a _ with
       | none => rfl
       | some k => ex absurd ((x3 a _).mp ⟨k, h⟩) hR
       hv h2 : lIo a ((G.map lfl).drop l.leafCount) = none := by cases h : lIo a _ with
       | none => rfl
       | some k => ex absurd (c3.mpr ((x3 a _).mp ⟨k, h⟩)) hR
       sp [h1, h2]
    rw [ih, ho]; om
  ex by(ob ⟨d0, c5⟩ := sh.2.1 hfst zO; hv ih := m5 a r _ _ (qf - l.leafCount) zO sR gR mR d0; so [show a ∉ (G.take
   l.leafCount).flatten.flatten from fun h => c5 (c4.mp h), c5, ↓reduceIte, llm, lmd] at ih ⊢; rw [v2 c1 (hs.symm ▸ hG ▸
   hq) zO, v2 G hq zO] at ih; ex ih)
private theorem b6 {α : Type*} [DecidableEq α] (a : α) (c1 : BTree) (c2 : List BTree) (G : List (List (List α))) (ql :
 Nat) (hq : ql < G.length) (hs : c2.length = c1.leafCount) (hG : G.length = c1.leafCount) (hm : ∀ q (h : q <
 c1.leafCount), (c2[q]'(hs.symm ▸ h)).leafCount = (G[q]'(hG.symm ▸ h)).length) (c4 : lIo a (G.map lfl) = some ql) : (rwf
 a (composeTree c1 c2) G.flatten).length = (rwf a c1 (G.map lfl)).length + (rwf a (c2[ql]'(hs.symm ▸ hG ▸ hq))
 G[ql]).length := by
 let sR := c2.reverse.map btr; let GR := G.reverse.map rvb
 hv c5 : GR.flatten = rvb G.flatten := by
  suffices ∀ H : List (List (List α)), (H.reverse.map rvb).flatten = rvb H.flatten from this G
  it H; induction H with | nil => rfl | cons g gs ih =>
   so [lrc, List.map_append, List.map_singleton, lfa, lfc, List.flatten_nil, lan, ih]; unfold revBlocks; sp [lra]
 hv c3 : GR.map lfl = rvb (G.map lfl) := by(dsimp [GR]; unfold revBlocks; rw [lmm, ← lmrv, lmm]; ex cAg (List.map
  · G.reverse) (funext fun g => (y0 g).2.2.1)); hv h1 := m5 a c1.rev sR GR (G.length - 1 - ql) by(sp [GR]; om) by(sp
  [sR, hs]) by(sp [GR, hG]) (fun q hq' => by(so [sR, GR, lgm, lgr, BTree.rev_leafCount, (y0 _).1]; rw
  [BTree.rev_leafCount] at hq'; convert hm (c1.leafCount - 1 - q) zO using 3 <;> om)) by(rw [c3, (r7 a _).1, c4]; simp);
  rw [← m6 c1 c2 hs, c5, c3, (y1 a (composeTree c1 c2) G.flatten (o6 c1 c2 G hs hG hm).symm).1.1, (y1 a c1 (G.map
  List.flatten) by(sp [hG])).1.1, show sR[G.length - 1 - ql]'by(sp [sR, hs, hG]; om) = (c2[ql]'(hs.symm ▸ hG ▸
  hq)).rev by sp [sR, lgr]; congr 2; om, show GR[G.length - 1 - ql]'by(sp [GR]; om) = revBlocks
  G[ql] by sp [GR, lgr]; congr 2; om, (y1 a _ G[ql] (hm ql (hG ▸ hq)).symm).1.1] at h1; ex h1
private theorem g5 {α : Type*} [DecidableEq α] (a : α) : ∀ (tHat : BTree) (subs : List BTree) (G : List (List (List α)))
 (hs : subs.length = tHat.leafCount) (hG : G.length = tHat.leafCount), (∀ q (h : q < tHat.leafCount), (subs[q]'(hs.symm
 ▸ h)).leafCount = (G[q]'(hG.symm ▸ h)).length) → (∀ (q₀ : Nat) (hq₀ : q₀ < G.length), (∀ (q : Nat) (hq : q < G.length),
 a ∈ G[q].flatten → q = q₀) → (tdf a (composeTree tHat subs) G.flatten).length = (tdf a (subs[q₀]'(hs.symm ▸ hG ▸ hq₀))
 G[q₀]).length ∧ (thf a (composeTree tHat subs) G.flatten).length = (thf a (subs[q₀]'(hs.symm ▸ hG ▸ hq₀))
 G[q₀]).length) ∧ (∀ (qf ql : Nat) (hf : qf < G.length) (hl : ql < G.length), qf < ql → fIo a (G.map lfl) = some qf →
 lIo a (G.map lfl) = some ql → (tdf a (composeTree tHat subs) G.flatten).length = (tdf a tHat (G.map lfl)).length + (lwf
 a (subs[qf]'(hs.symm ▸ hG ▸ hf)) G[qf]).length ∧ (thf a (composeTree tHat subs) G.flatten).length = (thf a tHat (G.map
 lfl)).length + (rwf a (subs[ql]'(hs.symm ▸ hG ▸ hl)) G[ql]).length)
 | .leaf, subs, G, hs, hG, _ => ⟨fun q₀ _ _ => by
      have : q₀ = 0 := by(sp [BTree.leafCount] at hG; om); sb this
      match subs, G, hs, hG with | [_], [_], _, _ => sp [composeTree],
      fun _ _ _ _ _ _ _ => by(sp [BTree.leafCount] at hG; om)⟩
 | .bin l r, subs, G, hs, hG, hm => by(so [BTree.leafCount] at hs hG; ob ⟨sL, sR, gL, gR, mL, mR, tkf, drf, memL,
   memR⟩ := t2 a l r subs G hs hG hm; hv iL := g5 a l _ _ sL gL mL; hv iR := g5 a r _ _ sR gR mR; cn; ex by(intro q₀ hq₀
   hu; so [composeTree, treeDoveFeathers, treeHawkFeathers, tkf, drf]; bc hqL : q₀ < l.leafCount; ex by(hv haR : a ∉
   (G.drop l.leafCount).flatten.flatten := fun h => by(rw [memR, ← lmd] at h; rc lf1 h with ⟨b, hb, hab⟩; ob ⟨k, hk,
   rfl⟩ := List.getElem_of_mem hb; so [lgm, lgd] at hab; have := hu (l.leafCount + k) by(simp at hk; om) hab; om);
   hv hsub := iL.1 q₀ zO fun q _ haq => hu q zO by(simpa [lgt] using haq); so [lgt] at hsub; bc haL : a ∈ (G.take
   l.leafCount).flatten.flatten; ex by(so [haL, haR, and_false, ↓reduceIte]; ex hsub); ex by(hv h0 : a ∉
   G[q₀].flatten := fun h => haL (memL.mpr (k9 (B := G.map lfl) zS hqL by(simpa using h))); hv hr := v7 a (composeTree r
   (subs.drop l.leafCount)) _ haR; hv hq := v7 a (subs[q₀]'(hs.symm ▸ hG ▸ hq₀)) _ h0; so [haL, haR, ↓reduceIte, llm,
   hr.1, hr.2, hq.1, hq.2, and_self])); ex by(hv haL : a ∉ (G.take l.leafCount).flatten.flatten := fun h => by(rw [memL,
   ← lmt] at h; rc lf1 h with ⟨b, hb, hab⟩; ob ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; so [llm, llt] at hk; so [lgm,
   lgt] at hab; have := hu k zO hab; om); hv hsub := iR.1 (q₀ - l.leafCount) zO fun q _ haq => by(so [lgd] at haq;
   have := hu (l.leafCount + q) zO haq; om); rw [v2 subs (hs.symm ▸ hG ▸ hq₀) zO, v2 G hq₀ zO] at hsub; so [haL,
   false_and, ↓reduceIte, llm]; ex hsub)); ex by(it qf ql hf hl hlt hfst hlst; hv sh1 := g3 a G l.leafCount qf zO;
   hv sh2 := g3 a G l.leafCount ql zO; so [composeTree, treeDoveFeathers, treeHawkFeathers, tkf, drf]; bc hfl : qf <
   l.leafCount <;> bc hll : ql < l.leafCount; ex by(ob ⟨hfL, haL⟩ := sh1.1 hfst hfl; ob ⟨hlL, haR⟩ := sh2.2.2.1 hlst
   hll; hv hsub := iL.2 qf ql zO zO hlt hfL hlL; so [lgt, lmt] at hsub; so [memL.mpr haL, haL, show a ∉ (G.drop
   l.leafCount).flatten.flatten from fun h => haR (memR.mp h), haR, and_false, ↓reduceIte]; ex hsub); ex by(ob ⟨hfL,
   haL⟩ := sh1.1 hfst hfl; ob ⟨hlR, haR⟩ := sh2.2.2.2 hlst zO; hv h1 := m5 a l _ _ qf zO sL gL mL hfL; hv h2 := b6 a r _
   _ (ql - l.leafCount) zO sR gR mR hlR; so [lgt, lmt] at h1; so [lmd] at h2; rw [v2 subs (hs.symm ▸ hG ▸ hl) zO, v2 G
   hl zO] at h2; so [memL.mpr haL, memR.mpr haR, haL, haR, and_self, ↓reduceIte, llm]; ex ⟨h1, h2⟩); om; ex by(ob ⟨hfR,
   haL⟩ := sh1.2.1 hfst zO; ob ⟨hlR, _⟩ := sh2.2.2.2 hlst zO; hv hsub := iR.2 (qf - l.leafCount) (ql - l.leafCount) zO
   zO zO hfR hlR; so [lmd] at hsub; rw [v2 subs (hs.symm ▸ hG ▸ hf) zO, v2 G hf zO, v2 subs (hs.symm ▸ hG ▸ hl) zO, v2 G
   hl zO] at hsub; so [show a ∉ (G.take l.leafCount).flatten.flatten from fun h => haL (memL.mp h), haL, false_and,
   ↓reduceIte, llm]; ex hsub)))
/-- Total dove feathers of symbols in `S` under tree `t` on block list `B`. -/
def totalDoveFeathers {α : Type*} [DecidableEq α] (t : BTree) (S : Finset α) (B : List (List α)) : Nat :=
 ∑ a ∈ S, (treeDoveFeathers a t B).length
local notation "Tdf" => totalDoveFeathers
/-- Total hawk feathers of symbols in `S` under tree `t` on block list `B`. -/
def totalHawkFeathers {α : Type*} [DecidableEq α] (t : BTree) (S : Finset α) (B : List (List α)) : Nat :=
 ∑ a ∈ S, (treeHawkFeathers a t B).length
local notation "Thf" => totalHawkFeathers
/-- Total feathers (dove + hawk) of symbols in `S` under tree `t` on block list `B`. -/
def totalFeathers {α : Type*} [DecidableEq α] (t : BTree) (S : Finset α) (B : List (List α)) : Nat :=
 totalDoveFeathers t S B + totalHawkFeathers t S B
local notation "tfe" => totalFeathers
/-- Global symbols whose first superblock is `q`. -/
def supFstSet {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) (q : Fin G.length) : Finset α :=
 S.filter fun x => x ∈ G[q.val].flatten ∧ !hasPrevSup G q x && hasNextSup G q x
/-- Global symbols whose last superblock is `q`. -/
def supLstSet {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) (q : Fin G.length) : Finset α :=
 S.filter fun x => x ∈ G[q.val].flatten ∧ hasPrevSup G q x && !hasNextSup G q x
private theorem w0 {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) : ∀ a ∈ sgs G S, ∃ qf ql : Fin
 G.length, qf < ql ∧ fIo a (G.map lfl) = some qf.val ∧ lIo a (G.map lfl) = some ql.val ∧ a ∈ supFstSet G S qf ∧ a ∈
 supLstSet G S ql := fun a ha => by(rc ff1 ha with ⟨c9, q₁, q₂, h12, c2, d2⟩; hv hi : a ∈ (G.map lfl).flatten := lf2
 ⟨G[q₁.val].flatten, lM2 ⟨G[q₁.val], zgm _, rfl⟩, c2⟩; ob ⟨kf, c6⟩ := (x6 a _).mpr hi; ob ⟨kl, c5⟩ := (x3 a _).mpr hi;
 ob ⟨d1, c8, c4⟩ := (x0 a _ kf).mp c6; ob ⟨d0, c7, c3⟩ := (x1 a _ kl).mp c5; hv hle : kf ≤ q₁.val := by(bn h; ex c4 (k9
 (i := q₁.val) zP zO by(simpa using c2))); hv hge : q₂.val ≤ kl := by(bn h; ex c3 (k7 (i := q₂.val) zP zO by(simpa using
 d2))); let qf : Fin G.length := ⟨kf, by(simpa using d1)⟩; let ql : Fin G.length := ⟨kl, by(simpa using d0)⟩; hv c1 : qf
 < ql := by(change kf < kl; om); rf ⟨qf, ql, c1, c6, c5, ?_, ?_⟩; ex by(so [supFstSet, fmf0, bat, Bool.not_eq_true',
 hasPrevSup, hasNextSup, dte, defn, not_exists, not_and]; ex ⟨c9, by(simpa [qf] using c8), fun q' hlt hx => c4 (k9
 (i := q'.val) zP hlt by(simpa using hx)), ql, c1, by(simpa [ql] using c7)⟩); ex by(so [supLstSet, fmf0, bat,
 Bool.not_eq_true', hasPrevSup, hasNextSup, dte, defn, not_exists, not_and]; ex ⟨c9, by(simpa [ql] using c7), ⟨qf, c1,
 by(simpa [qf] using c8)⟩, fun q' hgt hx => c3 (k7 (i := q'.val) zP hgt by(simpa using hx))⟩))
private theorem o8 {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) : Set.PairwiseDisjoint (↑(fsu :
 Finset (Fin G.length))) (supFstSet G S) ∧ Set.PairwiseDisjoint (↑(fsu : Finset (Fin G.length))) (supLstSet G S) ∧
 (fsu : Finset (Fin G.length)).biUnion (supFstSet G S) = sgs G S ∧ (fsu : Finset (Fin G.length)).biUnion (supLstSet G S)
 = sgs G S := by
 rf ⟨fun q₁ _ q₂ _ hne => fdl2 fun x h1 h2 => by
      so [supFstSet, fmf0, bat, Bool.not_eq_true', hasPrevSup, defn, not_exists, not_and] at h1 h2
      rc logn (fvnn hne) with c1 | c2; { ex h2.2.2.1 q₁ c1 h1.2.1 }; { ex h1.2.2.1 q₂ c2 h2.2.1 },
    fun q₁ _ q₂ _ hne => fdl2 fun x h1 h2 => by
      so [supLstSet, fmf0, bat, Bool.not_eq_true', hasNextSup, defn, not_exists, not_and] at h1 h2
      rc logn (fvnn hne) with c1 | c2; { ex h1.2.2.2 q₂ c1 h2.2.1 }; { ex h2.2.2.2 q₁ c2 h1.2.1 },
    ?_, ?_⟩
 ex by(ext x; so [Finset.mem_biUnion, fmu, true_and]; cn; ex by(rintro ⟨q, hx⟩; so [supFstSet, fmf0, bat, hasNextSup,
  dte] at hx; rc hx.2.2.2 with ⟨q₂, c1, c5⟩; ex ff2 ⟨hx.1, q, q₂, c1, hx.2.1, c5⟩); ex by(it hx; ob ⟨qf, _, _, _, _, c4,
  _⟩ := w0 G S x hx; ex ⟨qf, c4⟩)); ex by(ext x; so [Finset.mem_biUnion, fmu, true_and]; cn; ex by(rintro ⟨q, hx⟩;
  so [supLstSet, fmf0, bat, hasPrevSup, dte] at hx; rc hx.2.2.1 with ⟨q₁, c1, c6⟩; ex ff2 ⟨hx.1, q₁, q, c1, c6,
  hx.2.1⟩); ex by(it hx; ob ⟨_, ql, _, _, _, _, c3⟩ := w0 G S x hx; ex ⟨ql, c3⟩))
private theorem x8 {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) (hS :
 G.flatten.flatten.toFinset ⊆ S) : (∀ q, (sFs G q).flatten.toFinset ⊆ supFstSet G S q ∧ (sLt G q).flatten.toFinset ⊆
 supLstSet G S q) ∧ (∑ q : Fin G.length, (supFstSet G S q).card) = (sgs G S).card ∧ (∑ q : Fin G.length, (supLstSet G S
 q).card) = (sgs G S).card := by(ob ⟨c4, c2, c3, c1⟩ := o8 G S; rf ⟨fun q => ⟨?_, ?_⟩, by(rw [← c3, Finset.card_biUnion
 c4]), by(rw [← c1, Finset.card_biUnion c2])⟩ <;> intro x hx <;> so [List.mem_toFinset, supFst, supLst, mff,
 List.mem_filter] at hx <;> ex ff2 ⟨hS (lt2 (g6 G ▸ lf2 ⟨G[q.val].flatten, lM2 ⟨G[q.val], zgm _, rfl⟩, hx.1⟩)), hx.1,
 hx.2⟩)
private theorem q8 {α : Type*} [DecidableEq α] (A : Finset α) : ∀ L : List α, (∑ a ∈ A, L.count a) ≤ L.length
 | [] => by(simp)
 | x :: xs => by(so [List.count_cons, llc, fsa]; hv h1 : (∑ a ∈ A, if x == a then 1 else 0) ≤ 1 := by(bc hx : x ∈ A;
   ex by(rw [fses x (fun a _ h => by(sp [bie, h.symm])) (fun h => absurd hx h)]; simp); ex by(rw [Finset.sum_eq_zero fun
   a ha => by(sp [bie, show x ≠ a from fun h => hx (h ▸ ha)])]; om)); have := q8 A xs; om)
/-- Unified binary-tree feather composition bounds (Pettie 2015 Recurrences 5.1 & 7.6) for dove and hawk feathers. -/
theorem composeTree_totalFeathers_bounds {α : Type*} [DecidableEq α] (tHat : BTree) (subs : List BTree) (G : List (List
 (List α))) (S : Finset α) (hB : IsNodupBlocked G.flatten) (hs : subs.length = tHat.leafCount) (hG : G.length =
 tHat.leafCount) (hmatch : ∀ (q : Nat) (h : q < tHat.leafCount), (subs[q]'(hs.symm ▸ h)).leafCount = (G[q]'(hG.symm ▸
 h)).length) :
  let T := composeTree tHat subs
  (totalDoveFeathers T S G.flatten ≤ (∑ q : Fin G.length, totalDoveFeathers (subs[q.val]'(hs.symm ▸ hG ▸ q.isLt))
   (supLocSet G S q) (supLoc G q)) + totalDoveFeathers tHat (supGlobSet G S) (supHatBlocks G S) + (supFstBlocks
   G).flatten.length) ∧ (totalHawkFeathers T S G.flatten ≤ (∑ q : Fin G.length, totalHawkFeathers (subs[q.val]'(hs.symm
   ▸ hG ▸ q.isLt)) (supLocSet G S q) (supLoc G q)) + totalHawkFeathers tHat (supGlobSet G S) (supHatBlocks G S) +
   (supLstBlocks G).flatten.length) ∧ (totalDoveFeathers T S G.flatten ≤ (∑ q : Fin G.length, totalDoveFeathers
   (subs[q.val]'(hs.symm ▸ hG ▸ q.isLt)) (supLocSet G S q) (supLoc G q)) + totalDoveFeathers tHat (supGlobSet G S)
   (supHatBlocks G S) + (∑ q : Fin G.length, totalDoveFeathers (subs[q.val]'(hs.symm ▸ hG ▸ q.isLt)) (supFstSet G S q)
   (supFst G q)) + (supGlobSet G S).card) ∧ (totalHawkFeathers T S G.flatten ≤ (∑ q : Fin G.length, totalHawkFeathers
   (subs[q.val]'(hs.symm ▸ hG ▸ q.isLt)) (supLocSet G S q) (supLoc G q)) + totalHawkFeathers tHat (supGlobSet G S)
   (supHatBlocks G S) + (∑ q : Fin G.length, totalHawkFeathers (subs[q.val]'(hs.symm ▸ hG ▸ q.isLt)) (supLstSet G S q)
   (supLst G q)) + (supGlobSet G S).card) := by
 it T; let c1 : Fin G.length → BTree := fun q => subs[q.val]'(hs.symm ▸ hG ▸ q.isLt); hv e2 : ∀ q : Fin G.length, indb
  G[q.val] := fun q b hb => hB b (lf2 ⟨G[q.val], zgm q.isLt, hb⟩); hv c6 : ∀ a ∈ sgs G S, tdf a tHat (G.map lfl) = tdf a
  tHat (shb G S) ∧ thf a tHat (G.map lfl) = thf a tHat (shb G S) := fun a ha => by(hv hc := v5 a tHat (B₁ := G.map lfl)
  (B₂ := shb G S) by(sp [hG]) by(sp [supHatBlocks, hG]) fun _ _ _ => by(sp [supHatBlocks, ha]); ex ⟨hc.2.2.1,
  hc.2.2.2⟩); hv c5 : ∀ (q : Fin G.length) a, a ∈ sls G S q → ∀ q' : Fin G.length, a ∈ G[q'.val].flatten → q' = q := fun
  q a ha q' ha' => by(so [supLocSet, fmf0, bat, Bool.not_eq_true', hasPrevSup, hasNextSup, defn, not_exists, not_and]
  at ha; bn c4; rc logn (fvnn c4) with c3 | c7; { ex ha.2.2.1 q' c3 ha' }; { ex ha.2.2.2 q' c7 ha' })
 hv c2 : ∀ (q : Fin G.length) a,
   (a ∈ sls G S q → tdf a (c1 q) G[q.val] = tdf a (c1 q) (sLo G q) ∧ thf a (c1 q) G[q.val] = thf a (c1 q) (sLo G q)) ∧
   (a ∈ supFstSet G S q → tdf a (c1 q) G[q.val] = tdf a (c1 q) (sFs G q)) ∧
   (a ∈ supLstSet G S q → thf a (c1 q) G[q.val] = thf a (c1 q) (sLt G q)) := fun q a =>
  ⟨fun ha => by
      hv hc := v5 a (c1 q) (B₁ := G[q.val]) (B₂ := sLo G q) (hmatch q.val (hG ▸ q.isLt)).symm
        by(simpa [supLoc] using (hmatch q.val (hG ▸ q.isLt)).symm) fun _ _ _ => by sp [supLoc, (ff1 ha).2.2]
      ex ⟨hc.2.2.1, hc.2.2.2⟩,
     fun ha => (v5 a (c1 q) (B₁ := G[q.val]) (B₂ := sFs G q) (hmatch q.val (hG ▸ q.isLt)).symm
        by(simpa [supFst] using (hmatch q.val (hG ▸ q.isLt)).symm) fun _ _ _ => by(sp [supFst, (ff1 ha).2.2])).2.2.1,
     fun ha => (v5 a (c1 q) (B₁ := G[q.val]) (B₂ := sLt G q) (hmatch q.val (hG ▸ q.isLt)).symm
        by(simpa [supLst] using (hmatch q.val (hG ▸ q.isLt)).symm) fun _ _ _ => by(sp [supLst, (ff1 ha).2.2])).2.2.2⟩
 hv d2 : ∀ f : α → Nat, (∀ a ∈ S, a ∉ G.flatten.flatten → f a = 0) → (∑ a ∈ S, f a) = (∑ q : Fin G.length, ∑ a ∈ sls G S
  q, f a) + ∑ a ∈ sgs G S, f a := fun f hf0 => by(hv e9 : Set.PairwiseDisjoint (↑(fsu : Finset (Fin G.length))) (sls G
  S) := fun q₁ _ q₂ _ c4 => fdl2 fun x h1 h2 => c4 (c5 q₁ x h1 q₂ (ff1 h2).2.1).symm; hv e8 : Disjoint ((fsu : Finset
  (Fin G.length)).biUnion (sls G S)) (sgs G S) := fdl2 fun x h1 h2 => by(rc fb1 h1 with ⟨q, _, d6⟩; rc (ff1 h2).2 with
  ⟨q₁, q₂, e3, d3, e7⟩; rw [c5 q x d6 q₁ d3, c5 q x d6 q₂ e7] at e3; ex lt_irrefl _ e3); rw [← Finset.sum_biUnion e9, ←
  Finset.sum_union e8]; symm; rf Finset.sum_subset (Finset.union_subset (Finset.biUnion_subset.mpr fun q
  _ => Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun a haS hN => hf0 a haS fun hi => hN ?_; rw [← g6] at hi;
  rc lf1 hi with ⟨b, hb, f1⟩; ob ⟨q1, d3, rfl⟩ := List.getElem_of_mem hb; hv hq1' : q1 < G.length := by(simpa using d3);
  hv d1 : a ∈ G[q1].flatten := by(simpa using f1); bc d0 : ∃ q2 : Fin G.length, q2 ≠ ⟨q1, hq1'⟩ ∧ a ∈ G[q2.val].flatten;
  ex by(rc d0 with ⟨q2, _, d7⟩; apply Finset.mem_union_right; rc logn (fvnn ‹_›) with c3 | c7; ex ff2 ⟨haS, q2, ⟨q1,
  hq1'⟩, c3, d7, d1⟩; ex ff2 ⟨haS, ⟨q1, hq1'⟩, q2, c7, d1, d7⟩); ex by(push Not at d0; apply Finset.mem_union_left;
  rf fb2 ⟨⟨q1, hq1'⟩, fmu _, ?_⟩; so [supLocSet, fmf0, bat, Bool.not_eq_true', hasPrevSup, hasNextSup, defn, not_exists,
  not_and]; ex ⟨haS, d1, fun q' c3 h => d0 q' (Fin.ne_of_lt c3) h, fun q' c7 h => d0 q' (Fin.ne_of_gt c7) h⟩)); ob ⟨e1,
  d9, e0, d8⟩ := o8 G S; hv c8 : ∀ (tf wf : α → BTree → List (List α) → List Nat) (Wset : Fin G.length → Finset α)
  (Wsub : Fin G.length → List (List α)) (Wblks : List (List α)), Set.PairwiseDisjoint (↑(fsu : Finset (Fin G.length)))
  Wset → (fsu : Finset (Fin G.length)).biUnion Wset = sgs G S → (∀ a, a ∉ G.flatten.flatten → tf a T G.flatten = []) →
  (∀ q a, a ∈ sls G S q → (tf a T G.flatten).length = (tf a (c1 q) (sLo G q)).length) → (∀ q a, a ∈ Wset q → (tf a T
  G.flatten).length = (tf a tHat (shb G S)).length + (wf a (c1 q) G[q.val]).length) → (Wblks.flatten.length = ∑ q : Fin
  G.length, (Wsub q).flatten.length) → (∀ q a, a ∈ Wset q → (wf a (c1 q) G[q.val]).length ≤ (Wsub q).flatten.count a ∧
  (wf a (c1 q) G[q.val]).length ≤ (tf a (c1 q) (Wsub q)).length + 1) → ((∑ a ∈ S, (tf a T G.flatten).length) ≤ (∑ q :
  Fin G.length, ∑ a ∈ sls G S q, (tf a (c1 q) (sLo G q)).length) + (∑ a ∈ sgs G S, (tf a tHat (shb G S)).length) +
  Wblks.flatten.length) ∧ ((∑ a ∈ S, (tf a T G.flatten).length) ≤ (∑ q : Fin G.length, ∑ a ∈ sls G S q, (tf a (c1 q)
  (sLo G q)).length) + (∑ a ∈ sgs G S, (tf a tHat (shb G S)).length) + (∑ q : Fin G.length, ∑ a ∈ Wset q, (tf a (c1 q)
  (Wsub q)).length) + (sgs G S).card) := fun tf wf Wset Wsub Wblks hWd hWe hnil hloc hgl hWlen hWbd => by(hv e4 : (∑ a ∈
  S, (tf a T G.flatten).length) = (∑ q : Fin G.length, ∑ a ∈ sls G S q, (tf a (c1 q) (sLo G q)).length) + (∑ a ∈ sgs G
  S, (tf a tHat (shb G S)).length) + ∑ q : Fin G.length, ∑ a ∈ Wset q, (wf a (c1 q) G[q.val]).length := by(rw [d2 _ (fun
  a _ ha => by(sp [hnil a ha])), Nat.add_assoc]; congr 1; ex fsc rfl fun q _ => fsc rfl fun a ha => hloc q a ha;
  ex by(rw [← hWe, Finset.sum_biUnion hWd, Finset.sum_biUnion hWd, ← fsa]; ex fsc rfl fun q _ => by(rw [← fsa]; ex fsc
  rfl fun a ha => hgl q a ha))); hv hocc : (∑ q : Fin G.length, ∑ a ∈ Wset q, (wf a (c1 q) G[q.val]).length) ≤
  Wblks.flatten.length := by(rw [hWlen]; ex zfsl fun q _ => zlt (zfsl fun a ha => (hWbd q a ha).1) (q8 _ _)); hv htgt :
  (∑ q : Fin G.length, ∑ a ∈ Wset q, (wf a (c1 q) G[q.val]).length) ≤ (∑ q : Fin G.length, ∑ a ∈ Wset q, (tf a (c1 q)
  (Wsub q)).length) + (sgs G S).card := by(rw [show (supGlobSet G S).card = ∑ q : Fin G.length, (Wset
  q).card by rw [← hWe, Finset.card_biUnion hWd], ← fsa]; ex zfsl fun q _ => by(rw [Finset.card_eq_sum_ones, ← fsa];
  ex zfsl fun a ha => (hWbd q a ha).2)); rw [e4]; ex ⟨by(om), by(om)⟩)
 hv hD := c8 tdf lwf (supFstSet G S) (sFs G) (supFstBlocks G) e1 e0
  (fun a ha => (v7 a T _ ha).1)
  (fun q a ha => by(rw [((g5 a tHat subs G hs hG hmatch).1 q.val q.isLt (fun q' hq' ha' => cAg Fin.val (c5 q a ha ⟨q',
   hq'⟩ ha'))).1, ((c2 q a).1 ha).1]))
  (fun q a ha => by
      hv c9 : a ∈ sgs G S := e0 ▸ fb2 ⟨q, fmu _, ha⟩; ob ⟨qf, ql, c3, d5, d4, e6, _⟩ := w0 G S a c9; have : qf =
       q := by(bn c4; ex Finset.disjoint_left.mp (e1 (fmu qf) (fmu q) c4) e6 ha)
      sb this; rw [((g5 a tHat subs G hs hG hmatch).2 qf.val ql.val qf.isLt ql.isLt c3 d5 d4).1, (c6 a c9).1])
  by(unfold supFstBlocks; rw [fmf, llF, s5])
  (fun q a ha => ⟨by
      hv h1 := k0 a (c1 q) G[q.val] (hmatch q.val (hG ▸ q.isLt)).symm; rw [f9 a (e2 q)] at h1; hv hc : (sFs G
       q).flatten.count a = G[q.val].flatten.count a := by(rw [supFst, mff, lcfi]; sp [(ff1 ha).2.2])
      om, by(rw [← (c2 q a).2.1 ha]; ex f8 a _ _)⟩)
 hv hH := c8 thf rwf (supLstSet G S) (sLt G) (supLstBlocks G) d9 d8
  (fun a ha => (v7 a T _ ha).2)
  (fun q a ha => by(rw [((g5 a tHat subs G hs hG hmatch).1 q.val q.isLt (fun q' hq' ha' => cAg Fin.val (c5 q a ha ⟨q',
   hq'⟩ ha'))).2, ((c2 q a).1 ha).2]))
  (fun q a ha => by
      hv c9 : a ∈ sgs G S := d8 ▸ fb2 ⟨q, fmu _, ha⟩; ob ⟨qf, ql, c3, d5, d4, _, e5⟩ := w0 G S a c9; have : ql =
       q := by(bn c4; ex Finset.disjoint_left.mp (d9 (fmu ql) (fmu q) c4) e5 ha)
      sb this; rw [((g5 a tHat subs G hs hG hmatch).2 qf.val ql.val qf.isLt ql.isLt c3 d5 d4).2, (c6 a c9).2])
  by(unfold supLstBlocks; rw [fmf, llF, s5])
  (fun q a ha => ⟨by
      hv h1 := a8 a (c1 q) G[q.val] (hmatch q.val (hG ▸ q.isLt)).symm; rw [f9 a (e2 q)] at h1; hv hc : (sLt G
       q).flatten.count a = G[q.val].flatten.count a := by(rw [supLst, mff, lcfi]; sp [(ff1 ha).2.2])
      om, by(rw [← (c2 q a).2.2 ha]; ex a6 a _ _ (hmatch q.val (hG ▸ q.isLt)).symm)⟩)
 ex ⟨hD.1, hH.1, hD.2, hH.2⟩
private def v4 {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) (q : Fin G.length)
 (x : α) : Bool :=
 hPs G q x && hNs G q x && (decide (q.val ∈ tdf x tHat (shb G S)) || decide (q.val ∈ thf x tHat (shb G S)))
private def y4 {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) (q : Fin G.length)
 (x : α) : Bool :=
 hPs G q x && hNs G q x && !(decide (q.val ∈ tdf x tHat (shb G S)) || decide (q.val ∈ thf x tHat (shb G S)))
/-- Middle-block occurrences that are feathers of `tHat` in superblock `q`. -/
def supMidFeatherBlocks {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) : List
 (List (Fin G.length × α)) :=
 (List.finRange G.length).flatMap fun q => (G[q.val].map (List.filter (v4 tHat G S q))).map (List.map (q, ·))
/-- Middle-block occurrences that are non-feather ("good") in superblock `q`. -/
def supMidGoodBlocks {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) : List (List
 (Fin G.length × α)) :=
 (List.finRange G.length).flatMap fun q => (G[q.val].map (List.filter (y4 tHat G S q))).map (List.map (q, ·))
/-- Tagged alphabet `(q, a)` of middle feather occurrences in `G`. -/
def supMidFeatherSet {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) : Finset (Fin
 G.length × α) :=
 (Finset.univ : Finset (Fin G.length)).biUnion fun q =>
  (S.filter fun x => x ∈ G[q.val].flatten ∧ v4 tHat G S q x = true).map ⟨fun x => (q, x), fun _ _ h => (Prod.mk.inj
   h).2⟩
/-- Tagged alphabet `(q, a)` of middle non-feather ("good") occurrences in `G`. -/
def supMidGoodSet {α : Type*} [DecidableEq α] (tHat : BTree) (G : List (List (List α))) (S : Finset α) : Finset (Fin
 G.length × α) :=
 (Finset.univ : Finset (Fin G.length)).biUnion fun q =>
  (S.filter fun x => x ∈ G[q.val].flatten ∧ y4 tHat G S q x = true).map ⟨fun x => (q, x), fun _ _ h => (Prod.mk.inj
   h).2⟩
private theorem s0 {α : Type*} {a b : α} {P M S : List α} {k : Nat} (hn : AreNested a b P S) (hM : (aw a b (2 *
 k)).Sublist M) : (aw a b (2 * k + 3)).Sublist (P ++ M ++ S) ∨ (aw b a (2 * k + 3)).Sublist (P ++ M ++ S) := by
 hv hev : aw a b (2 * k + 1) = aw a b (2 * k) ++ [a] := by(rw [altWord_snoc (2 * k) a b]; simp); rc hn with ⟨hP,
  hS⟩ | ⟨hP, hS⟩; ex by(left; rw [show altWord a b (2 * k + 3) = [a, b] ++ (altWord a b (2 * k) ++
  [a]) by rw [← hev]; rfl]; simpa [laa] using zsa hP (zsa hM ((lcs b [a]).trans hS)))
 · right; rw [show altWord b a (2 * k + 3) = [b] ++ altWord a b (2 * k) ++ [a, b] by
      hv h2 : altWord a b (2 * k + 2) = altWord a b (2 * k) ++ [a, b] := by(rw [altWord_snoc (2 * k + 1) a b, hev];
       sp [laa])
      change b :: altWord a b (2 * k + 2) = _; rw [h2]; simp]
   ex zsa (zsa ((zsal [b] [a]).trans hP) hM) hS
/-- Pettie (2015) Recurrence 5.2: odd-order `5`-way superblock split into `(s-2)` feathers and `(s-3)` non-feathers. -/
theorem pettie_odd_order_superblock_decomposition {α : Type*} [DecidableEq α] {k : Nat} (hk : 1 ≤ k) (tHat : BTree) (G :
 List (List (List α))) (S : Finset α) (hG : G.length = tHat.leafCount) (hB : IsNodupBlocked G.flatten) (hAlt : IsAltFree
 (2 * k + 3) G.flatten.flatten) (hS : G.flatten.flatten.toFinset ⊆ S) :
  let s := 2 * k + 3
  (supMidTaggedBlocks G).flatten.length = (supMidFeatherBlocks tHat G S).flatten.length + (supMidGoodBlocks tHat G
   S).flatten.length ∧ (IsNodupBlocked (supMidFeatherBlocks tHat G S) ∧ IsAltFree (s - 2) (supMidFeatherBlocks tHat G
   S).flatten ∧ (supMidFeatherBlocks tHat G S).length = G.flatten.length ∧ (supMidFeatherBlocks tHat G
   S).flatten.toFinset ⊆ supMidFeatherSet tHat G S ∧ (supMidFeatherSet tHat G S).card ≤ totalFeathers tHat (supGlobSet G
   S) (supHatBlocks G S)) ∧ (IsNodupBlocked (supMidGoodBlocks tHat G S) ∧ IsAltFree (s - 3) (supMidGoodBlocks tHat G
   S).flatten ∧ (supMidGoodBlocks tHat G S).length = G.flatten.length ∧ (supMidGoodBlocks tHat G S).flatten.toFinset ⊆
   supMidGoodSet tHat G S ∧ (supMidGoodSet tHat G S).card ≤ (supHatBlocks G S).flatten.length) := by
 it s; hv c4 := pettie_nivasch_superblock_decomposition (s := s) zO G S hB hAlt hS; hv c1 := c4.2.2.2.2.2.2.2.1;
  hv hmid_card := c4.2.2.2.2.2.2.2.2.2.2
 hv c3 : ∀ (q : Fin G.length) (L : List α), (L.filter (fun x => hPs G q x && hNs G q x)).length = (L.filter (v4 tHat G S
  q)).length + (L.filter (y4 tHat G S q)).length ∧ (L.filter (v4 tHat G S q)).Sublist (L.filter (fun x => hPs G q x &&
  hNs G q x)) := fun q L => by
  induction L with | nil => ex ⟨rfl, lsr []⟩ | cons x xs ih =>
   so [lFic, v4, y4]
   bc h1 : hPs G q x = true <;> bc h2 : hNs G q x = true <;>
    bc h3 : (decide (q.val ∈ tdf x tHat (shb G S)) || decide (q.val ∈ thf x tHat (shb G S))) = true <;>
    sp [h1, h2, h3, ih.1, ih.2, List.Sublist.cons] <;> om
 hv d8 : (supMidTaggedBlocks G).flatten.length = (supMidFeatherBlocks tHat G S).flatten.length + (supMidGoodBlocks
  tHat G S).flatten.length := by(unfold supMidTaggedBlocks supMidFeatherBlocks supMidGoodBlocks; so [fmf, llF,
  map_map_flatten, llm, supMid, mff, s5, ← fsa]; ex fsc rfl fun q _ => (c3 q _).1)
 hv c9 : (supMidFeatherBlocks tHat G S).flatten.Sublist (supMidTaggedBlocks G).flatten := by
  unfold supMidFeatherBlocks supMidTaggedBlocks; so [fmf, map_map_flatten, supMid, mff]
  suffices ∀ L : List (Fin G.length), (L.flatMap fun q => (G[q.val].flatten.filter (v4 tHat G S q)).map (q, ·)).Sublist
    (L.flatMap fun q => (G[q.val].flatten.filter (fun x => hPs G q x && hNs G q x)).map (q, ·)) from this _
  it L; induction L with | nil => ex lsr [] | cons q qs ih => ex zsa ((c3 q _).2.map _) ih
 hv d5 : ∀ pred : Fin G.length → α → Bool, indb ((lfr G.length).flatMap fun q => (G[q.val].map (List.filter (pred
  q))).map (List.map (q, ·))) := fun pred b hb => by(rc lF1 hb with ⟨q, _, h1⟩; rc lM1 h1 with ⟨c, hc, rfl⟩; rc lM1 hc
  with ⟨d, hd, rfl⟩; ex ((hB d (lf2 ⟨G[q.val], zgm q.isLt, hd⟩)).filter _).map fun _ _ h => (pmi h).2); hv e3 : ∀ pred :
  Fin G.length → α → Bool, ((lfr G.length).flatMap fun q => (G[q.val].map (List.filter (pred q))).map (List.map (q,
  ·))).flatten.toFinset ⊆ (fsu : Finset (Fin G.length)).biUnion fun q => (S.filter fun x => x ∈ G[q.val].flatten ∧ pred
  q x = true).map ⟨fun x => (q, x), fun _ _ h => (pmi h).2⟩ := fun pred p hp => by(so [List.mem_toFinset, fmf,
  List.mem_flatMap, map_map_flatten, List.mem_map, mff, List.mem_filter] at hp; rc hp with ⟨q, _, x, ⟨hx, c5⟩, rfl⟩;
  ex fb2 ⟨q, fmu _, Finset.mem_map.mpr ⟨x, ff2 ⟨hS (lt2 (g6 G ▸ lf2 ⟨G[q.val].flatten, lM2 ⟨G[q.val], zgm _, rfl⟩,
  hx⟩)), hx, c5⟩, rfl⟩⟩)
 hv h8 : (supMidFeatherSet tHat G S).card ≤ tfe tHat (sgs G S) (shb G S) := by
  let e4 : Fin G.length × α ↪ α × Nat := ⟨fun p => (p.2, p.1.val), fun _ _ h => Prod.ext (Fin.ext (pmi h).2) (pmi h).1⟩;
   hv e7 : (supMidFeatherSet tHat G S).map e4 ⊆ (sgs G S).biUnion fun a => (tdf a tHat (shb G S) ++ thf a tHat (shb G
   S)).toFinset.map ⟨fun i => (a, i), fun _ _ h => (pmi h).2⟩ := fun p hp => by(rc Finset.mem_map.mp hp with ⟨⟨q, x⟩,
   c6, rfl⟩; rc fb1 c6 with ⟨q', _, hxq'⟩; rc Finset.mem_map.mp hxq' with ⟨y, hy, he⟩; rc pmi he with ⟨rfl, rfl⟩; rc ff1
   hy with ⟨e5, _, c5⟩; so [v4, bat, Bool.or_eq_true, hasPrevSup, hasNextSup, dte] at c5; rc c5 with ⟨⟨⟨q1, d4, d2⟩,
   ⟨q2, d3, c7⟩⟩, h0⟩; ex fb2 ⟨y, ff2 ⟨e5, q1, q2, lt_trans d4 d3, d2, c7⟩, Finset.mem_map.mpr ⟨q'.val, lt2 (la2 h0),
   rfl⟩⟩)
  calc (supMidFeatherSet tHat G S).card = ((supMidFeatherSet tHat G S).map e4).card := (fcm _).symm
   _ ≤ _ := zfcl e7
   _ ≤ ∑ a ∈ sgs G S, ((tdf a tHat (shb G S) ++ thf a tHat (shb G S)).toFinset.map ⟨fun i => (a, i), fun _ _ h => (pmi
     h).2⟩).card := fcbl
   _ ≤ ∑ a ∈ sgs G S, ((tdf a tHat (shb G S)).length + (thf a tHat (shb G S)).length) :=
     zfsl fun a _ => by rw [fcm, ← lla]; ex List.toFinset_card_le _
   _ = tfe tHat (sgs G S) (shb G S) := by rw [fsa]; rfl
 hv h7 : (supMidGoodSet tHat G S).card ≤ (shb G S).flatten.length := by(rf zlt (zfcl (t := supMidTaggedSet G S) fun p
  hp => ?_) zO; rc fb1 hp with ⟨q, _, e9⟩; rc Finset.mem_map.mp e9 with ⟨x, hx, rfl⟩; rc ff1 hx with ⟨d6, c6, c5⟩;
  so [y4, bat] at c5; ex fb2 ⟨q, fmu _, Finset.mem_map.mpr ⟨x, ff2 ⟨d6, by(rw [supMid, mff, List.mem_filter]; ex ⟨c6,
  (bat _ _).mpr c5.1⟩)⟩, rfl⟩⟩); hv j5 : iaf (s - 3) (supMidGoodBlocks tHat G S).flatten := by(it p1 p2 f2 d7; hv c8 : ∀
  (u : Fin G.length × α) (q : Fin G.length), u ∈ ((G[q.val].map (List.filter (y4 tHat G S q))).map (List.map (q,
  ·))).flatten → q = u.1 := fun u q hm => by(rw [map_map_flatten, List.mem_map] at hm; rc hm with ⟨_, _, he⟩; ex (pmi
  he).1); ob ⟨e8, e1⟩ := unique_slice_altWord_sublist (m := G.length) (by om : 3 ≤ (s - 3) + 2) (H := fun
  q => ((G[q.val].map (List.filter (y4 tHat G S q))).map (List.map (q, ·))).flatten) (c8 p1) (c8 p2) by(simpa
  [supMidGoodBlocks, fmf] using d7); hv d9 : p1.2 ≠ p2.2 := fun he => f2 (Prod.ext e8 he); let q := p1.1; let a := p1.2;
  let b := p2.2; rw [map_map_flatten] at e1; hv d0 : (aw a b (2 * (k + 1))).Sublist (G[q.val].flatten.filter (y4 tHat G
  S q)) := by(hv hm := List.Sublist.map Prod.snd e1; rw [a2, lmm, show (Prod.snd ∘ fun x : α => (q, x)) = id from funext
  fun _ => rfl, List.map_id, mff] at hm; rwa [show s - 3 + 2 = 2 * (k + 1) by om] at hm); hv c2 : ∀ x ∈ [a, b], x ∈
  G[q.val].flatten ∧ x ∈ ((G.map lfl).take q.val).flatten ∧ x ∈ ((G.map lfl).drop (q.val + 1)).flatten ∧ q.val ∉ tdf x
  tHat (G.map lfl) ∧ q.val ∉ thf x tHat (G.map lfl) := fun x hx => by(hv e6 : x ∈ G[q.val].flatten.filter (y4 tHat G S
  q) := d0.subset by(rw [show 2 * (k + 1) = 2 * k + 2 by om]; rc lc1 hx with rfl | c7; { sp [altWord] };
  { rw [lo1 c7]; sp [altWord] }); rc liF1 e6 with ⟨c6, e0⟩; so [y4, bat, Bool.not_eq_true', Bool.or_eq_false_iff,
  hasPrevSup, hasNextSup, dte, defn] at e0; rc e0 with ⟨⟨⟨q1, d4, d2⟩, ⟨q2, d3, c7⟩⟩, d5, f1⟩; hv d6 : x ∈ sgs G
  S := ff2 ⟨hS (lt2 (g6 G ▸ lf2 ⟨G[q.val].flatten, lM2 ⟨G[q.val], zgm _, rfl⟩, c6⟩)), q1, q2, lt_trans d4 d3, d2, c7⟩;
  hv hc := v5 x tHat (B₁ := G.map lfl) (B₂ := shb G S) by(sp [hG]) by(sp [supHatBlocks, hG]) fun _ _ _ => by(sp
  [supHatBlocks, d6]); ex ⟨c6, k9 zP d4 by(simpa using d2), k7 zP d3 by(simpa using c7), hc.2.2.1.symm ▸ d5,
  hc.2.2.2.symm ▸ f1⟩); ob ⟨j3, j4, j2, h6, g2⟩ := c2 a lm0; ob ⟨j0, j1, h9, h5, g1⟩ := c2 b (lm1 a lm0);
  hv d1 := btree_lemma43_nested d9 tHat (G.map lfl) q.val zP by(sp [hG]) by(simpa using j3) by(simpa using j0) j4 j2 j1
  h9 h6 g2 h5 g1; hv e2 : ((G.map lfl).take q.val).flatten ++ G[q.val].flatten ++ ((G.map lfl).drop (q.val + 1)).flatten
  = G.flatten.flatten := by(hv h3 : G.map lfl = (G.map lfl).take q.val ++ ((G.map lfl)[q.val]'by(simp) :: (G.map
  lfl).drop (q.val + 1)) := by(rw [← ldgc]; ex (ltd q.val _).symm); hv h4 := cAg lfl h3; so [lfa, lfc, lgm, g6] at h4;
  rw [h4, laa]); rc s0 d1 (d0.trans lFis) with hb | hb; ex hAlt a b d9 (e2 ▸ hb); ex hAlt b a d9.symm (e2 ▸ hb));
  ex ⟨d8, ⟨d5 _, c1.sublist c9, flatMap_finRange_length_eq G _ (fun _ => by(simp)), e3 _, h8⟩, ⟨d5 _, j5,
  flatMap_finRange_length_eq G _ (fun _ => by(simp)), e3 _, h7⟩⟩
private theorem g7 {α : Type*} {G : List (List (List α))} (A C M : Nat) {f cF : Fin G.length → Nat} (hf : ∀ q : Fin
 G.length, f q ≤ A * (cF q + C * (G[q.val].length - 1))) (hs : (∑ q : Fin G.length, (G[q.val].length - 1)) ≤ M) : (∑ q :
 Fin G.length, f q) ≤ A * ((∑ q : Fin G.length, cF q) + C * M) := by(hv h1 := zfsl fun q (_ : q ∈
 fsu) => (by hv h := hf q; rw [nma, ← nms] at h; ex h : f q ≤ A * cF q + A * C * (G[q.val].length - 1)); rw [fsa,
 nat_sum_mul_left, nat_sum_mul_left] at h1; rw [nma A, ← nms]; ex zlt h1 (zal (zml _ hs) _))
/-- Balanced power-of-`2` split binary tree on `m` leaves (`1 ≤ m ≤ 2 ^ j`). -/
def balBTree : Nat → Nat → BTree
 | 0, _ => .leaf | j + 1, m => if m ≤ 2 ^ j then balBTree j m else .bin (balBTree j (2 ^ j)) (balBTree j (m - 2 ^ j))
private theorem v9 : ∀ (j m : Nat), 1 ≤ m → m ≤ 2 ^ j → (balBTree j m).leafCount = m
 | 0, m, h1, h2 => by(sp [balBTree, BTree.leafCount]; om)
 | j + 1, m, h1, h2 => by(so [balBTree]; bc h : m ≤ 2 ^ j; ex by(so [h, ↓reduceIte]; ex v9 j m h1 h); ex by(so [h,
   ↓reduceIte, BTree.leafCount]; hv hp : 1 ≤ 2 ^ j := zop j 2 zO; hv h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by(rw [nps];
   rg); rw [v9 j (2 ^ j) hp (le_refl _), v9 j (m - 2 ^ j) zO zO]; om))
private def x5 (W m : Nat) : List Nat := lrp (m / W) W ++ if m % W = 0 then [] else [m % W]
private def y5 {β : Type*} (W : Nat) : Nat → List β → List (List β)
 | 0, _ => [] | _ + 1, [] => [] | k + 1, L => L.take W :: y5 W k (L.drop W)
/-- Width-`W` superblock partition of `L` (`1 ≤ W`). -/
def chunkList {β : Type*} (W : Nat) (L : List β) : List (List β) := y5 W L.length L
private theorem q7 {β : Type*} {W : Nat} (hW : 1 ≤ W) : ∀ (k : Nat) (L : List β), L.length ≤ k * W →
    let G := y5 W k L
    G.flatten = L ∧ G.map lln = x5 W L.length ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ (1 ≤ L.length → 1 ≤ G.length ∧
     W * (G.length - 1) ≤ L.length - 1)
 | 0, L, h => by(have : L = [] := lz0 by(rw [Nat.zero_mul] at h; om); sb this; sp [y5, x5])
 | _ + 1, [], _ => by(sp [y5, x5])
 | k + 1, x :: xs, h => by
  set L := x :: xs with hLd; hv c4 : 1 ≤ L.length := by sp [hLd]
  bc c1 : L.length ≤ W; ex by(hv hG : y5 W (k + 1) L = [L] := by(rw [hLd]; change L.take W :: y5 W k (L.drop W) = [L];
   rw [ltll c1, List.drop_eq_nil_of_le c1]; cases k <;> rfl); dsimp only; rw [hG]; rf ⟨by(simp), ?_, fun g hg => by(simp
   at hg; sb hg; ex ⟨c4, c1⟩), fun _ => ⟨by(simp), by(simp)⟩⟩; unfold x5; bc c2 : L.length = W; ex by(sp [c2,
   Nat.div_self hW, Nat.mod_self]); ex by(rw [Nat.div_eq_of_lt zO, Nat.mod_eq_of_lt zO]; sp [show L.length ≠ 0 by om]))
  · hv hd : (L.drop W).length = L.length - W := lld; hv ih := q7 hW k (L.drop W)
     (by rw [hd]; have : (k + 1) * W = k * W + W := by(rg); om); hv hG : y5 W (k + 1) L = L.take W :: y5 W k (L.drop
     W) := by(rw [hLd]; rfl); dsimp only; rw [hG]; rf ⟨by(sp [ih.1, ltd]), ?_, ?_, fun _ => ?_⟩
    · so [lmc, lltl (by om : W ≤ L.length), ih.2.1, hd, x5,
          Nat.div_eq_sub_div hW (by om : W ≤ L.length), Nat.mod_eq_sub_mod (by om : W ≤ L.length),
          List.replicate_succ, lca]
    ex by(it g hg; rc lc1 hg with rfl | hg'; { simp; om }; { ex ih.2.2.1 g hg' }); ex by(ob ⟨_, c3⟩ := ih.2.2.2 by(rw
     [hd]; om); rf ⟨by(simp), ?_⟩; rw [show (L.take W :: y5 W k (L.drop W)).length - 1 = 1 + ((y5 W k (L.drop W)).length
     - 1) by simp; om, nma, Nat.mul_one]; rw [hd] at c3; om)
private theorem y3 {β : Type*} {W : Nat} (hW : 1 ≤ W) (L : List β) :
  let G := chunkList W L
  G.flatten = L ∧ G.map lln = x5 W L.length ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ (1 ≤ L.length → 1 ≤ G.length ∧ W
   * (G.length - 1) ≤ L.length - 1) :=
 q7 hW L.length L (zrm L.length hW)
private theorem a1 {β : Type*} {W Q : Nat} (hW : 1 ≤ W) (L : List β) (hle : L.length ≤ W * Q) : (chunkList W L).length ≤
 Q := by(bc hL : L.length = 0; ex by(have : L = [] := lz0 hL; sb this; sp [chunkList, y5]); ex by(ob ⟨_, hWle⟩ := (y3 hW
 L).2.2.2 zO; have := Nat.lt_of_mul_lt_mul_left (by om : W * ((chunkList W L).length - 1) < W * Q); om))
/-- Parameterized Ackermann derivation tree `ackTree c i j m` depending only on `(c, i, j, m)`. -/
def ackTree (c : Nat) : Nat → Nat → Nat → BTree
 | 0, j, m => balBTree (c * (j + 1)) m | _ + 1, 0, m => balBTree c m
 | i + 1, j + 1, m =>
  let w := ackP (i + 1) j; let W := w ^ c
  if m ≤ W then ackTree c (i + 1) j m
  else let lens := x5 W m; composeTree (ackTree c i (w - 1) lens.length) (lens.map (ackTree c (i + 1) j))
local notation "akT" => ackTree
private theorem f0 {c : Nat} (hc : 1 ≤ c) : ∀ (i j m : Nat), 1 ≤ m → m ≤ (ackP i j) ^ c → (akT c i j m).leafCount = m
 | 0, j, m, h1, h2 => by(so [ackTree]; apply v9 (c * (j + 1)) m h1; rw [ak0, ← Nat.pow_mul, nmc] at h2; ex h2)
 | _ + 1, 0, m, h1, h2 => by(so [ackTree]; apply v9 c m h1; simpa [ackP_succ_zero] using h2)
 | i + 1, j + 1, m, h1, h2 => by(so [ackTree]; let w := ackP (i + 1) j; let W := w ^ c; hv hw2 : 2 ≤ w := ag2 (i + 1) j;
   hv c3 : 1 ≤ W := zop c w zO; bc c1 : m ≤ W; ex by(change BTree.leafCount (if m ≤ W then akT c (i + 1) j m else _) =
   m; so [c1, ↓reduceIte]; ex f0 hc (i + 1) j m h1 c1); ex by(change BTree.leafCount (if m ≤ W then akT c (i + 1) j m
   else _) = m; so [c1, ↓reduceIte]; hv hp := y3 c3 (lrp m ()); hv c2 : (chunkList W (lrp m ())).length = (x5 W
   m).length := by(simpa using cAg lln hp.2.1); hv hQ : (x5 W m).length ≤ (ackP i (w - 1)) ^ c := by(rw [← c2]; apply a1
   c3 _; so [List.length_replicate]; simpa [ass, nmpw, w, W] using h2); hv c4 : 1 ≤ (x5 W m).length := by(rw [← c2];
   ex (hp.2.2.2 zS).1); rw [x9 _ _ by(rw [llm, f0 hc i (w - 1) _ c4 hQ]), lmm]; hv c5 : (x5 W m).map (BTree.leafCount ∘
   akT c (i + 1) j) = x5 W m := by((conv_rhs => rw [← List.map_id (x5 W m)]); rf List.map_congr_left fun l hl => ?_;
   hv hm : l ∈ (chunkList W (lrp m ())).map lln := by(rw [hp.2.1]; simpa using hl); rc lM1 hm with ⟨g, hg, rfl⟩; ob ⟨g1,
   g2⟩ := hp.2.2.1 g hg; ex f0 hc (i + 1) j g.length g1 g2); rw [c5]; hv hs := cAg List.sum hp.2.1; rw [← llfl, hp.1]
   at hs; simpa using hs.symm))
private theorem s9 {α : Type*} [DecidableEq α] (B : List (List α)) (S : Finset α) (c1 : B ≠ []) (hle : B.length ≤ 2) :
 Tdf (balBTree 1 B.length) S B = 0 ∧ Thf (balBTree 1 B.length) S B = 0 := by
 have := zlp c1; rc (by om : B.length = 1 ∨ B.length = 2) with h | h <;>
  sp [h, balBTree, totalDoveFeathers, totalHawkFeathers, treeDoveFeathers, treeHawkFeathers, leftWingFeathers,
   rightWingFeathers]
private theorem x7 : ∀ n : Nat, 2 * nch n 2 = n * (n - 1)
 | 0 => rfl | 1 => rfl
 | n + 2 => by(hv ih := x7 (n + 1); rw [ncs (n + 1) 1, nc1, show Nat.succ 1 = 2 from rfl]; rw [show n + 1 - 1 = n by om]
   at ih; rw [show n + 2 - 1 = n + 1 by om]; nl)
private theorem m1 (j k : Nat) (hk : 1 ≤ k) : j ^ k + j ^ (k - 1) ≤ (j + 1) ^ k := by(ob ⟨k', rfl⟩ : ∃ k', k = k' +
 1 := ⟨k - 1, by(om)⟩; rw [show j ^ (k' + 1) + j ^ (k' + 1 - 1) = j ^ k' * (j + 1) by sp [nps]; rg, nps (j + 1) k'];
 ex zmr (j + 1) (zpl zO k'))
private theorem o9 {α : Type*} [DecidableEq α] {j s : Nat} (hs : 4 ≤ s) (B : List (List α)) (S : Finset α) (hB : indb B)
 (d4 : iaf s B.flatten) (hS : B.flatten.toFinset ⊆ S) (c9 : ¬ B.length ≤ 2 ^ j) (hlen : B.length ≤ 2 ^ (j + 1)) :
  let C₀ := B.take (2 ^ j); let C₁ := B.drop (2 ^ j); let G : List (List (List α)) := [C₀, C₁]
  let t0 := balBTree j C₀.length; let t1 := balBTree j C₁.length
  let q0 : Fin G.length := ⟨0, by(sp [G])⟩; let q1 : Fin G.length := ⟨1, by(sp [G])⟩
  C₀.length = 2 ^ j ∧ C₁.length = B.length - 2 ^ j ∧ 1 ≤ C₁.length ∧ C₁.length ≤ 2 ^ j ∧ (sLo G q0).length = C₀.length ∧
   (sLo G q1).length = C₁.length ∧ (sFs G q0).length = C₀.length ∧ (sLt G q1).length = C₁.length ∧ (sgs G S).card + (sls
   G S q0).card + (sls G S q1).card ≤ S.card ∧ ((sLo G q0) ≠ [] ∧ indb (sLo G q0) ∧ iaf s (sLo G q0).flatten ∧ (sLo G
   q0).flatten.toFinset ⊆ sls G S q0) ∧ ((sLo G q1) ≠ [] ∧ indb (sLo G q1) ∧ iaf s (sLo G q1).flatten ∧ (sLo G
   q1).flatten.toFinset ⊆ sls G S q1) ∧ ((sFs G q0) ≠ [] ∧ indb (sFs G q0) ∧ iaf (s - 1) (sFs G q0).flatten ∧ (sFs G
   q0).flatten.toFinset ⊆ sgs G S ∧ (sFs G q0).flatten.toFinset ⊆ supFstSet G S q0) ∧ ((sLt G q1) ≠ [] ∧ indb (sLt G q1)
   ∧ iaf (s - 1) (sLt G q1).flatten ∧ (sLt G q1).flatten.toFinset ⊆ sgs G S ∧ (sLt G q1).flatten.toFinset ⊆ supLstSet G
   S q1) ∧ (supFstSet G S q0).card = (sgs G S).card ∧ (supLstSet G S q1).card = (sgs G S).card ∧ (Tdf (balBTree (j + 1)
   B.length) S B ≤ Tdf t0 (sls G S q0) (sLo G q0) + Tdf t1 (sls G S q1) (sLo G q1) + (sFs G q0).flatten.length ∧ Thf
   (balBTree (j + 1) B.length) S B ≤ Thf t0 (sls G S q0) (sLo G q0) + Thf t1 (sls G S q1) (sLo G q1) + (sLt G
   q1).flatten.length ∧ Tdf (balBTree (j + 1) B.length) S B ≤ Tdf t0 (sls G S q0) (sLo G q0) + Tdf t1 (sls G S q1) (sLo
   G q1) + Tdf t0 (supFstSet G S q0) (sFs G q0) + (sgs G S).card ∧ Thf (balBTree (j + 1) B.length) S B ≤ Thf t0 (sls G S
   q0) (sLo G q0) + Thf t1 (sls G S q1) (sLo G q1) + Thf t1 (supLstSet G S q1) (sLt G q1) + (sgs G S).card) := by
 let C₀ := B.take (2 ^ j); let C₁ := B.drop (2 ^ j); let G : List (List (List α)) := [C₀, C₁]; let t0 := balBTree j
  C₀.length; let t1 := balBTree j C₁.length; let q0 : Fin G.length := ⟨0, by(sp [G])⟩; let q1 : Fin G.length := ⟨1,
  by(sp [G])⟩; hv c7 : G.flatten = B := by(sp [G, C₀, C₁, ltd]); hv d9 : C₀.length = 2 ^ j := lltl zO; hv d7 : C₁.length
  = B.length - 2 ^ j := lld; hv hp : 1 ≤ 2 ^ j := zop j 2 zO; hv c3 : C₁.length ≤ 2 ^ j := by(have : 2 ^ (j + 1) = 2 ^ j
  + 2 ^ j := by(rw [nps]; rg); om); hv d3 : balBTree (j + 1) B.length = composeTree (.bin .leaf .leaf) [t0, t1] := by(so
  [balBTree, c9, ↓reduceIte, composeTree, t0, t1, d9, d7]; sp [BTree.leafCount]); hv hm : ∀ (q : Nat) (h : q <
  (BTree.bin .leaf .leaf).leafCount), (([t0, t1] : List BTree)[q]'by(simpa [BTree.leafCount] using h)).leafCount =
  (G[q]'by(simpa [G, BTree.leafCount] using h)).length := fun q h => by(sp [BTree.leafCount] at h;
  rc (by om : q = 0 ∨ q = 1) with rfl | rfl; ex v9 j C₀.length zO zO; ex v9 j C₁.length zO c3);
  hv c1 := pettie_nivasch_superblock_decomposition (s := s) zO G S (c7.symm ▸ hB) by(simpa [c7] using d4) by(simpa [c7]
  using hS); hv d1 := x8 G S by(simpa [c7] using hS); hv c6 := composeTree_totalFeathers_bounds (.bin .leaf .leaf) [t0,
  t1] G S (c7.symm ▸ hB) rfl rfl hm; rw [← d3, c7] at c6; dsimp only at c6; hv d2 : Tdf (.bin .leaf .leaf) (sgs G S)
  (shb G S) = 0 ∧ Thf (.bin .leaf .leaf) (sgs G S) (shb G S) = 0 := by(sp [totalDoveFeathers, totalHawkFeathers,
  treeDoveFeathers, treeHawkFeathers, leftWingFeathers, rightWingFeathers]); hv c5 : (supFstBlocks G).flatten = (sFs G
  q0).flatten := by(unfold supFstBlocks; rw [fmf, (rfl : List.finRange G.length = [q0, q1])]; hv hn : (sFs G q1).flatten
  = [] := by(rw [supFst, mff, List.filter_eq_nil_iff]; intro x _; so [bat, hasNextSup, dte, not_and]; rintro _ ⟨qb, hqb,
  _⟩; have : 1 < qb.val := hqb; have : qb.val < 2 := qb.isLt; om); change (sFs G q0).flatten ++ ((sFs G q1).flatten ++
  []) = _; sp [hn]); hv c4 : (supLstBlocks G).flatten = (sLt G q1).flatten := by(unfold supLstBlocks; rw [fmf, (rfl :
  List.finRange G.length = [q0, q1])]; hv hn : (sLt G q0).flatten = [] := by(rw [supLst, mff, List.filter_eq_nil_iff];
  intro x _; so [bat, hasPrevSup, dte, not_and]; rintro ⟨qa, hqa, _⟩; have : qa.val < 0 := hqa; om); change (sLt G
  q0).flatten ++ ((sLt G q1).flatten ++ []) = _; sp [hn]); hv d0 : supFstSet G S q1 =
  ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by(so [supFstSet, fmf0, bat, hasNextSup, dte] at hx;
  rc hx.2.2.2 with ⟨qb, hqb, _⟩; have : 1 < qb.val := hqb; have : qb.val < 2 := qb.isLt; om); hv c8 : supLstSet G S q0 =
  ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by(so [supLstSet, fmf0, bat, hasPrevSup, dte] at hx;
  rc hx.2.2.1 with ⟨qa, hqa, _⟩; have : qa.val < 0 := hqa; om); hv c2 : ∀ f : Fin G.length → Nat, (∑ q : Fin G.length, f
  q) = f q0 + f q1 := fun f => by(hv hu : (fsu : Finset (Fin G.length)) = {q0, q1} := by(ext ⟨k, hk⟩; so [fmu,
  Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, q0, q1, true_iff]; sp [G] at hk; om); rw [hu, Finset.sum_pair
  by(it h; have := cAg Fin.val h; sp [q0, q1] at this)]); hv d6 := d1.2.1; hv d5 := d1.2.2; hv d8 := c1.2.2.1; rw [c2]
  at d6 d5 d8; rw [d0, Finset.card_empty, Nat.add_zero] at d6; rw [c8, Finset.card_empty, Nat.zero_add] at d5;
  hv e1 := c6.1; hv e2 := c6.2.1; hv e3 := c6.2.2.1; hv e4 := c6.2.2.2; rw [c2, d2.1, c5] at e1; rw [c2, d2.2, c4]
  at e2; rw [c2, c2, d2.1, d0, show totalDoveFeathers _ ∅ _ = 0 by sp [totalDoveFeathers]] at e3; rw [c2, c2, d2.2, c8,
  show totalHawkFeathers _ ∅ _ = 0 by sp [totalHawkFeathers]] at e4; dsimp only [q0, q1, List.getElem_cons_zero,
  List.getElem_cons_succ] at e1 e2 e3 e4; ex ⟨d9, d7, by(rw [d7]; om), c3, by(sp [supLoc]), by(sp [supLoc]), by(sp
  [supFst]), by(sp [supLst]), by(have := c2 (fun q => (sls G S q).card); dsimp only [G, q0, q1, C₀, C₁] at this d8 ⊢;
  om), ⟨znn by(dsimp [supLoc, G, q0]; rw [llm, llt]; ex Nat.lt_min.mpr ⟨hp, by(om)⟩), (c1.2.1 q0).1, (c1.2.1 q0).2.1,
  (c1.2.1 q0).2.2.2⟩, ⟨znn by(dsimp [supLoc, G, q1]; rw [llm, lld]; om), (c1.2.1 q1).1, (c1.2.1 q1).2.1, (c1.2.1
  q1).2.2.2⟩, ⟨znn by(dsimp [supFst, G, q0]; rw [llm, llt]; ex Nat.lt_min.mpr ⟨hp, by(om)⟩), fun b hb => c1.2.2.2.1.1 b
  (lF2 ⟨q0, by(simp), hb⟩), by(simpa [c5, G, q0, C₀] using c1.2.2.2.1.2.1), by(simpa [c5, G, q0, C₀] using
  c1.2.2.2.1.2.2.2), (d1.1 q0).1⟩, ⟨znn by(dsimp [supLst, G, q1]; rw [llm, lld]; om), fun b hb => c1.2.2.2.2.1.1 b (lF2
  ⟨q1, by(simp), hb⟩), by(simpa [c4, G, q1, C₁] using c1.2.2.2.2.1.2.1), by(simpa [c4, G, q1, C₁] using
  c1.2.2.2.2.1.2.2.2), (d1.1 q1).2⟩, d6, d5, ⟨by(simpa [G, q0, q1, t0, t1, C₀, C₁, Nat.add_zero] using e1), by(simpa [G,
  q0, q1, t0, t1, C₀, C₁, Nat.add_zero] using e2), by(simpa [G, q0, q1, t0, t1, C₀, C₁, Nat.add_zero] using e3),
  by(simpa [G, q0, q1, t0, t1, C₀, C₁, Nat.zero_add] using e4)⟩⟩
private theorem g9 : ∀ (j : Nat), 1 ≤ j → ∀ (s : Nat), 4 ≤ s → ∀ {α : Type*} [DecidableEq α] (B : List (List α)) (S :
 Finset α), B ≠ [] → indb B → iaf s B.flatten → B.flatten.toFinset ⊆ S → B.length ≤ 2 ^ j → Tdf (balBTree j B.length) S
 B ≤ 2 ^ (s - 2) * S.card + j ^ (s - 2) * (B.length - 1) ∧ Thf (balBTree j B.length) S B ≤ 2 ^ (s - 2) * S.card + j ^ (s
 - 2) * (B.length - 1)
 | 0, h => by(om)
 | j + 1, _ => by(bc c8 : j = 0; ex by(sb c8; intro s _ α _ B S hne _ _ _ hle; ob ⟨d, h⟩ := s9 B S hne by(simpa using
   hle); rw [d, h]; ex ⟨Nat.zero_le _, Nat.zero_le _⟩); ex by(hv ih := g9 j zO; intro s hs α _ B S hne hB halt hS hlen;
   bc hh : B.length ≤ 2 ^ j; ex by(so [balBTree, hh, ↓reduceIte]; ob ⟨hd, hk⟩ := ih s hs B S hne hB halt hS hh;
   hv hm := zpl (by om : j ≤ j + 1) (s - 2); ex ⟨zlt hd (zal (zmr _ hm) _), zlt hk (zal (zmr _ hm) _)⟩); ex by(ob ⟨c6,
   hC1, _, c1, c4, c3, c5, hl1', hal, p0, p1, pf, pl, _, _, e1, e2, _⟩ := o9 hs B S hB halt hS hh hlen; hv l0 := ih s hs
   _ _ p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 by(rw [c4, c6]); hv l1 := ih s hs _ _ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 by(rw [c3];
   ex c1); hv fb := dbbr (s - 1) zO j zO _ _ pf.1 pf.2.1 pf.2.2.1 pf.2.2.2.1 by(rw [c5, c6]); hv lb := dbbr (s - 1) zO j
   zO _ _ pl.1 pl.2.1 pl.2.2.1 pl.2.2.2.1 by(rw [hl1']; ex c1); rw [c4] at l0; rw [c3] at l1; rw [c5, show s - 1 - 1 = s
   - 2 by om, show s - 1 - 2 = s - 3 by om] at fb; rw [hl1', show s - 1 - 1 = s - 2 by om, show s - 1 - 2 = s - 3 by om]
   at lb; hv c2 := m1 j (s - 2) zO; rw [show s - 2 - 1 = s - 3 by om] at c2; hv c7 : (j ^ (s - 2) + j ^ (s - 3)) *
   ((B.take (2 ^ j)).length - 1 + ((B.drop (2 ^ j)).length - 1)) ≤ (j + 1) ^ (s - 2) * (B.length - 1) := zmm c2 zO;
   hv hnl : 2 ^ (s - 2) * (sls [B.take (2 ^ j), B.drop (2 ^ j)] S ⟨0, by(simp)⟩).card + 2 ^ (s - 2) * (sls [B.take (2 ^
   j), B.drop (2 ^ j)] S ⟨1, by(simp)⟩).card + 2 ^ (s - 2) * (sgs [B.take (2 ^ j), B.drop (2 ^ j)] S).card ≤ 2 ^ (s - 2)
   * S.card := by(rw [← nma, ← nma]; ex zml _ zO); hv d2 := l0.1; hv d1 := l1.1; hv d0 := l0.2; hv c9 := l1.2; so [nma,
   nam] at d2 d1 d0 c9 c7 ⊢; ex ⟨by(om), by(om)⟩)))
private theorem a0 {α : Type*} [DecidableEq α] : ∀ (j : Nat), 1 ≤ j → ∀ (B : List (List α)) (S : Finset α), B ≠ [] →
 indb B → iaf 5 B.flatten → B.flatten.toFinset ⊆ S → B.length ≤ 2 ^ j → tfe (balBTree j B.length) S B ≤ 10 * S.card + j
 ^ 3 * (B.length - 1)
 | 0, h, _, _, _, _, _, _, _ => by(om)
 | j + 1, _, B, S, hne, hB, halt, hS, hlen => by(bc hj0 : j = 0; ex by(sb hj0; ob ⟨d, h⟩ := s9 B S hne by(simpa using
   hlen); unfold totalFeathers; rw [d, h]; ex Nat.zero_le _); ex by(hv ih := a0 (α := α) j zO; hv ih4 := g9 j zO 4 zO
   (α := α); bc hh : B.length ≤ 2 ^ j; ex by(so [balBTree, hh, ↓reduceIte]; ex zlt (ih B S hne hB halt hS hh) (zal (zmr
   _ (zpl (by om : j ≤ j + 1) 3)) _)); ex by(ob ⟨hC0, _, _, hC1le, hl0, hl1, hf0, hl1', hal, p0, p1, pf, pl, hFc, hLc,
   _, _, e3, e4⟩ := o9 (by om : 4 ≤ 5) B S hB halt hS hh hlen; hv l0 := ih _ _ p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 by(rw [hl0,
   hC0]); hv l1 := ih _ _ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 by(rw [hl1]; ex hC1le); hv fd := (ih4 _ _ pf.1 pf.2.1 pf.2.2.1
   pf.2.2.2.2 by(rw [hf0, hC0])).1; hv lh := (ih4 _ _ pl.1 pl.2.1 pl.2.2.1 pl.2.2.2.2 by(rw [hl1']; ex hC1le)).2; rw
   [hl0] at l0; rw [hl1] at l1; rw [hf0, show 4 - 2 = 2 by dc] at fd; rw [hl1', show 4 - 2 = 2 by dc] at lh; hv hml : (j
   ^ 3 + j ^ 2) * ((B.take (2 ^ j)).length - 1 + ((B.drop (2 ^ j)).length - 1)) ≤ (j + 1) ^ 3 * (B.length - 1) := zmm
   (m1 j 3 zO) zO; unfold totalFeathers at l0 l1 ⊢; so [nma, nam] at l0 l1 fd lh hml ⊢; lo [e3, e4, l0, l1, fd, lh, hml,
   hFc, hLc, hal])))
/-- Pettie (2015) Lemma 5.3 length multiplier `μ_{s, i}` (`0`-indexed `i`, `ip = i + 1`). -/
def muP (s i : Nat) : Nat :=
 let ip := i + 1
 if s ≤ 1 then 1 else if s = 2 then 2 else if s = 3 then if i = 0 then 4 else 3 * ip
 else let t := (s - 2) / 2
  if s % 2 = 0 then 2 ^ Nat.choose (ip + t + 3) t - 3 * (2 * (ip + t + 1)) ^ t
  else 3 * 2 ^ t * (ip + t + 1) ^ (t + 1) * 2 ^ Nat.choose (ip + t + 3) t
/-- Pettie (2015) Lemma 5.3 feather multiplier `ν_{s, i}` (`0`-indexed `i`, odd `s ≥ 5`). -/
def nuP (s i : Nat) : Nat :=
 let ip := i + 1; let t := (s - 2) / 2; 4 * 2 ^ Nat.choose (ip + t + 3) t
private theorem x4 : ∀ n : Nat, n ≤ 2 ^ n
 | 0 => by simp | n + 1 => by have := x4 n; rw [nps]; have := zop n 2 zO; om
private theorem u7 : ∀ (n k : Nat), 2 ≤ k → k + 2 ≤ n → nch n 2 ≤ nch n k
 | 0, _, _, h => by om | _ + 1, 0, _, _ => by om | _ + 1, 1, _, _ => by om | _ + 1, 2, _, _ => le_refl _
 | n + 1, k + 3, _, hkn => by
  bc ht : k + 3 = n - 1; ex by(rw [← Nat.choose_symm (by om : k + 3 ≤ n + 1), show n + 1 - (k + 3) = 2 by om])
  · hv h1 := u7 n (k + 2) zO zO
    hv h2 : n ≤ nch n (k + 3) := by
     hv hs : ∀ m, k + 3 + 1 ≤ m → nch m 1 ≤ nch m (k + 3) := fun m => by
      induction m with | zero => it hm; om | succ m ih =>
       it hm; bc h1 : k + 3 = m; ex by(rw [h1, ← Nat.choose_symm (by om : m ≤ m + 1), show m + 1 - m = 1 by om]);
        ex by(rw [ncs m (k + 2), nc1, show (k + 2).succ = k + 3 from rfl]; have := Nat.choose_pos (by om : k + 2 ≤ m);
        have := ih zO; rw [nc1] at this; om)
     simpa using hs n zO
    rw [ncs n (k + 2), ncs n 1, nc1, show Nat.succ 1 = 2 from rfl, show (k + 2).succ = k + 3 from rfl]; om
private theorem f3 : ∀ (t : Nat), 2 ≤ t → ∀ (ip : Nat), 2 ≤ ip → t + 3 + t * (ip + t) ≤ nch (ip + t + 2) t
 | 0, _, _, _ => by om | 1, _, _, _ => by om
 | 2, _, ip, hip => by(hv hc := x7 (ip + 4); rw [show ip + 4 - 1 = ip + 3 by om] at hc; nl)
 | t + 3, _, ip, hip => by(hv ih := f3 (t + 2) zO ip hip; hv hp : nch (ip + (t + 3) + 2) (t + 3) = nch (ip + (t + 2) +
   2) (t + 2) + nch (ip + (t + 2) + 2) (t + 3) := by(rw [show ip + (t + 3) + 2 = (ip + (t + 2) + 2) + 1 by om, ncs]);
   hv h2 := u7 (ip + (t + 2) + 2) (t + 3) zO zO; hv c1 := x7 (ip + (t + 2) + 2); rw [show ip + (t + 2) + 2 - 1 = ip + (t
   + 2) + 1 by om] at c1; nl)
private theorem m0 (n t : Nat) : 4 * (2 * n) ^ t ≤ 2 ^ (t + 2 + t * n) := by(hv hn : n ^ t ≤ 2 ^ (t * n) := by(rw [nmc,
 Nat.pow_mul]; ex zpl (x4 n) t); rw [show 4 * (2 * n) ^ t = 2 ^ (t + 2) * n ^ t by rw [nmpw, npa]; rg, npa 2 (t + 2) (t
 * n)]; ex zml _ hn)
private theorem k6 : (∀ s : Nat, 2 ≤ s → 2 ^ (s - 1) ≤ muP s 0) ∧ (∀ s : Nat, 5 ≤ s → s % 2 = 1 → 2 ^ s ≤ nuP s
 0) := by(hv hcb : ∀ t, 2 ≤ t → t + 3 + t * (t + 2) ≤ nch (t + 4) t := fun t ht => by(have := f3 t ht 2 zO; rwa [show 2
 + t + 2 = t + 4 by om, show 2 + t = t + 2 by om] at this); cn; ex by(it s hs; bc h2 : s = 2; { sb h2; dc }; bc h3 : s =
 3; { sb h3; dc }; bc h4 : s = 4; { sb h4; dc }; let t := (s - 2) / 2; bc hev : s % 2 = 0; ex by(so [muP, show ¬ s ≤
 1 by om, show s ≠ 2 by om, show s ≠ 3 by om, hev, ↓reduceIte]; change 2 ^ (s - 1) ≤ 2 ^ nch (1 + t + 3) t - 3 * (2 * (1
 + t + 1)) ^ t; hv hp : 2 ^ (s - 1) ≤ 2 * (2 * (t + 2)) ^ t := by(hv h1 : 4 ^ t ≤ (2 * (t + 2)) ^ t := zpl zO t; hv h2 :
 2 ^ (2 * t) = 4 ^ t := by(rw [Nat.pow_mul]); rw [show s - 1 = 2 * t + 1 by om, nps, h2]; om); hv hs1 := zml 2 (m0 (t +
 2) t); hv hs2 : 2 * 2 ^ (t + 2 + t * (t + 2)) ≤ 2 ^ nch (t + 4) t := by(rw [show 2 * 2 ^ (t + 2 + t * (t + 2)) = 2 ^ (t
 + 3 + t * (t + 2)) by rw [show t + 3 + t * (t + 2) = (t + 2 + t * (t + 2)) + 1 by om, nps]; rg]; ex zpr zO (hcb t zO));
 rw [show 1 + t + 3 = t + 4 by om, show 1 + t + 1 = t + 2 by om]; om); ex by(so [muP, show ¬ s ≤ 1 by om, show s ≠
 2 by om, show s ≠ 3 by om, hev, ↓reduceIte]; hv hc : 2 * t + 2 ≤ nch (1 + t + 3) t := by(rw [show 1 + t + 3 = t +
 4 by om]; bc ht : t = 1; { rw [ht]; dc }; { have := hcb t zO; nl }); ex zlt by(rw [show s - 1 = 2 * t + 2 by om];
 ex zpr zO hc) (zlm _ (nmp (nmp zO (npp zO)) (npp zO))))); ex by(it s hs hodd; let t := (s - 2) / 2; hv hc : 2 * t + 1 ≤
 nch (1 + t + 3) t := by(rw [show 1 + t + 3 = t + 4 by om]; bc ht : t = 1; { rw [ht]; dc }; { have := hcb t zO; nl });
 unfold nuP; change 2 ^ s ≤ 4 * 2 ^ nch (1 + t + 3) t; rw [show s = (2 * t + 1) + 2 by om, npa, nmc]; ex zml 4 (zpr zO
 hc)))
/-- Pettie (2015) Lemma B.4: universal even and odd happiness inequalities for `muP` and `nuP` (`s ≥ 4`, `i ≥ 1`). -/
theorem muP_nuP_happy {i : Nat} (hi : 1 ≤ i) : (∀ s : Nat, 4 ≤ s → s % 2 = 0 → 2 * muP (s - 1) i + muP (s - 2) i * muP s
 (i - 1) ≤ muP s i) ∧ (∀ s : Nat, 5 ≤ s → s % 2 = 1 → 2 * muP (s - 1) i + muP (s - 2) i * nuP s (i - 1) + muP (s - 3) i
 * muP s (i - 1) ≤ muP s i ∧ nuP s (i - 1) + 2 * muP (s - 1) i ≤ nuP s i) := by
 let ip := i + 1; hv d0 : 2 ≤ ip := zO; hv c2 : (i - 1) + 1 = i := by(om)
 hv c6 : ∀ (a k : Nat), 1 ≤ a → (2 * a) ^ (k + 2) + 2 * (k + 2) * (2 * a) ^ (k + 1) + 2 ≤ (2 * (a + 1)) ^ (k + 2) := fun
  a k ha => by
  induction k with | zero => so [Nat.zero_add]; nl | succ k ih =>
   hv h1 : (2 * (a + 1)) ^ (k + 3) = (2 * a + 2) * (2 * (a + 1)) ^ (k + 2) := by(rw [nps]; rg); have := h1 ▸ zml (2 * a
    + 2) ih; have : 2 * a * (2 * a) ^ (k + 1) = (2 * a) ^ (k + 2) := by(rw [nps]; rg); have : (2 * a) ^ (k + 3) = 2 * a
    * (2 * a) ^ (k + 2) := by(rw [nps]; rg); have := zop (k + 1) (2 * a) zO; nl
 hv c4 : ∀ (a b : Nat), 1 ≤ b → 2 ^ nch (a + b + 2) (b - 1) * 2 ^ nch (a + b + 2) b = 2 ^ nch (a + b + 3) b := fun a b
  hb => by(rw [← npa]; congr 1; hv c5 := ncs (a + b + 2) (b - 1); so [nsa] at c5; rw [show a + b + 2 + 1 = a + b +
  3 by om, show b - 1 + 1 = b by om] at c5; om); cn; ex by(it s hs e3; bc d2 : s = 4; ex by(sb d2; so [show (4 : Nat) -
  1 = 3 by dc, show (4 : Nat) - 2 = 2 by dc, muP, show i ≠ 0 by om, ↓reduceIte, c2]; rw [show i + 1 + 1 + 3 = ip + 1 +
  3 by om, nc1, nc1]; hv c9 : 2 ^ (ip + 4) = 2 * 2 ^ (i + 4) := by(rw [show ip + 4 = (i + 4) + 1 by om, nps]; rg);
  hv hge : 6 * (i + 2) ≤ 2 ^ (i + 4) := by(have := x4 (i + 1); have : 4 ≤ 2 ^ (i + 1) := by(simpa using zpr
  (by om : 0 < 2) (show 2 ≤ i + 1 by om)); have : 2 ^ (i + 4) = 8 * 2 ^ (i + 1) := by(rw [show i + 4 = (i + 1) +
  3 by om, npa]; rg); om); change 2 * (3 * (i + 1)) + 2 * (2 ^ (i + 4) - 3 * (2 * (i + 1 + 1)) ^ 1) ≤ 2 ^ (ip + 4) - 3 *
  (2 * (i + 1 + 1 + 1)) ^ 1; rw [show 3 * (2 * (i + 1 + 1)) ^ 1 = 6 * (i + 2) by rg, show 3 * (2 * (i + 1 + 1 + 1)) ^ 1
  = 6 * (i + 3) by rg, c9]; om); ex by(let t := (s - 2) / 2; hv c7 : 2 ≤ t := by(om); so [muP, show ¬ s ≤ 1 by om, show
  s ≠ 2 by om, show s ≠ 3 by om, show ¬ (s - 1) ≤ 1 by om, show s - 1 ≠ 2 by om, show s - 1 ≠ 3 by om, show ¬ (s - 2) ≤
  1 by om, show s - 2 ≠ 2 by om, show s - 2 ≠ 3 by om, e3, show (s - 2) % 2 = 0 by om, show (s - 1) % 2 ≠ 0 by om,
  ↓reduceIte, c2]; change 2 * (3 * 2 ^ ((s - 1 - 2) / 2) * (ip + (s - 1 - 2) / 2 + 1) ^ ((s - 1 - 2) / 2 + 1) * 2 ^ nch
  (ip + (s - 1 - 2) / 2 + 3) ((s - 1 - 2) / 2)) + (2 ^ nch (ip + (s - 2 - 2) / 2 + 3) ((s - 2 - 2) / 2) - 3 * (2 * (ip +
  (s - 2 - 2) / 2 + 1)) ^ ((s - 2 - 2) / 2)) * (2 ^ nch (i + t + 3) t - 3 * (2 * (i + t + 1)) ^ t) ≤ 2 ^ nch (ip + t +
  3) t - 3 * (2 * (ip + t + 1)) ^ t; rw [show (s - 1 - 2) / 2 = t - 1 by om, show (s - 2 - 2) / 2 = t - 1 by om, show ip
  + (t - 1) + 3 = ip + t + 2 by om, show i + t + 3 = ip + t + 2 by om, show ip + (t - 1) + 1 = ip + t by om, show i + t
  + 1 = ip + t by om, show (t - 1) + 1 = t by om]; let E1 := 2 ^ nch (ip + t + 2) (t - 1); let E2 := 2 ^ nch (ip + t +
  2) t; let P1 := 3 * (2 * (ip + t)) ^ (t - 1); let P2 := 3 * (2 * (ip + t)) ^ t; let P3 := 3 * (2 * (ip + t + 1)) ^ t;
  hv e9 : 2 * (3 * 2 ^ (t - 1) * (ip + t) ^ t * E1) = P2 * E1 := by(dsimp [P2]; rw [nmpw, show 2 * (3 * 2 ^ (t - 1) *
  (ip + t) ^ t * E1) = 3 * (2 ^ ((t - 1) + 1) * (ip + t) ^ t) * E1 by rw [nps]; rg, show (t - 1) + 1 = t by om]);
  hv e7 : P2 ≤ E2 := by(have := m0 (ip + t) t; have := zpr (by om : 0 < 2) (zlt
  (by om : t + 2 + t * (ip + t) ≤ t + 3 + t * (ip + t)) (f3 t c7 ip d0)); dsimp [P2, E2]; om); hv e8 : P1 ≤
  E1 := by(by_cases ht2' : t = 2; ex by(dsimp [P1, E1]; rw [ht2', show ip + 2 + 2 = ip + 4 by om, nc1]; have := x4 (ip +
  1); have : 8 ≤ 2 ^ (ip + 1) := by(simpa using zpr (by om : 0 < 2) (show 3 ≤ ip + 1 by om)); have : 2 ^ (ip + 4) = 8 *
  2 ^ (ip + 1) := by(rw [show ip + 4 = (ip + 1) + 3 by om, npa]; rg); rw [show 3 * (2 * (ip + 2)) ^ (2 - 1) = 6 * ip +
  12 by rg]; om); ex by(have := m0 (ip + t) (t - 1); hv hc := f3 (t - 1) zO (ip + 1) zO; rw [show ip + 1 + (t - 1) = ip
  + t by om] at hc; have := zpr (by om : 0 < 2) (zlt
  (by om : t - 1 + 2 + (t - 1) * (ip + t) ≤ t - 1 + 3 + (t - 1) * (ip + t)) hc); dsimp [P1, E1]; om)); hv hkey : P3 ≤ P1
  * (E2 - P2) := by(hv d3 : (2 * (ip + t + 1)) ^ t ≤ (2 * (ip + t)) ^ (t - 1) * (2 ^ t * (ip + t + 1)) := by(hv hl : (2
  * (ip + t + 1)) ^ (t - 1) ≤ 2 ^ (t - 1) * (2 * (ip + t)) ^ (t - 1) := by(rw [← nmpw]; ex zpl zO _); hv d5 : (2 * (ip +
  t + 1)) ^ t = 2 * (ip + t + 1) * (2 * (ip + t + 1)) ^ (t - 1) := by(nth_rw 2 [← show (t - 1) + 1 = t by om]; rw [nps];
  rg); hv d4 : 2 * 2 ^ (t - 1) = 2 ^ t := by(rw [nmc, ← nps, nsa, show (t - 1) + 1 = t by om]); rw [d5, show (2 * (ip +
  t)) ^ (t - 1) * (2 ^ t * (ip + t + 1)) = 2 * (ip + t + 1) * (2 ^ (t - 1) * (2 * (ip + t)) ^ (t -
  1)) by rw [← d4]; rg]; ex zml _ hl); hv hs2 : 2 ^ t * (ip + t + 1) + P2 ≤ E2 := by(hv h1 : 2 ^ t * (ip + t + 1) ≤ (2 *
  (ip + t)) ^ t := by(rw [nmpw]; ex zml _ (zlt (by nl : ip + t + 1 ≤ (ip + t) ^ 2) (zpr zO c7))); have := m0 (ip + t) t;
  have := zpr (by om : 0 < 2) (zlt (by om : t + 2 + t * (ip + t) ≤ t + 3 + t * (ip + t)) (f3 t c7 ip d0)); dsimp [P2,
  E2]; om); ex zlt (zlt (zml 3 d3) by(rw [show 3 * ((2 * (ip + t)) ^ (t - 1) * (2 ^ t * (ip + t + 1))) = P1 * (2 ^ t *
  (ip + t + 1)) by dsimp [P1]; rg])) (zml P1 zO)); hv hid : P2 * E1 + (E1 - P1) * (E2 - P2) + P1 * (E2 - P2) = E1 *
  E2 := by(rw [Nat.add_assoc, ← nam, Nat.sub_add_cancel e8, nmc P2 E1, ← nma, Nat.add_sub_of_le e7]); rw [e9, ← c4 ip t
  zO]; change P2 * E1 + (E1 - P1) * (E2 - P2) ≤ E1 * E2 - P3; om)); ex by(it s hs hodd; let t := (s - 2) / 2; hv e2 :
  muP (s - 1) i ≤ 2 ^ nch (ip + t + 3) t := by(so [muP, show ¬ (s - 1) ≤ 1 by om, show s - 1 ≠ 2 by om, show s - 1 ≠
  3 by om, show (s - 1) % 2 = 0 by om, ↓reduceIte, show (s - 1 - 2) / 2 = t by om]; ex Nat.sub_le _ _); hv d6 : nuP s (i
  - 1) + 2 * muP (s - 1) i ≤ nuP s i := by(hv e6 : nch (i + t + 3) t + 1 ≤ nch (ip + t + 3) t := by(hv c5 := ncs (i + t
  + 3) (t - 1); so [nsa] at c5; rw [show i + t + 3 + 1 = ip + t + 3 by om, show t - 1 + 1 = t by om] at c5;
  have := Nat.choose_pos (show t - 1 ≤ i + t + 3 by om); om); have : 2 * 2 ^ nch (i + t + 3) t ≤ 2 ^ nch (ip + t + 3)
  t := by(rw [show 2 * 2 ^ Nat.choose (i + t + 3) t = 2 ^ (Nat.choose (i + t + 3) t + 1) by rw [nps]; rg]; ex zpr zO
  e6); unfold nuP; rw [c2]; change 4 * 2 ^ nch (i + t + 3) t + 2 * muP (s - 1) i ≤ 4 * 2 ^ nch (ip + t + 3) t; om);
  rf ⟨?_, d6⟩; bc d1 : s = 5; ex by(sb d1; so [show (5 : Nat) - 1 = 4 by dc, show (5 : Nat) - 2 = 3 by dc, show (5 :
  Nat) - 3 = 2 by dc, muP, nuP, show i ≠ 0 by om, ↓reduceIte, c2]; so [show ¬ (5 : Nat) ≤ 1 by dc, show (5 : Nat) ≠
  2 by dc, show (5 : Nat) ≠ 3 by dc, show (5 : Nat) % 2 ≠ 0 by dc, show ¬ (4 : Nat) ≤ 1 by dc, show (4 : Nat) ≠ 2 by dc,
  show (4 : Nat) ≠ 3 by dc, show ¬ (3 : Nat) ≤ 1 by dc, show (3 : Nat) ≠ 2 by dc, show ¬ (2 : Nat) ≤ 1 by dc, show (2 :
  Nat) / 2 = 1 by dc, ↓reduceIte, nc1, Nat.pow_one]; hv c9 : 2 ^ (i + 5) = 2 * 2 ^ (i + 4) := by(rw [nps]; rg);
  hv ha := zml 2 (Nat.sub_le (2 ^ (i + 5)) (3 * (2 * (i + 3)))); rw [show i + 1 + 1 + 3 = i + 5 by om, show i + 1 + 3 =
  i + 4 by om, show i + 1 + 1 + 1 = i + 3 by om, show i + 1 + 1 = i + 2 by om, show (1 : Nat) + 1 = 2 by dc] at ⊢;
  hv c1 : 4 + 12 * (i + 1) + 12 * (i + 2) ^ 2 ≤ 12 * (i + 3) ^ 2 := by(no []); hv hm := zmr (2 ^ (i + 4)) c1; hv e5 : (4
  + 12 * (i + 1) + 12 * (i + 2) ^ 2) * 2 ^ (i + 4) = 2 * (2 * 2 ^ (i + 4)) + 3 * (i + 1) * (4 * 2 ^ (i + 4)) + 2 * (3 *
  2 * (i + 2) ^ 2 * 2 ^ (i + 4)) := by(rg); hv e4 : 12 * (i + 3) ^ 2 * 2 ^ (i + 4) = 3 * 2 * (i + 3) ^ 2 * (2 * 2 ^ (i +
  4)) := by(rg); rw [e5, e4] at hm; rw [c9] at ha ⊢; om); ex by(hv c7 : 2 ≤ t := by(om); hv e0 : muP (s - 3) i ≤ 2 ^ nch
  (ip + t + 2) (t - 1) := by(so [muP, show ¬ (s - 3) ≤ 1 by om, show s - 3 ≠ 2 by om, show s - 3 ≠ 3 by om, show (s - 3)
  % 2 = 0 by om, ↓reduceIte, show (s - 3 - 2) / 2 = t - 1 by om]; rw [show i + 1 + (t - 1) + 3 = ip + t + 2 by om];
  ex Nat.sub_le _ _); hv d8 : muP s i = 3 * 2 ^ t * (ip + t + 1) ^ (t + 1) * 2 ^ nch (ip + t + 3) t := by(so [muP, show
  ¬ s ≤ 1 by om, show s ≠ 2 by om, show s ≠ 3 by om, show s % 2 ≠ 0 by om, ↓reduceIte]; rfl); hv e1 : muP (s - 2) i = 3
  * 2 ^ (t - 1) * (ip + t) ^ t * 2 ^ nch (ip + t + 2) (t - 1) := by(so [muP, show ¬ (s - 2) ≤ 1 by om, show s - 2 ≠
  2 by om, show s - 2 ≠ 3 by om, show (s - 2) % 2 ≠ 0 by om, ↓reduceIte, show (s - 2 - 2) / 2 = t - 1 by om]; rw [show i
  + 1 + (t - 1) + 1 = ip + t by om, show (t - 1) + 1 = t by om, show i + 1 + (t - 1) + 3 = ip + t + 2 by om]); hv d7 :
  nuP s (i - 1) = 4 * 2 ^ nch (ip + t + 2) t := by(dsimp only [nuP]; rw [c2, show i + t + 3 = ip + t + 2 by om]);
  hv d9 : muP s (i - 1) = 3 * 2 ^ t * (ip + t) ^ (t + 1) * 2 ^ nch (ip + t + 2) t := by(so [muP, show ¬ s ≤ 1 by om,
  show s ≠ 2 by om, show s ≠ 3 by om, show s % 2 ≠ 0 by om, ↓reduceIte, c2]; rw [show i + t + 1 = ip + t by om, show i +
  t + 3 = ip + t + 2 by om]); rw [d8, e1, d7, d9]; hv hp := c4 ip t zO; hv c8 : 3 * 2 ^ (t - 1) * (ip + t) ^ t * 2 ^ nch
  (ip + t + 2) (t - 1) * (4 * 2 ^ nch (ip + t + 2) t) = 6 * (2 * (ip + t)) ^ t * 2 ^ nch (ip + t + 3) t := by(have : 2 *
  2 ^ (t - 1) = 2 ^ t := by(rw [nmc, ← nps, nsa, show (t - 1) + 1 = t by om]); rw [← hp, nmpw, ← this]; rg); hv c3 : muP
  (s - 3) i * (3 * 2 ^ t * (ip + t) ^ (t + 1) * 2 ^ nch (ip + t + 2) t) ≤ 3 * 2 ^ t * (ip + t) ^ (t + 1) * 2 ^ nch (ip +
  t + 3) t := by(rw [show 3 * 2 ^ t * (ip + t) ^ (t + 1) * 2 ^ Nat.choose (ip + t + 3) t = 2 ^ Nat.choose (ip + t + 2)
  (t - 1) * (3 * 2 ^ t * (ip + t) ^ (t + 1) * 2 ^ Nat.choose (ip + t + 2) t) by rw [← hp]; rg]; ex zmr _ e0); hv c1 : 2
  + 6 * (2 * (ip + t)) ^ t + 3 * 2 ^ t * (ip + t) ^ (t + 1) ≤ 3 * 2 ^ t * (ip + t + 1) ^ (t + 1) := by(hv hb := c6 (ip +
  t) (t - 1) zO; rw [show (t - 1) + 2 = t + 1 by om, show (t - 1) + 1 = t by om] at hb; have := zml 3 hb; have : 2 * (3
  * 2 ^ t * (ip + t) ^ (t + 1)) = 3 * (2 * (ip + t)) ^ (t + 1) := by(rw [nmpw, nps]; rg); have : 2 * (3 * 2 ^ t * (ip +
  t + 1) ^ (t + 1)) = 3 * (2 * (ip + t + 1)) ^ (t + 1) := by(rw [nmpw, nps]; rg); have : 2 * (6 * (2 * (ip + t)) ^ t) ≤
  3 * (2 * (t + 1) * (2 * (ip + t)) ^ t) := by(rw [show 2 * (6 * (2 * (ip + t)) ^ t) = 12 * (2 * (ip + t)) ^ t by rg,
  show 3 * (2 * (t + 1) * (2 * (ip + t)) ^ t) = (6 * (t + 1)) * (2 * (ip + t)) ^ t by rg]; ex zmr _ zO); om); rw [c8];
  hv hz := zmr (2 ^ nch (ip + t + 3) t) c1; hv hm1' := zml 2 e2; so [nam, nms] at hz hm1' c3 ⊢; lo [hm1', c3, hz]))
private theorem o7 : (∀ s i : Nat, 2 ≤ s → muP s i ≤ muP s (i + 1)) ∧ (∀ s i : Nat, 5 ≤ s → s % 2 = 1 → nuP s i ≤ nuP s
 (i + 1)) := by(cn; ex by(it s i hs; bc h2 : s = 2; { sb h2; sp [muP] }; bc h3 : s = 3; { sb h3; cases i <;> sp [muP] };
 hv c1 : ∀ r, 4 ≤ r → r % 2 = 0 → 1 ≤ muP r (i + 1) := fun r hr hrev => by(so [muP, show ¬ r ≤ 1 by om, show r ≠
 2 by om, show r ≠ 3 by om, hrev, ↓reduceIte]; let t := (r - 2) / 2; change 1 ≤ 2 ^ nch (i + 1 + 1 + t + 3) t - 3 * (2 *
 (i + 1 + 1 + t + 1)) ^ t; bc c3 : t = 1; ex by(rw [c3, nc1]; have := x4 (i + 2); have : 4 ≤ 2 ^ (i + 2) := by(simpa
 using zpr (by om : 0 < 2) (show 2 ≤ i + 2 by om)); have : 2 ^ (i + 1 + 1 + 1 + 3) = 16 * 2 ^ (i + 2) := by(rw [show i +
 1 + 1 + 1 + 3 = (i + 2) + 4 by om, npa]; rg); rw [show 3 * (2 * (i + 1 + 1 + 1 + 1)) ^ 1 = 6 * (i + 4) by rg]; om);
 ex by(hv hc := f3 t zO (i + 3) zO; rw [show i + 3 + t + 2 = i + 1 + 1 + t + 3 by om] at hc; have := m0 (i + 3 + t) t;
 have := zpr (by om : 0 < 2) (zlt (by om : t + 2 + t * (i + 3 + t) ≤ t + 3 + t * (i + 3 + t)) hc); rw [show i + 1 + 1 +
 t + 1 = i + 3 + t by om]; have := zop t (2 * (i + 3 + t)) zO; om)); bc c4 : s % 2 = 0; ex by(hv hh := (muP_nuP_happy
 (i := i + 1) zO).1 s zO c4; so [nasc] at hh; have := zlm (muP s i) (if h4 : s = 4
 then by sb h4; sp [muP] else c1 (s - 2) zO zO); om); ex by(hv hh := ((muP_nuP_happy (i := i + 1) zO).2 s zO zO).1;
 so [nasc] at hh; have := zlm (muP s i) (if h5 : s = 5 then by sb h5; sp [muP] else c1 (s - 3) zO zO); om)); ex by(it s
 i hs c2; hv h := ((muP_nuP_happy (i := i + 1) zO).2 s hs c2).2; so [nasc] at h; om))
private theorem s4 {j k : Nat} (hk : 1 ≤ k) : j ^ k + (j + 1) ^ (k - 1) ≤ (j + 1) ^ k := by(ob ⟨k', rfl⟩ : ∃ k', k = k'
 + 1 := ⟨k - 1, by(om)⟩; rw [show k' + 1 - 1 = k' by om, nps (j + 1) k']; hv h1 : j ^ (k' + 1) = j ^ k' * j := nps j k';
 hv h2 := zpl (by om : j ≤ j + 1) k'; no [h1, h2])
private theorem o0 {s i : Nat} (hs : 4 ≤ s) (hi : 1 ≤ i) : muP (s - 2) i ≤ muP (s - 1) i := by
 bc h4 : s = 4; { sb h4; sp [muP, show i ≠ 0 by om]; om }; bc h5 : s = 5; ex by(sb h5; so [muP, show i ≠ 0 by om,
  ↓reduceIte]; change 3 * (i + 1) ≤ 2 ^ nch (i + 1 + 1 + 3) 1 - 3 * (2 * (i + 1 + 1 + 1)) ^ 1; rw [nc1]; have := x4 (i +
  1); have : 4 ≤ 2 ^ (i + 1) := by(simpa using zpr (by om : 0 < 2) (show 2 ≤ i + 1 by om)); have : 2 ^ (i + 1 + 1 + 3) =
  16 * 2 ^ (i + 1) := by(rw [show i + 1 + 1 + 3 = (i + 1) + 4 by om, npa]; rg); rw [show 3 * (2 * (i + 1 + 1 + 1)) ^ 1 =
  6 * (i + 3) by rg]; om); bc hev : s % 2 = 0
 · so [muP, show ¬ (s - 2) ≤ 1 by om, show s - 2 ≠ 2 by om, show s - 2 ≠ 3 by om,
      show ¬ (s - 1) ≤ 1 by om, show s - 1 ≠ 2 by om, show s - 1 ≠ 3 by om,
      show (s - 2) % 2 = 0 by om, show (s - 1) % 2 ≠ 0 by om, ↓reduceIte, show (s - 1 - 2) / 2 = (s - 2 - 2) / 2 by om]
   ex zlt (Nat.sub_le _ _) (zlm _ (nmp (nmp zO (npp zO)) (npp zO)))
 ex by(hv h := (muP_nuP_happy hi).1 (s - 1) zO zO; rw [show s - 1 - 1 = s - 2 by om] at h; om)
private theorem f5 {α : Type*} [DecidableEq α] {c i j : Nat} (hc : 1 ≤ c) (B : List (List α)) (S : Finset α) (hBne : B ≠
 []) (hB : indb B) (hlen : B.length ≤ (ackP (i + 1) (j + 1)) ^ c) (hbig : ¬ B.length ≤ (ackP (i + 1) j) ^ c) :
  let w := ackP (i + 1) j; let W := w ^ c; let G := chunkList W B
  let tHat := akT c i (w - 1) G.length; let subs := (G.map lln).map (akT c (i + 1) j)
  2 ≤ w ∧ 1 ≤ W ∧ G.flatten = B ∧ G.map lln = x5 W B.length ∧ (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ W) ∧ 1 ≤ G.length ∧ W
   * (G.length - 1) ≤ B.length - 1 ∧ G.length ≤ (ackP i (w - 1)) ^ c ∧ (∑ q : Fin G.length, (G[q.val].length - 1)) ≤
   B.length - 1 ∧ tHat.leafCount = G.length ∧ subs.length = tHat.leafCount ∧ akT c (i + 1) (j + 1) B.length =
   composeTree tHat subs ∧ (∀ (tH : BTree) (sb : List BTree), tH = tHat → sb = subs → (Tdf (akT c (i + 1) (j + 1)
   B.length) S B ≤ (∑ q : Fin G.length, Tdf (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Tdf tH (sgs G S)
   (shb G S) + (supFstBlocks G).flatten.length) ∧ (Thf (akT c (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Thf
   (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Thf tH (sgs G S) (shb G S) + (supLstBlocks
   G).flatten.length) ∧ (Tdf (akT c (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Tdf (akT c (i + 1) j
   G[q.val].length) (sls G S q) (sLo G q)) + Tdf tH (sgs G S) (shb G S) + (∑ q : Fin G.length, Tdf (akT c (i + 1) j
   G[q.val].length) (supFstSet G S q) (sFs G q)) + (sgs G S).card) ∧ (Thf (akT c (i + 1) (j + 1) B.length) S B ≤ (∑ q :
   Fin G.length, Thf (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Thf tH (sgs G S) (shb G S) + (∑ q : Fin
   G.length, Thf (akT c (i + 1) j G[q.val].length) (supLstSet G S q) (sLt G q)) + (sgs G S).card)) := by
 let w := ackP (i + 1) j; let W := w ^ c; let G := chunkList W B; let tHat := akT c i (w - 1) G.length; let
  subs := (G.map lln).map (akT c (i + 1) j); hv hw2 : 2 ≤ w := ag2 (i + 1) j; hv hWp : 1 ≤ W := zop c w zO; ob ⟨hGf,
  hGm, hGe, hG4⟩ := y3 hWp B; ob ⟨hGp, hGW⟩ := hG4 (zlp hBne); hv hGle : G.length ≤ (ackP i (w - 1)) ^ c := a1 hWp B
  by(rw [ass, nmpw] at hlen; ex hlen); hv hsp : (∑ q : Fin G.length, (G[q.val].length - 1)) ≤ B.length - 1 := by(hv
  hsp0 := sum_superblock_length_pred_le G hGp (fun q => znn (hGe G[q.val] (zgm q.isLt)).1); rwa [hGf] at hsp0); hv hlc :
  tHat.leafCount = G.length := f0 hc i (w - 1) G.length hGp hGle; hv hsl : subs.length = tHat.leafCount := by(sp [subs,
  hlc]); hv hseq : ∀ (q : Nat) (h : q < tHat.leafCount), subs[q]'(hsl.symm ▸ h) = akT c (i + 1) j (G[q]'(hlc.symm ▸
  h)).length := fun q h => by(sp [subs]); hv hm : ∀ (q : Nat) (h : q < tHat.leafCount), (subs[q]'(hsl.symm ▸
  h)).leafCount = (G[q]'(hlc.symm ▸ h)).length := fun q h => by(rw [hseq q h]; ob ⟨g1, g2⟩ := hGe G[q] (zgm (hlc.symm ▸
  h)); ex f0 hc (i + 1) j _ g1 g2); hv hteq : akT c (i + 1) (j + 1) B.length = composeTree tHat subs := by(unfold
  ackTree; dsimp only; so [show ¬ B.length ≤ w ^ c from hbig, ↓reduceIte, ← hGm, llm, tHat, subs, w, W, G]);
  hv hfe := composeTree_totalFeathers_bounds tHat subs G S (hGf.symm ▸ hB) hsl hlc.symm hm; rw [← hteq, hGf] at hfe;
  dsimp only at hfe; rf ⟨hw2, hWp, hGf, hGm, hGe, hGp, hGW, hGle, hsp, hlc, hsl, hteq, fun tH sb ht hs => ?_⟩; subst ht
  hs
 hv hsubf : ∀ (F : BTree → Fin G.length → Nat),
   (∑ q : Fin G.length, F (subs[q.val]'(hsl.symm ▸ hlc.symm ▸ q.isLt)) q) = ∑ q : Fin G.length, F (akT c (i + 1) j
    G[q.val].length) q :=
  fun F => fsc rfl fun q _ => by rw [hseq q.val (hlc.symm ▸ q.isLt)]
 rf ⟨?_, ?_, ?_, ?_⟩; ex by(simpa only [hsubf (fun t q => totalDoveFeathers t (supLocSet G S q) (supLoc G q))] using
  hfe.1); ex by(simpa only [hsubf (fun t q => totalHawkFeathers t (supLocSet G S q) (supLoc G q))] using hfe.2.1);
  ex by(simpa only [hsubf (fun t q => totalDoveFeathers t (supLocSet G S q) (supLoc G q)), hsubf (fun t
  q => totalDoveFeathers t (supFstSet G S q) (supFst G q))] using hfe.2.2.1); ex by(simpa only [hsubf (fun t
  q => totalHawkFeathers t (supLocSet G S q) (supLoc G q)), hsubf (fun t q => totalHawkFeathers t (supLstSet G S q)
  (supLst G q))] using hfe.2.2.2)
/-- Order-`3` blocked upper bound (`Pettie Lemma B.2`) generalized to any `c ≥ 1`. -/
theorem ds3_blocked_ack_pow_bound.{u} {c : Nat} (hc : 1 ≤ c) : ∀ (i j : Nat) {α : Type u} [DecidableEq α] (B : List
 (List α)) (S : Finset α), B ≠ [] → IsNodupBlocked B → IsAltFree 3 B.flatten → B.flatten.toFinset ⊆ S → B.length ≤ (ackP
 i j) ^ c → B.flatten.length ≤ (2 * (i + 1) + 2) * S.card + (3 * (i + 1) - 2) * (c * (j + 1)) * (B.length - 1) := by
 it i; induction i with
 | zero => ex by(intro j α _ B S hne hB ha hS hl; hv d9 : B.length ≤ 2 ^ (c * (j + 1)) := by(rw [ak0, ← Nat.pow_mul,
   nmc] at hl; ex hl); simpa using dbbr 3 zO (c * (j + 1)) (nmp hc zO) B S hne hB ha hS d9)
 | succ i ihi =>
  it j; induction j with
  | zero => ex by(intro α _ B S hne hB ha hS hl; hv h := dbbr 3 zO c hc B S hne hB ha hS by(simpa [ackP_succ_zero] using
    hl); rw [show 3 - 1 = 2 by dc, show 3 - 2 = 1 by dc] at h; so [Nat.reducePow, Nat.pow_one] at h; ex zlt h
    (Nat.add_le_add (zmr _ zO) (zmr _ by(rw [Nat.mul_one]; ex zlm c zO))))
  | succ j ihj => ex by(intro α _ B S hne hB ha hS hl; bc c9 : B.length ≤ (ackP (i + 1) j) ^ c; ex zlt (ihj B S hne hB
    ha hS c9) (zal (zmr _ (zml _ (zml c zO))) _); ex by(let w := ackP (i + 1) j; let W := w ^ c; let G := chunkList W B;
    ob ⟨hw2, _, c6, _, e3, e2, e4, c8, d4, _⟩ := f5 hc B S hne hB hl c9; ob ⟨d1, c2, hal, c5, c4, c3,
    c1⟩ := pettie_nivasch_superblock_decomposition (s := 3) zO G S (c6.symm ▸ hB) (c6.symm ▸ ha) (c6.symm ▸ hS); hv d5 :
    (∑ q : Fin G.length, (sLo G q).flatten.length) ≤ (2 * (i + 2) + 2) * (∑ q : Fin G.length, (sls G S q).card) + (3 *
    (i + 2) - 2) * (c * (j + 1)) * (B.length - 1) := by(hv h1 := zfsl fun q (_ : q ∈ fsu) => (by
    ob ⟨g1, g2⟩ := e3 G[q.val] (zgm q.isLt); hv hq := ihj _ _ (znn by(rw [(c2 q).2.2.1]; ex g1)) (c2 q).1 (c2 q).2.1 (c2
     q).2.2.2 by(rw [(c2 q).2.2.1]; ex g2); rwa [(c2 q).2.2.1] at hq : (sLo G q).flatten.length ≤ (2 * (i + 2) + 2) *
     (sls G S q).card + (3 * (i + 2) - 2) * (c * (j + 1)) * (G[q.val].length - 1)); rw [fsa, nat_sum_mul_left,
    nat_sum_mul_left] at h1; ex zlt h1 (zal (zml _ d4) _)); hv c7 : ∀ (X : List (List α)), indb X → iaf 2 X.flatten →
    X.length = B.length → X.flatten.toFinset ⊆ sgs G S → X.flatten.length ≤ 2 * (sgs G S).card + (B.length - 1) := fun X
    h1 h2 h3 h4 => by(bc d3 : (sgs G S).Nonempty; ex by(have := ds2_blocked_length_le_sharp h1 h2 h4 d3 (znn by(rw [h3];
    ex zlp hne)); rw [h3] at this; om); ex by(rw [Finset.not_nonempty_iff_eq_empty.mp d3] at h4; rw
    [eq_nil_of_toFinset_subset_empty h4]; simp)); hv e0 := c7 _ c5.1 c5.2.1 (c5.2.2.1.trans (cAg lln c6)) c5.2.2.2;
    hv d8 := c7 _ c4.1 c4.2.1 (c4.2.2.1.trans (cAg lln c6)) c4.2.2.2; hv d0 := ds1_blocked_length_le c1.1 c1.2.1
    c1.2.2.2.1 (znn by(rw [c1.2.2.1, c6]; ex zlp hne)); rw [c1.2.2.1, c6] at d0; hv d2 := ihi (w - 1) _ _ (znn by(rw
    [c3.2.2.1]; ex e2)) c3.1 c3.2.1 c3.2.2.2 by(rw [c3.2.2.1]; ex c8); rw [c3.2.2.1, show w - 1 + 1 = w by om] at d2;
    hv e1 : c * w * (G.length - 1) ≤ c * (B.length - 1) := by(have : w ≤ W := by(simpa using zpr (by om : 0 < w) hc); rw
    [nms]; ex zml c (zlt (zmr _ this) e4)); hv d7 := c1.2.2.2.2; rw [c6] at d1; hv h1 : (3 * (i + 1) - 2) * (c * w) *
    (G.length - 1) ≤ (3 * (i + 1) - 2) * c * (B.length - 1) := by(rw [nms (3 * (i + 1) - 2) (c * w), nms (3 * (i + 1) -
    2) c]; ex zml _ e1); hv h3 : (3 * (i + 1) - 2) * c + 3 ≤ (3 * (i + 2) - 2) * c := by(rw [show 3 * (i + 2) - 2 = (3 *
    (i + 1) - 2) + 3 by om, nam]; have := zml 3 hc; om); hv h4 : ((3 * (i + 2) - 2) * (c * (j + 1)) + ((3 * (i + 1) - 2)
    * c + 3)) * (B.length - 1) ≤ (3 * (i + 2) - 2) * (c * (j + 2)) * (B.length - 1) := zmr _ (by
    have : (3 * (i + 2) - 2) * (c * (j + 2)) = (3 * (i + 2) - 2) * (c * (j + 1)) + (3 * (i + 2) - 2) * c := by(rg); om);
    hv d6 : (2 * (i + 2) + 2) * (∑ q : Fin G.length, (sls G S q).card) + (2 * (i + 2) + 2) * (sgs G S).card ≤ (2 * (i +
    2) + 2) * S.card := by(rw [← nma]; ex zml _ zO); hv h5 : (2 * (i + 1) + 2) * (sgs G S).card + 2 * (sgs G S).card ≤
    (2 * (i + 2) + 2) * (sgs G S).card := by(rw [← nam]; ex zmr _ zO); so [nam] at h4; lo [d1, d5, e0, d8, d0, d2, d7,
    h1, h4, d6, h5]))
private theorem g8 {α : Type*} [DecidableEq α] {s k N : Nat} (c2 : 5 ≤ s) (hk : 1 ≤ k) (hN : 2 ^ s ≤ N) (B : List (List
 α)) (S : Finset α) (c3 : B ≠ []) (hB : indb B) (ha : iaf s B.flatten) (hS : B.flatten.toFinset ⊆ S) (hl : B.length ≤ 2
 ^ k) : tfe (balBTree k B.length) S B ≤ N * (S.card + k ^ (s - 2) * (B.length - 1)) := by(hv c1 := g9 k hk s zO B S c3
 hB ha hS hl; hv c5 : 2 ≤ N := zlt (by dc : 2 ≤ 2 ^ 5) (zlt (zpr zO c2) hN); hv c4 : 2 * 2 ^ (s - 2) ≤ 2 ^
 s := by(have : 2 ^ s = 4 * 2 ^ (s - 2) := by(nth_rw 1 [show s = (s - 2) + 2 by om]; rw [npa]; rg); om); unfold
 totalFeathers; rw [nma]; hv h1 := c1.1; hv h2 := c1.2; hv h3 := zmr S.card (zlt c4 hN); rw [nms] at h3; hv h4 := zmr (k
 ^ (s - 2) * (B.length - 1)) c5; lo [h1, h2, h3, h4])
private theorem s8 {α : Type*} [DecidableEq α] {s c i j : Nat} {B : List (List α)} {S : Finset α} {G : List (List (List
 α))} {tHat : BTree} (hs5 : 5 ≤ s) (hodd : s % 2 = 1) (hc : 1 ≤ c) (hcs : s - 2 ≤ c) (hB : indb B) (ha : iaf s
 B.flatten) (hS : B.flatten.toFinset ⊆ S) (hGf : G.flatten = B) (hlc : tHat.leafCount = G.length) (hsp : (∑ q : Fin
 G.length, (G[q.val].length - 1)) ≤ B.length - 1) (hmg : (c * (j + 1)) ^ (s - 2) + c ^ (s - 2) * (j + 2) ^ (s - 3) ≤ (c
 * (j + 2)) ^ (s - 2)) (hl4 : G.flatten.flatten.length ≤ (∑ q : Fin G.length, (sLo G q).flatten.length) + (supFstBlocks
 G).flatten.length + (supLstBlocks G).flatten.length + (supMidTaggedBlocks G).flatten.length) (hal : (sgs G S).card + (∑
 q : Fin G.length, (sls G S q).card) ≤ S.card) (hsl : (∑ q : Fin G.length, (sLo G q).flatten.length) ≤ muP s (i + 1) *
 ((∑ q : Fin G.length, (sls G S q).card) + (c * (j + 1)) ^ (s - 2) * (B.length - 1))) (hfb : (supFstBlocks
 G).flatten.length ≤ muP (s - 1) (i + 1) * ((sgs G S).card + (c * (j + 2)) ^ (s - 3) * (B.length - 1))) (hlb :
 (supLstBlocks G).flatten.length ≤ muP (s - 1) (i + 1) * ((sgs G S).card + (c * (j + 2)) ^ (s - 3) * (B.length - 1)))
 (hhb : (shb G S).flatten.length ≤ muP s i * ((sgs G S).card + c ^ (s - 2) * (B.length - 1))) (hhf : tfe tHat (sgs G S)
 (shb G S) ≤ nuP s i * ((sgs G S).card + c ^ (s - 2) * (B.length - 1))) (hfe1 : Tdf (akT c (i + 1) (j + 1) B.length) S B
 ≤ (∑ q : Fin G.length, Tdf (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Tdf tHat (sgs G S) (shb G S) +
 (supFstBlocks G).flatten.length) (hfe2 : Thf (akT c (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Thf (akT c (i
 + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Thf tHat (sgs G S) (shb G S) + (supLstBlocks G).flatten.length)
 (hlfe : ∀ q : Fin G.length, tfe (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q) ≤ nuP s (i + 1) * ((sls G S
 q).card + (c * (j + 1)) ^ (s - 2) * (G[q.val].length - 1))) (hfmb : (supMidFeatherBlocks tHat G S).flatten.length ≤ muP
 (s - 2) (i + 1) * ((supMidFeatherSet tHat G S).card + (c * (j + 2)) ^ (s - 4) * (B.length - 1))) (hgmb :
 (supMidGoodBlocks tHat G S).flatten.length ≤ muP (s - 3) (i + 1) * ((supMidGoodSet tHat G S).card + (c * (j + 2)) ^ (s
 - 5) * (B.length - 1))) : B.flatten.length ≤ muP s (i + 1) * (S.card + (c * (j + 2)) ^ (s - 2) * (B.length - 1)) ∧ tfe
 (akT c (i + 1) (j + 1) B.length) S B ≤ nuP s (i + 1) * (S.card + (c * (j + 2)) ^ (s - 2) * (B.length - 1)) := by(ob ⟨k,
 hke⟩ : ∃ k, s = 2 * k + 3 := ⟨(s - 3) / 2, by(om)⟩; hv hcj : (c * (j + 2)) ^ (s - 3) * c = c ^ (s - 2) * (j + 2) ^ (s -
 3) := by(rw [nmpw, show s - 2 = (s - 3) + 1 by om, nps]; rg); ob ⟨hpm, hpn⟩ := (muP_nuP_happy (i := i + 1) zO).2 s hs5
 hodd; so [nasc] at hpm hpn; hv hfeM : tfe (akT c (i + 1) (j + 1) B.length) S B ≤ nuP s (i + 1) * (S.card + (c * (j +
 2)) ^ (s - 2) * (B.length - 1)) := by(hv hlf := g7 (nuP s (i + 1)) ((c * (j + 1)) ^ (s - 2)) (B.length - 1) hlfe hsp;
 hv h1 : nuP s i * c ^ (s - 2) ≤ nuP s i * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(simpa [nms] using zml (nuP s i * c ^
 (s - 2)) (zop (s - 3) (j + 2) zO)); hv h2 : 2 * muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3) ≤ 2 * muP (s - 1) (i + 1)
 * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(rw [← hcj]; ex zml _ (zrm _ hc)); hv h3 := zmr (c ^ (s - 2) * (j + 2) ^ (s -
 3)) hpn; hv hm : nuP s (i + 1) * (c * (j + 1)) ^ (s - 2) + nuP s i * c ^ (s - 2) + 2 * muP (s - 1) (i + 1) * (c * (j +
 2)) ^ (s - 3) ≤ nuP s (i + 1) * (c * (j + 2)) ^ (s - 2) := by(hv h0 := zml (nuP s (i + 1)) hmg; so [nma, nam, nms]
 at h0 h1 h2 h3 ⊢; lo [h0, h1, h2, h3]); hv htf : tfe (akT c (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, tfe
 (akT c (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + tfe tHat (sgs G S) (shb G S) + (supFstBlocks
 G).flatten.length + (supLstBlocks G).flatten.length := by(unfold totalFeathers; rw [fsa]; om); hv ha1 := zmr (B.length
 - 1) hm; hv ha2 := zmr (sgs G S).card hpn; hv ha3 := zml (nuP s (i + 1)) hal; so [nma, nam, nms]
 at hlf hhf hfb hlb ha1 ha2 ha3 ⊢; lo [htf, hlf, hhf, hfb, hlb, ha1, ha2, ha3]); rf ⟨?_, hfeM⟩;
 hv hod := pettie_odd_order_superblock_decomposition (by om : 1 ≤ k) tHat G S hlc.symm (hGf.symm ▸ hB) (hke ▸ hGf.symm ▸
 ha) (hGf.symm ▸ hS); rw [← hke] at hod; ob ⟨hmsp, hfd, hgd⟩ := hod; hv hm1 := o0 (by om : 4 ≤ s) (by om : 1 ≤ i + 1);
 hv hm2 := o0 (s := s - 1) zO (by om : 1 ≤ i + 1); rw [show s - 1 - 1 = s - 2 by om, show s - 1 - 2 = s - 3 by om]
 at hm2; hv hmc : 2 * muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3) + muP (s - 2) (i + 1) * nuP s i * c ^ (s - 2) + muP
 (s - 2) (i + 1) * (c * (j + 2)) ^ (s - 4) + muP (s - 3) (i + 1) * muP s i * c ^ (s - 2) + muP (s - 3) (i + 1) * (c * (j
 + 2)) ^ (s - 5) ≤ muP s (i + 1) * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(hv hcj4 : (c * (j + 2)) ^ (s - 4) * (c * (j +
 2)) = (c * (j + 2)) ^ (s - 3) := by(rw [show s - 3 = (s - 4) + 1 by om, nps]); hv hcj5 : (c * (j + 2)) ^ (s - 5) * (c *
 (j + 2)) = (c * (j + 2)) ^ (s - 4) := by(rw [show s - 4 = (s - 5) + 1 by om, nps]); hv h1 : 3 * (2 * muP (s - 1) (i +
 1) * (c * (j + 2)) ^ (s - 3)) ≤ 2 * muP (s - 1) (i + 1) * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(rw [← hcj];
 hv hz := zml (2 * muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3)) (by om : 3 ≤ c); so [nms] at hz ⊢; lo [hz]); hv h2 : 3
 * (muP (s - 2) (i + 1) * (c * (j + 2)) ^ (s - 4) + muP (s - 3) (i + 1) * (c * (j + 2)) ^ (s - 5)) ≤ 2 * muP (s - 1) (i
 + 1) * (c * (j + 2)) ^ (s - 3) := by(hv h6 : 6 ≤ c * (j + 2) := zlt (by dc : 6 ≤ 3 * 2) (zmm zO zO); hv h45 : (c * (j +
 2)) ^ (s - 5) ≤ (c * (j + 2)) ^ (s - 4) := by(rw [← hcj5]; ex zrm _ zO); hv ha1 := zmr ((c * (j + 2)) ^ (s - 4)) hm1;
 hv ha2 := zmm (zlt hm2 hm1) h45; hv hb := zmr (muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 4)) h6; hv he : (c * (j + 2))
 * (muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 4)) = muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3) := by(rw [← hcj4];
 rg); rw [he] at hb; rw [nms 2]; om); hv h3 := zml (muP (s - 2) (i + 1) * nuP s i + muP (s - 3) (i + 1) * muP s i) (zrm
 (c ^ (s - 2)) (zop (s - 3) (j + 2) zO)); hv h4 := zmr (c ^ (s - 2) * (j + 2) ^ (s - 3)) hpm; so [nma, nam, nms]
 at h1 h2 h3 h4 ⊢; om); hv hfl : (supMidFeatherBlocks tHat G S).flatten.length ≤ muP (s - 2) (i + 1) * (nuP s i * ((sgs
 G S).card + c ^ (s - 2) * (B.length - 1)) + (c * (j + 2)) ^ (s - 4) * (B.length - 1)) := zlt hfmb (zml _ (zar (zlt
 hfd.2.2.2.2 hhf) _)); hv hgl : (supMidGoodBlocks tHat G S).flatten.length ≤ muP (s - 3) (i + 1) * (muP s i * ((sgs G
 S).card + c ^ (s - 2) * (B.length - 1)) + (c * (j + 2)) ^ (s - 5) * (B.length - 1)) := zlt hgmb (zml _ (zar (zlt
 hgd.2.2.2.2 hhb) _)); rw [hGf, hmsp] at hl4; hv ha1 := zml (muP s (i + 1)) hal; hv ha2 := zmr (sgs G S).card hpm;
 hv ha3 := zmr (B.length - 1) hmc; hv ha4 := zmr (B.length - 1) (zml (muP s (i + 1)) hmg); so [nma, nam, nms]
 at hsl hfb hlb hfl hgl ha1 ha2 ha3 ha4 ⊢; lo [hl4, hsl, hfb, hlb, hfl, hgl, ha1, ha2, ha3, ha4])
/-- Pettie (2015) Lemma 5.3 (`doi:10.1145/2794075`): all-order blocked length and odd-order feather upper bounds. -/
theorem pettie_lemma5_3_blocked_bound.{u} : ∀ (s : Nat), 2 ≤ s → ∀ (c : Nat), 1 ≤ c → s - 2 ≤ c → ∀ (i j : Nat) {α :
 Type u} [DecidableEq α] (B : List (List α)) (S : Finset α), B ≠ [] → IsNodupBlocked B → IsAltFree s B.flatten →
 B.flatten.toFinset ⊆ S → B.length ≤ (ackP i j) ^ c → B.flatten.length ≤ muP s i * (S.card + (c * (j + 1)) ^ (s - 2) *
 (B.length - 1)) ∧ (5 ≤ s → s % 2 = 1 → totalFeathers (ackTree c i j B.length) S B ≤ nuP s i * (S.card + (c * (j + 1)) ^
 (s - 2) * (B.length - 1))) := by
 it s; induction s using Nat.strongRecOn with
 | ind s ihs =>
  it hs c hc hcs i; induction i with
  | zero => ex by(intro j α _ B S hne hB ha hS hl; hv hl2 : B.length ≤ 2 ^ (c * (j + 1)) := by(rw [ak0, ← Nat.pow_mul,
    nmc] at hl; ex hl); hv hb := dbbr s hs (c * (j + 1)) (nmp hc zO) B S hne hB ha hS hl2; hv hm0 := k6.1 s hs; hv hpm :
    1 ≤ muP s 0 := zlt (zop (s - 1) 2 zO) hm0; rf ⟨by(rw [nma]; ex zlt hb (Nat.add_le_add (zmr _ hm0) (zlm _ hpm))), fun
    hs5 hodd => by(so [ackTree]; ex g8 hs5 (nmp hc zO) (k6.2 s hs5 hodd) B S hne hB ha hS hl2)⟩)
  | succ i ihi =>
   it j; induction j with
   | zero =>
    intro α _ B S hne hB ha hS hl; hv h0 := ihi 0 B S hne hB ha hS (zlt hl by(rw [ackP_succ_zero]; ex zpl (ag2 i 0) c));
     rf ⟨zlt h0.1 (zmr _ (o7.1 s i hs)), fun hs5 hodd => ?_⟩
    hv hmn : ∀ k, nuP s 0 ≤ nuP s k := fun k => by induction k with
    | zero => ex le_refl _
    | succ k ik => ex zlt ik (o7.2 s k hs5 hodd)
    so [ackTree, Nat.zero_add, Nat.mul_one]; ex g8 hs5 hc (zlt (k6.2 s hs5 hodd) (hmn (i + 1))) B S hne hB ha hS
     by(simpa [ackP_succ_zero] using hl)
   | succ j ihj =>
    intro α _ B S hne hB ha hS hl; bc hs2 : s = 2; ex by(sb hs2; so [muP, show ¬ (2 : Nat) ≤ 1 by dc, ↓reduceIte,
     Nat.sub_self, Nat.pow_zero, Nat.one_mul]; rf ⟨?_, fun h5 => by(om)⟩; bc hSn : S.Nonempty;
     ex by(have := ds2_blocked_length_le_sharp hB ha hS hSn hne; have := Finset.card_pos.mpr hSn; om); ex by(rw
     [Finset.not_nonempty_iff_eq_empty.mp hSn] at hS; rw [eq_nil_of_toFinset_subset_empty hS]; simp)); bc hs3 : s = 3;
     ex by(sb hs3; hv h3 := ds3_blocked_ack_pow_bound hc (i + 1) (j + 1) B S hne hB ha hS hl; rf ⟨?_, fun h5 => by(om)⟩;
     rw [show muP 3 (i + 1) = 3 * (i + 2) by sp [muP], show 3 - 2 = 1 by om, Nat.pow_one]; hv ha1 := zmr S.card
     (by om : 2 * (i + 2) + 2 ≤ 3 * (i + 2)); hv ha2 := zmr (c * (j + 2) * (B.length - 1))
     (by om : 3 * (i + 2) - 2 ≤ 3 * (i + 2)); rw [show i + 1 + 1 = i + 2 by om, show j + 1 + 1 = j + 2 by om] at h3 ⊢;
     rw [nms (3 * (i + 2) - 2)] at h3; rw [nma]; om); hv hs4 : 4 ≤ s := by(om); bc hsm : B.length ≤ (ackP (i + 1) j) ^
     c; ex by(hv hp := ihj B S hne hB ha hS hsm; hv hpl := zpl (zml c (by om : j + 1 ≤ j + 2)) (s - 2); rf ⟨zlt hp.1
     (zml _ (zal (zmr _ hpl) _)), fun hs5 hodd => ?_⟩; unfold ackTree; dsimp only; so [hsm, ↓reduceIte]; ex zlt (hp.2
     hs5 hodd) (zml _ (zal (zmr _ hpl) _)))
    · let w := ackP (i + 1) j; let W := w ^ c; let G := chunkList W B; let tHat := akT c i (w - 1) G.length; let
       subs := (G.map lln).map (akT c (i + 1) j); ob ⟨hw2, _, hGf, _, hGe, hGp, hGW, hGle, hsp, hlc, _, _, hfe_fn⟩ := f5
       hc B S hne hB hl hsm; ob ⟨hl4, hloc, hal, hfst, hlst, hhat, hmid⟩ := pettie_nivasch_superblock_decomposition
       (s := s) zO G S (hGf.symm ▸ hB) (hGf.symm ▸ ha) (hGf.symm ▸ hS); hv hcw : (c * w) ^ (s - 2) * (G.length - 1) ≤ c
       ^ (s - 2) * (B.length - 1) := by(have : w ^ (s - 2) ≤ W := zpr (by om : 0 < w) hcs; rw [nmpw, nms]; ex zml _ (zlt
       (zmr _ this) hGW)); hv hsubB : ∀ {β : Type u} [DecidableEq β] (r : Nat) (hr : 2 ≤ r) (hrlt : r < s) (X : List
       (List β)) (T : Finset β), indb X → iaf r X.flatten → X.length = B.length → X.flatten.toFinset ⊆ T →
       X.flatten.length ≤ muP r (i + 1) * (T.card + (c * (j + 2)) ^ (r - 2) * (B.length - 1)) := fun r hr hrlt X T h1 h2
       h3 h4 => by(hv h := (ihs r hrlt hr c hc zO (i + 1) (j + 1) X T (znn by(rw [h3]; ex zlp hne)) h1 h2 h4 by(rw [h3];
       ex hl)).1; rwa [h3] at h); hv hfb := hsubB (s - 1) zO zO _ _ hfst.1 hfst.2.1 (hfst.2.2.1.trans (cAg lln hGf))
       hfst.2.2.2; hv hlb := hsubB (s - 1) zO zO _ _ hlst.1 hlst.2.1 (hlst.2.2.1.trans (cAg lln hGf)) hlst.2.2.2; rw
       [show s - 1 - 2 = s - 3 by om] at hfb hlb
      hv hsl : (∑ q : Fin G.length, (sLo G q).flatten.length) ≤
        muP s (i + 1) * ((∑ q : Fin G.length, (sls G S q).card) + (c * (j + 1)) ^ (s - 2) * (B.length - 1)) :=
       g7 (muP s (i + 1)) ((c * (j + 1)) ^ (s - 2)) (B.length - 1) (fun q => by
              ob ⟨g1, g2⟩ := hGe G[q.val] (zgm q.isLt); hv hq := (ihj _ _ (znn by(rw [(hloc q).2.2.1]; ex g1)) (hloc
               q).1 (hloc q).2.1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).1
              rwa [(hloc q).2.2.1] at hq) hsp
      hv hhb2 := ihi (w - 1) _ _ (znn by(rw [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.1 hhat.2.2.2 by(rw [hhat.2.2.1];
       ex hGle); hv hhb : (shb G S).flatten.length ≤ muP s i * ((sgs G S).card + c ^ (s - 2) * (B.length - 1)) := by(hv
       h1 := hhb2.1; rw [hhat.2.2.1, show w - 1 + 1 = w by om] at h1; ex zlt h1 (zml _ (zal hcw _))); hv hmg : (c * (j +
       1)) ^ (s - 2) + c ^ (s - 2) * (j + 2) ^ (s - 3) ≤ (c * (j + 2)) ^ (s - 2) := by(hv h1 := s4 (j := j + 1) (k := s
       - 2) zO; rw [show s - 2 - 1 = s - 3 by om] at h1; rw [nmpw, nmpw, ← nma]; ex zml _ h1); bc hev : s % 2 = 0;
       ex by(rf ⟨?_, fun _ hodd => by(om)⟩; hv hmb := hsubB (s - 2) zO zO _ _ hmid.1 hmid.2.1 (hmid.2.2.1.trans (cAg lln
       hGf)) hmid.2.2.2.1; rw [show s - 2 - 2 = s - 4 by om] at hmb; hv hhp := (muP_nuP_happy (i := i + 1) zO).1 s hs4
       hev; so [nasc] at hhp; hv hm1 := o0 hs4 (by om : 1 ≤ i + 1); hv hmc : 2 * muP (s - 1) (i + 1) * (c * (j + 2)) ^
       (s - 3) + muP (s - 2) (i + 1) * muP s i * c ^ (s - 2) + muP (s - 2) (i + 1) * (c * (j + 2)) ^ (s - 4) ≤ muP s (i
       + 1) * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(hv hcj : (c * (j + 2)) ^ (s - 3) * c = c ^ (s - 2) * (j + 2) ^ (s
       - 3) := by(rw [nmpw, show s - 2 = (s - 3) + 1 by om, nps]; rg); hv hcj4 : (c * (j + 2)) ^ (s - 4) * (c * (j + 2))
       = (c * (j + 2)) ^ (s - 3) := by(rw [show s - 3 = (s - 4) + 1 by om, nps]); hv h1 : 2 * (2 * muP (s - 1) (i + 1) *
       (c * (j + 2)) ^ (s - 3)) ≤ 2 * muP (s - 1) (i + 1) * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(rw [← hcj];
       hv hz := zml (2 * muP (s - 1) (i + 1) * (c * (j + 2)) ^ (s - 3)) (by om : 2 ≤ c); rw [nmc _ 2] at hz; so [nms]
       at hz ⊢; lo [hz]); hv h2 : 2 * (muP (s - 2) (i + 1) * (c * (j + 2)) ^ (s - 4)) ≤ 2 * muP (s - 1) (i + 1) * (c *
       (j + 2)) ^ (s - 3) := by(rw [← hcj4]; hv hz := zmm (zml 2 hm1) (zrm ((c * (j + 2)) ^ (s - 4)) (nmp
       (by om : 0 < c) (by om : 0 < j + 2))); so [nms] at hz ⊢; lo [hz]); hv h3 : muP (s - 2) (i + 1) * muP s i * c ^ (s
       - 2) ≤ muP (s - 2) (i + 1) * muP s i * (c ^ (s - 2) * (j + 2) ^ (s - 3)) := by(rw [← nms]; ex zrm _ (zop (s - 3)
       (j + 2) zO)); hv h4 := zmr (c ^ (s - 2) * (j + 2) ^ (s - 3)) hhp; so [nma, nam, nms] at h1 h2 h3 h4 ⊢; om);
       hv hml : (supMidTaggedBlocks G).flatten.length ≤ muP (s - 2) (i + 1) * (muP s i * ((sgs G S).card + c ^ (s - 2) *
       (B.length - 1)) + (c * (j + 2)) ^ (s - 4) * (B.length - 1)) := zlt hmb (zml _ (zar (zlt by(have := hmid.2.2.2.2;
       om) hhb) _)); rw [hGf] at hl4; rw [show j + 1 + 1 = j + 2 by om]; hv ha1 := zml (muP s (i + 1)) hal;
       hv ha2 := zmr (sgs G S).card hhp; hv ha3 := zmr (B.length - 1) hmc; hv ha4 := zmr (B.length - 1) (zml (muP s (i +
       1)) hmg); so [nma, nam, nms] at hsl hfb hlb hml ha1 ha2 ha3 ha4 ⊢; lo [hl4, hsl, hfb, hlb, hml, ha1, ha2, ha3,
       ha4]); ex by(hv hodd : s % 2 = 1 := zO; hv hs5 : 5 ≤ s := by(om); ob ⟨k, hke⟩ : ∃ k, s = 2 * k + 3 := ⟨(s - 3) /
       2, by(om)⟩; hv hhf : tfe tHat (sgs G S) (shb G S) ≤ nuP s i * ((sgs G S).card + c ^ (s - 2) * (B.length -
       1)) := by(hv h1 := hhb2.2 hs5 hodd; rw [hhat.2.2.1, show w - 1 + 1 = w by om] at h1; ex zlt h1 (zml _ (zal hcw
       _))); hv hfe := hfe_fn tHat subs rfl rfl; hv hlfe : ∀ q : Fin G.length, tfe (akT c (i + 1) j G[q.val].length)
       (sls G S q) (sLo G q) ≤ nuP s (i + 1) * ((sls G S q).card + (c * (j + 1)) ^ (s - 2) * (G[q.val].length -
       1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.val] (zgm q.isLt); hv hq := (ihj _ _ (znn by(rw [(hloc q).2.2.1];
       ex g1)) (hloc q).1 (hloc q).2.1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).2 hs5 hodd; rwa [(hloc q).2.2.1]
       at hq); hv hod := pettie_odd_order_superblock_decomposition (by om : 1 ≤ k) tHat G S hlc.symm (hGf.symm ▸ hB)
       (hke ▸ hGf.symm ▸ ha) (hGf.symm ▸ hS); rw [← hke] at hod; ob ⟨_, hfd, hgd⟩ := hod; hv hfmb := hsubB (s - 2) zO zO
       _ _ hfd.1 hfd.2.1 (hfd.2.2.1.trans (cAg lln hGf)) hfd.2.2.2.1; hv hgmb := hsubB (s - 3) zO zO _ _ hgd.1 hgd.2.1
       (hgd.2.2.1.trans (cAg lln hGf)) hgd.2.2.2.1; rw [show s - 2 - 2 = s - 4 by om] at hfmb; rw [show s - 3 - 2 = s -
       5 by om] at hgmb; hv hr := s8 hs5 hodd hc hcs hB ha hS hGf hlc hsp hmg hl4.le hal hsl hfb hlb hhb hhf hfe.1
       hfe.2.1 hlfe hfmb hgmb; rw [show j + 1 + 1 = j + 2 by om]; ex ⟨hr.1, fun _ _ => hr.2⟩)
/-- Pettie (2015) Lemma 7.8 quadratic order-4 feather coefficient `ν'_i = 3 C(i + 2, 2) + 3`. -/
def nu1P (i : Nat) : Nat := 3 * Nat.choose (i + 2) 2 + 3
/-- Pettie (2015) Lemma 7.8 cubic order-5 feather coefficient `ν''_i = 6 C(i + 3, 3) + 8 (i + 1)`. -/
def nu2P (i : Nat) : Nat := 6 * Nat.choose (i + 3) 3 + 8 * (i + 1)
/-- Pettie (2015) Lemma 7.8 sharp order-5 length coefficient `μ_{5, i}^{tight} = (i + 1) · 2^{i + 9}`. -/
def mu5Tight (i : Nat) : Nat := (i + 1) * 2 ^ (i + 9)
private theorem b5 (i : Nat) : nch (i + 3) 3 * 6 = (i + 3) * (i + 2) * (i + 1) := by
 induction i with | zero => dc | succ n ih =>
  rw [ncs (n + 3) 2]; hv h2 := x7 (n + 3); rw [show n + 3 - 1 = n + 2 by om] at h2; nl
private theorem q6 (i : Nat) : nu1P i + 3 * (i + 2) = nu1P (i + 1) ∧ nu2P i + 2 * (nu1P (i + 1) + 1) = nu2P (i + 1) ∧ 2
 * muP 4 (i + 1) + muP 3 (i + 1) * nu2P i + 2 * mu5Tight i ≤ mu5Tight (i + 1) := by
 hv h1 : nu1P i + 3 * (i + 2) = nu1P (i + 1) := by(unfold nu1P; rw [ncs (i + 2) 1, nc1]; rg); hv h2 : nu2P i + 2 * (nu1P
  (i + 1) + 1) = nu2P (i + 1) := by(unfold nu2P nu1P; rw [ncs (i + 3) 2]; rg); rf ⟨h1, h2, ?_⟩; hv hm4 : muP 4 (i + 1) ≤
  2 ^ (i + 6) := by(so [muP, ↓reduceIte]; rw [show (4 - 2) / 2 = 1 by dc, nc1, show i + 1 + 1 + 1 + 3 = i + 6 by om];
  ex Nat.sub_le _ _); hv c3 : muP 3 (i + 1) = 3 * (i + 2) := by(sp [muP]); hv c2 : nu2P i ≤ (i + 3) ^ 3 + 8 * (i +
  1) := by(unfold nu2P; have := b5 i; nl)
 hv c4 : ∀ n : Nat, 3 * (n + 2) * ((n + 3) ^ 3 + 8 * (n + 1)) ≤ 3 * 2 ^ (n + 8) := fun n => by
  induction n with | zero => dc | succ k ih =>
   bc hk : k ≤ 5; ex by(rc (by om : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> dc); ex by(hv hs : (k + 3) * ((k + 4) ^ 3 + 8 * (k + 2)) ≤ 2 * ((k + 2) * ((k
    + 3) ^ 3 + 8 * (k + 1))) := by(nlinarith [sq_nonneg k]); hv c1 := zml 3 hs; rw [show k + 1 + 2 = k + 3 by om, show k
    + 1 + 3 = k + 4 by om, show k + 1 + 1 = k + 2 by om, show k + 1 + 8 = (k + 8) + 1 by om, nps 2 (k + 8)]; lo [ih,
    c1])
 hv hp := zlt (zml (3 * (i + 2)) c2) (c4 i); rw [c3]; unfold mu5Tight; have : 2 ^ (i + 1 + 9) = 2 * 2 ^ (i + 9) := by(rw
  [show i + 1 + 9 = (i + 9) + 1 by om, nps]; rg); have : 2 ^ (i + 9) = 2 * 2 ^ (i + 8) := by(rw [nps]; rg); have : 2 ^
  (i + 8) = 4 * 2 ^ (i + 6) := by(rw [show i + 8 = (i + 6) + 2 by om, npa]; rg); nl
private theorem m3 {α : Type*} [DecidableEq α] {i k : Nat} (hk : 1 ≤ k) (B : List (List α)) (S : Finset α) (c2 : B ≠ [])
 (hB : indb B) (hS : B.flatten.toFinset ⊆ S) (hl : B.length ≤ 2 ^ k) : (iaf 4 B.flatten → Tdf (balBTree k B.length) S B
 ≤ nu1P i * (S.card + k ^ 2 * (B.length - 1)) ∧ Thf (balBTree k B.length) S B ≤ nu1P i * (S.card + k ^ 2 * (B.length -
 1))) ∧ (iaf 5 B.flatten → tfe (balBTree k B.length) S B ≤ nu2P i * (S.card + k ^ 3 * (B.length - 1)) ∧ B.flatten.length
 ≤ mu5Tight i * (S.card + k ^ 3 * (B.length - 1))) := by(hv h1 : 6 ≤ nu1P i := by(unfold nu1P; have := Nat.choose_pos
 (show 2 ≤ i + 2 by om); om); hv h2 : 14 ≤ nu2P i := by(unfold nu2P; have := Nat.choose_pos (show 3 ≤ i + 3 by om); om);
 hv h3 : 512 ≤ mu5Tight i := by(unfold mu5Tight; have := zpr (by om : 0 < 2) (show 9 ≤ i + 9 by om); ex zlt
 (by dc : 512 ≤ 1 * 2 ^ 9) (zmm zO this)); cn; ex by(it c5; hv c1 := g9 k hk 4 zO B S c2 hB c5 hS hl; rw [show 4 - 2 =
 2 by dc] at c1; so [Nat.reducePow] at c1; rw [nma]; ex ⟨zlt c1.1 (Nat.add_le_add (zmr _ zO) (zlm _ zO)), zlt c1.2
 (Nat.add_le_add (zmr _ zO) (zlm _ zO))⟩); ex by(it c4; hv c1 := a0 k hk B S c2 hB c4 hS hl; hv c3 := dbbr 5 zO k hk B S
 c2 hB c4 hS hl; rw [show 5 - 1 = 4 by dc, show 5 - 2 = 3 by dc] at c3; so [Nat.reducePow] at c3; rw [nma, nma]; ex ⟨zlt
 c1 (Nat.add_le_add (zmr _ zO) (zlm _ zO)), zlt c3 (Nat.add_le_add (zmr _ zO) (zlm _ zO))⟩))
private theorem b4 {α : Type*} [DecidableEq α] {i j w : Nat} {B : List (List α)} {S : Finset α} {G : List (List (List
 α))} {c1 : BTree} (e2 : B ≠ []) (hB : indb B) (hS : B.flatten.toFinset ⊆ S) (hl : B.length ≤ ackP (i + 1) (j + 1) ^ 3)
 (c6 : G.flatten = B) (d4 : (∑ q : Fin G.length, (G[q.val].length - 1)) ≤ B.length - 1) (c5 : (3 * w) ^ 2 * (G.length -
 1) ≤ 9 * (B.length - 1)) (c8 : Tdf (akT 3 (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Tdf (akT 3 (i + 1) j
 G[q.val].length) (sls G S q) (sLo G q)) + Tdf c1 (sgs G S) (shb G S) + (supFstBlocks G).flatten.length) (c7 : Thf (akT
 3 (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Thf (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) +
 Thf c1 (sgs G S) (shb G S) + (supLstBlocks G).flatten.length) (e5 : iaf 4 B.flatten) (d9 : Tdf c1 (sgs G S) (shb G S) ≤
 nu1P i * ((sgs G S).card + (3 * w) ^ 2 * (G.length - 1)) ∧ Thf c1 (sgs G S) (shb G S) ≤ nu1P i * ((sgs G S).card + (3 *
 w) ^ 2 * (G.length - 1))) (d7 : ∀ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q) ≤ nu1P
 (i + 1) * ((sls G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1)) ∧ Thf (akT 3 (i + 1) j G[q.val].length) (sls G
 S q) (sLo G q) ≤ nu1P (i + 1) * ((sls G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1))) : Tdf (akT 3 (i + 1) (j
 + 1) B.length) S B ≤ nu1P (i + 1) * (S.card + (3 * (j + 2)) ^ 2 * (B.length - 1)) ∧ Thf (akT 3 (i + 1) (j + 1)
 B.length) S B ≤ nu1P (i + 1) * (S.card + (3 * (j + 2)) ^ 2 * (B.length - 1)) := by(ob ⟨_, _, e4, c3, c2, _,
 _⟩ := pettie_nivasch_superblock_decomposition (s := 4) zO G S (c6.symm ▸ hB) (c6.symm ▸ e5) (c6.symm ▸ hS);
 hv d5 := (q6 i).1; hv c4 : ∀ (X : List (List α)), indb X → iaf 3 X.flatten → X.length = B.length → X.flatten.toFinset ⊆
 sgs G S → X.flatten.length ≤ 3 * (i + 2) * ((sgs G S).card + 3 * (j + 2) * (B.length - 1)) := fun X h1 h2 h3
 h4 => by(hv h := (pettie_lemma5_3_blocked_bound 3 zO 3 zO zO (i + 1) (j + 1) X _ (znn by(rw [h3]; ex zlp e2)) h1 h2 h4
 by(rw [h3]; ex hl)).1; rwa [h3, show muP 3 (i + 1) = 3 * (i + 2) by sp [muP], show 3 - 2 = 1 by dc, Nat.pow_one] at h);
 hv e0 := c4 _ c3.1 c3.2.1 (c3.2.2.1.trans (cAg lln c6)) c3.2.2.2; hv d6 := c4 _ c2.1 c2.2.1 (c2.2.2.1.trans (cAg lln
 c6)) c2.2.2.2; hv d3 := g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2) (B.length - 1) (fun q => (d7 q).1) d4; hv d2 := g7 (nu1P
 (i + 1)) ((3 * (j + 1)) ^ 2) (B.length - 1) (fun q => (d7 q).2) d4; hv e3 : nu1P (i + 1) * (3 * (j + 1)) ^ 2 + nu1P i *
 9 + 3 * (i + 2) * (3 * (j + 2)) ≤ nu1P (i + 1) * (3 * (j + 2)) ^ 2 := by(hv h1 : (3 * (j + 2)) ^ 2 = (3 * (j + 1)) ^ 2
 + 9 * (2 * j + 3) := by(rg); hv ha := zml (nu1P i) (by om : 9 ≤ 9 * (2 * j + 3)); hv hb := zml (3 * (i + 2))
 (by om : 3 * (j + 2) ≤ 9 * (2 * j + 3)); rw [h1, ← d5]; so [nma, nam, nms] at ha hb ⊢; lo [ha, hb]); hv e1 := zlt d9.1
 (zml _ (zal c5 _)); hv d8 := zlt d9.2 (zml _ (zal c5 _)); hv d1 := zmr (B.length - 1) e3; hv d0 := zml (nu1P (i + 1))
 e4; hv c9 := zmr (sgs G S).card d5.le; so [nma, nam, nms] at d3 d2 e1 d8 e0 d6 d1 d0 c9 ⊢; ex ⟨by(lo [c8, d3, e1, e0,
 d1, d0, c9]), by(lo [c7, d2, d8, d6, d1, d0, c9])⟩)
private theorem b2.{u} {α : Type u} [DecidableEq α] {i j w : Nat} {B : List (List α)} {S : Finset α} {G : List (List
 (List α))} {tHat : BTree} (hne : B ≠ []) (hB : indb B) (hS : B.flatten.toFinset ⊆ S) (hl : B.length ≤ ackP (i + 1) (j +
 1) ^ 3) (hGf : G.flatten = B) (hlc : tHat.leafCount = G.length) (hsp : (∑ q : Fin G.length, (G[q.val].length - 1)) ≤
 B.length - 1) (hcw3 : (3 * w) ^ 3 * (G.length - 1) ≤ 27 * (B.length - 1)) (hfe3 : Tdf (akT 3 (i + 1) (j + 1) B.length)
 S B ≤ (∑ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q)) + Tdf tHat (sgs G S) (shb G S)
 + (∑ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (supFstSet G S q) (sFs G q)) + (sgs G S).card) (hfe4 : Thf
 (akT 3 (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, Thf (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G
 q)) + Thf tHat (sgs G S) (shb G S) + (∑ q : Fin G.length, Thf (akT 3 (i + 1) j G[q.val].length) (supLstSet G S q) (sLt
 G q)) + (sgs G S).card) (ha5 : iaf 5 B.flatten) (hh5 : tfe tHat (sgs G S) (shb G S) ≤ nu2P i * ((sgs G S).card + (3 *
 w) ^ 3 * (G.length - 1)) ∧ (shb G S).flatten.length ≤ mu5Tight i * ((sgs G S).card + (3 * w) ^ 3 * (G.length - 1)))
 (hl5 : ∀ q : Fin G.length, tfe (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q) ≤ nu2P (i + 1) * ((sls G S
 q).card + (3 * (j + 1)) ^ 3 * (G[q.val].length - 1)) ∧ (sLo G q).flatten.length ≤ mu5Tight (i + 1) * ((sls G S q).card
 + (3 * (j + 1)) ^ 3 * (G[q.val].length - 1))) (hfd : ∀ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length)
 (supFstSet G S q) (sFs G q) ≤ nu1P (i + 1) * ((supFstSet G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1)))
 (hlh : ∀ q : Fin G.length, Thf (akT 3 (i + 1) j G[q.val].length) (supLstSet G S q) (sLt G q) ≤ nu1P (i + 1) *
 ((supLstSet G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1))) : tfe (akT 3 (i + 1) (j + 1) B.length) S B ≤ nu2P
 (i + 1) * (S.card + (3 * (j + 2)) ^ 3 * (B.length - 1)) ∧ B.flatten.length ≤ mu5Tight (i + 1) * (S.card + (3 * (j + 2))
 ^ 3 * (B.length - 1)) := by(ob ⟨hl4, _, hal, hfst, hlst, _, _⟩ := pettie_nivasch_superblock_decomposition (s := 5) zO G
 S (hGf.symm ▸ hB) (hGf.symm ▸ ha5) (hGf.symm ▸ hS); hv hpt := x8 G S (hGf.symm ▸ hS); ob ⟨_, hs2, hs3⟩ := q6 i;
 hv hhf := zlt hh5.1 (zml _ (zal hcw3 _)); hv hhl := zlt hh5.2 (zml _ (zal hcw3 _)); hv hfe5 : tfe (akT 3 (i + 1) (j +
 1) B.length) S B ≤ nu2P (i + 1) * (S.card + (3 * (j + 2)) ^ 3 * (B.length - 1)) := by(hv lfe := g7 (nu2P (i + 1)) ((3 *
 (j + 1)) ^ 3) (B.length - 1) (fun q => (hl5 q).1) hsp; hv fdf := hpt.2.1 ▸ g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2)
 (B.length - 1) hfd hsp; hv lhf := hpt.2.2 ▸ g7 (nu1P (i + 1)) ((3 * (j + 1)) ^ 2) (B.length - 1) hlh hsp; hv htf : tfe
 (akT 3 (i + 1) (j + 1) B.length) S B ≤ (∑ q : Fin G.length, tfe (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G
 q)) + tfe tHat (sgs G S) (shb G S) + (∑ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (supFstSet G S q) (sFs
 G q)) + (∑ q : Fin G.length, Thf (akT 3 (i + 1) j G[q.val].length) (supLstSet G S q) (sLt G q)) + 2 * (sgs G
 S).card := by(unfold totalFeathers; rw [fsa]; om); hv hm2 : nu2P (i + 1) * (3 * (j + 1)) ^ 3 + nu2P i * 27 + 2 * nu1P
 (i + 1) * (3 * (j + 1)) ^ 2 ≤ nu2P (i + 1) * (3 * (j + 2)) ^ 3 := by(hv h1 : (3 * (j + 2)) ^ 3 = (3 * (j + 1)) ^ 3 + 27
 * (3 * j ^ 2 + 9 * j + 7) := by(rg); hv ha := zml (nu2P i) (by no [] : 27 ≤ 27 * (3 * j ^ 2 + 9 * j + 7)); hv hb := zml
 (2 * nu1P (i + 1)) (by no [] : (3 * (j + 1)) ^ 2 ≤ 27 * (3 * j ^ 2 + 9 * j + 7)); rw [h1, ← hs2]; so [nma, nam, nms]
 at ha hb ⊢; om); hv ha1 := zmr (B.length - 1) hm2; hv ha2 := zml (nu2P (i + 1)) hal; hv ha3 := zmr (sgs G S).card
 hs2.le; so [nma, nam, nms, Nat.mul_one] at lfe hhf fdf lhf ha1 ha2 ha3 ⊢; lo [htf, lfe, hhf, fdf, lhf, ha1, ha2, ha3]);
 rf ⟨hfe5, ?_⟩; ob ⟨hmsp, hfdec, hgdec⟩ := pettie_odd_order_superblock_decomposition (k := 1) zO tHat G S hlc.symm
 (hGf.symm ▸ hB) (hGf.symm ▸ ha5) (hGf.symm ▸ hS); hv hll := g7 (mu5Tight (i + 1)) ((3 * (j + 1)) ^ 3) (B.length - 1)
 (fun q => (hl5 q).2) hsp; hv hsub : ∀ {β : Type u} [DecidableEq β] (r : Nat) (hr : 2 ≤ r) (hr5 : r ≤ 5) (X : List (List
 β)) (T : Finset β), indb X → iaf r X.flatten → X.length = B.length → X.flatten.toFinset ⊆ T → X.flatten.length ≤ muP r
 (i + 1) * (T.card + (3 * (j + 2)) ^ (r - 2) * (B.length - 1)) := fun r hr hr5 X T h1 h2 h3 h4 => by(hv
 h := (pettie_lemma5_3_blocked_bound r hr 3 zO zO (i + 1) (j + 1) X T (znn by(rw [h3]; ex zlp hne)) h1 h2 h4 by(rw [h3];
 ex hl)).1; rwa [h3] at h); hv hfb := hsub 4 zO zO _ _ hfst.1 hfst.2.1 (hfst.2.2.1.trans (cAg lln hGf)) hfst.2.2.2;
 hv hlb := hsub 4 zO zO _ _ hlst.1 hlst.2.1 (hlst.2.2.1.trans (cAg lln hGf)) hlst.2.2.2; hv hfmb := hsub 3 zO zO _ _
 hfdec.1 hfdec.2.1 (hfdec.2.2.1.trans (cAg lln hGf)) hfdec.2.2.2.1; hv hgmb := hsub 2 zO zO _ _ hgdec.1 hgdec.2.1
 (hgdec.2.2.1.trans (cAg lln hGf)) hgdec.2.2.2.1; so [show muP 2 (i + 1) = 2 by sp [muP], show 4 - 2 = 2 by dc, show 3 -
 2 = 1 by dc, Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.one_mul] at hfb hlb hfmb hgmb; hv hfl : (supMidFeatherBlocks
 tHat G S).flatten.length ≤ muP 3 (i + 1) * (nu2P i * ((sgs G S).card + 27 * (B.length - 1)) + 3 * (j + 2) * (B.length -
 1)) := zlt hfmb (zml _ (zar (zlt hfdec.2.2.2.2 hhf) _)); hv hgl : (supMidGoodBlocks tHat G S).flatten.length ≤ 2 *
 (mu5Tight i * ((sgs G S).card + 27 * (B.length - 1)) + (B.length - 1)) := zlt hgmb (zml _ (zar (zlt hgdec.2.2.2.2 hhl)
 _)); hv hm5 : mu5Tight (i + 1) * (3 * (j + 1)) ^ 3 + (2 * muP 4 (i + 1) * (3 * (j + 2)) ^ 2 + muP 3 (i + 1) * nu2P i *
 27 + muP 3 (i + 1) * (3 * (j + 2)) + 2 * mu5Tight i * 27 + 2) ≤ mu5Tight (i + 1) * (3 * (j + 2)) ^ 3 := by(hv hg1 : 1 ≤
 nu2P i := by(unfold nu2P; om); hv hg2 : 2 ≤ muP 3 (i + 1) := by(sp [muP]; om); hv h1 : (3 * (j + 2)) ^ 3 = (3 * (j +
 1)) ^ 3 + 27 * (3 * j ^ 2 + 9 * j + 7) := by(rg); hv h2 : (3 * (j + 2)) ^ 2 = 9 * (j + 2) ^ 2 := by(rg); hv h5 := zmr
 (27 * (3 * j ^ 2 + 9 * j + 7)) hs3; hv h6 := zml (2 * muP 4 (i + 1))
 (by no [] : 9 * (j + 2) ^ 2 ≤ 27 * (3 * j ^ 2 + 9 * j + 7)); hv h7a : muP 3 (i + 1) * (3 * (j + 2)) + 2 ≤ muP 3 (i + 1)
 * nu2P i * (3 * (j + 2) + 1) := by(hv ha := zmr (3 * (j + 2)) (zml (muP 3 (i + 1)) hg1); hv hb := zmm hg2 hg1;
 so [Nat.mul_one, nma] at ha hb ⊢; lo [ha, hb]); hv h7b := zml (muP 3 (i + 1) * nu2P i)
 (by no [] : 27 + 3 * (j + 2) + 1 ≤ 27 * (3 * j ^ 2 + 9 * j + 7)); hv h8 := zml (2 * mu5Tight i)
 (by no [] : 27 ≤ 27 * (3 * j ^ 2 + 9 * j + 7)); rw [h1, h2]; so [nma, nam, nms] at h5 h6 h7a h7b h8 ⊢; lo [h5, h6, h7a,
 h7b, h8]); rw [hGf, hmsp] at hl4; hv ha1 := zmr (B.length - 1) hm5; hv ha2 := zml (mu5Tight (i + 1)) hal; hv ha3 := zmr
 (sgs G S).card hs3; so [nma, nam, nms] at hll hfb hlb hfl hgl ha1 ha2 ha3 ⊢; lo [hl4, hll, hfb, hlb, hfl, hgl, ha1,
 ha2, ha3])
/-- Pettie (2015) Lemma 7.8 (`doi:10.1145/2794075`): tight order-4/5 blocked feather and length bounds for `c = 3`. -/
theorem pettie_lemma7_8_tight_order5_blocked {α : Type*} [DecidableEq α] : ∀ (i j : Nat) (B : List (List α)) (S : Finset
 α), B ≠ [] → IsNodupBlocked B → B.flatten.toFinset ⊆ S → B.length ≤ (ackP i j) ^ 3 → (IsAltFree 4 B.flatten →
 totalDoveFeathers (ackTree 3 i j B.length) S B ≤ nu1P i * (S.card + (3 * (j + 1)) ^ 2 * (B.length - 1)) ∧
 totalHawkFeathers (ackTree 3 i j B.length) S B ≤ nu1P i * (S.card + (3 * (j + 1)) ^ 2 * (B.length - 1))) ∧ (IsAltFree 5
 B.flatten → totalFeathers (ackTree 3 i j B.length) S B ≤ nu2P i * (S.card + (3 * (j + 1)) ^ 3 * (B.length - 1)) ∧
 B.flatten.length ≤ mu5Tight i * (S.card + (3 * (j + 1)) ^ 3 * (B.length - 1)))
 | 0, j, B, S, hne, hB, hS, hl => by(so [ackTree]; ex m3 zO B S hne hB hS by(rw [ak0, ← Nat.pow_mul, nmc] at hl; ex hl))
 | i + 1, 0, B, S, hne, hB, hS, hl => by(so [ackTree, Nat.zero_add, Nat.mul_one]; ex m3 zO B S hne hB hS by(simpa
   [ackP_succ_zero] using hl))
 | i + 1, j + 1, B, S, hne, hB, hS, hl => by(bc hsm : B.length ≤ (ackP (i + 1) j) ^ 3; ex by(hv
   hp := pettie_lemma7_8_tight_order5_blocked (i + 1) j B S hne hB hS hsm; hv hp2 : (3 * (j + 1)) ^ 2 ≤ (3 * (j + 2)) ^
   2 := zpl zO 2; hv hp3 : (3 * (j + 1)) ^ 3 ≤ (3 * (j + 2)) ^ 3 := zpl zO 3; cn; ex by(it h4; ob ⟨a, b⟩ := hp.1 h4;
   unfold ackTree; dsimp only; so [hsm, ↓reduceIte]; ex ⟨zlt a (zml _ (zal (zmr _ hp2) _)), zlt b (zml _ (zal (zmr _
   hp2) _))⟩); ex by(it h5; ob ⟨a, b⟩ := hp.2 h5; unfold ackTree; dsimp only; so [hsm, ↓reduceIte]; ex ⟨zlt a (zml _
   (zal (zmr _ hp3) _)), zlt b (zml _ (zal (zmr _ hp3) _))⟩)); ex by(let w := ackP (i + 1) j; let W := w ^ 3; let
   G := chunkList W B; let tHat := akT 3 i (w - 1) G.length; let subs := (G.map lln).map (akT 3 (i + 1) j); ob ⟨hw2, _,
   hGf, _, hGe, hGp, hGW, hGle, hsp, hlc, _, _, hfe_fn⟩ := f5 (by om : 1 ≤ 3) B S hne hB hl hsm; hv hfe := hfe_fn
   tHat subs rfl rfl; hv hcw2 : (3 * w) ^ 2 * (G.length - 1) ≤ 9 * (B.length - 1) := by(have : w ^ 2 ≤ W := zpr
   (by om : 0 < w) zO; rw [show (3 * w) ^ 2 * (G.length - 1) = 9 * (w ^ 2 * (G.length - 1)) by rg]; ex zml 9 (zlt (zmr _
   this) hGW)); hv hcw3 : (3 * w) ^ 3 * (G.length - 1) ≤ 27 * (B.length - 1) := by(rw [show (3 * w) ^ 3 * (G.length - 1)
   = 27 * (W * (G.length - 1)) by dsimp [W]; rg]; ex zml 27 hGW); hv hflSub : ∀ (F : Fin G.length → List (List α)) (q :
   Fin G.length), (F q).flatten.Sublist (((lfr G.length).flatMap F).flatten) := fun F q => by(rw [fmf];
   rc List.append_of_mem (List.mem_finRange q) with ⟨l1, l2, he⟩; rw [he, lFma, lFmc]; ex (zsal _ _).trans (zsar _ _));
   cn; ex by(it ha4; ob ⟨_, hloc, _, _, _, hhat, _⟩ := pettie_nivasch_superblock_decomposition (s := 4) zO G S (hGf.symm
   ▸ hB) (hGf.symm ▸ ha4) (hGf.symm ▸ hS); hv hh4 := (pettie_lemma7_8_tight_order5_blocked i (w - 1) _ _ (znn by(rw
   [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.2.2 by(rw [hhat.2.2.1]; ex hGle)).1 hhat.2.1; rw [hhat.2.2.1, show w - 1 + 1 =
   w by om] at hh4; hv hl4 : ∀ q : Fin G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q) ≤ nu1P (i +
   1) * ((sls G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1)) ∧ Thf (akT 3 (i + 1) j G[q.val].length) (sls G S
   q) (sLo G q) ≤ nu1P (i + 1) * ((sls G S q).card + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1)) := fun q => by(ob ⟨g1,
   g2⟩ := hGe G[q.val] (zgm q.isLt); hv hq := (pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(rw [(hloc
   q).2.2.1]; ex g1)) (hloc q).1 (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).1 (hloc q).2.1; rwa [(hloc q).2.2.1]
   at hq); ex b4 hne hB hS hl hGf hsp hcw2 hfe.1 hfe.2.1 ha4 hh4 hl4); ex by(it ha5; ob ⟨_, hloc, _, hfst, hlst, hhat,
   _⟩ := pettie_nivasch_superblock_decomposition (s := 5) zO G S (hGf.symm ▸ hB) (hGf.symm ▸ ha5) (hGf.symm ▸ hS);
   hv hpt := x8 G S (hGf.symm ▸ hS); hv hh5 := (pettie_lemma7_8_tight_order5_blocked i (w - 1) _ _ (znn by(rw
   [hhat.2.2.1]; ex hGp)) hhat.1 hhat.2.2.2 by(rw [hhat.2.2.1]; ex hGle)).2 hhat.2.1; rw [hhat.2.2.1, show w - 1 + 1 =
   w by om] at hh5; hv hl5 : ∀ q : Fin G.length, tfe (akT 3 (i + 1) j G[q.val].length) (sls G S q) (sLo G q) ≤ nu2P (i +
   1) * ((sls G S q).card + (3 * (j + 1)) ^ 3 * (G[q.val].length - 1)) ∧ (sLo G q).flatten.length ≤ mu5Tight (i + 1) *
   ((sls G S q).card + (3 * (j + 1)) ^ 3 * (G[q.val].length - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.val] (zgm
   q.isLt); hv hq := (pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(rw [(hloc q).2.2.1]; ex g1)) (hloc q).1
   (hloc q).2.2.2 by(rw [(hloc q).2.2.1]; ex g2)).2 (hloc q).2.1; rwa [(hloc q).2.2.1] at hq); hv hfd : ∀ q : Fin
   G.length, Tdf (akT 3 (i + 1) j G[q.val].length) (supFstSet G S q) (sFs G q) ≤ nu1P (i + 1) * ((supFstSet G S q).card
   + (3 * (j + 1)) ^ 2 * (G[q.val].length - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.val] (zgm q.isLt);
   hv hq := ((pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(sp [supFst]; ex g1)) (fun b hb => hfst.1 b (lF2
   ⟨q, List.mem_finRange q, hb⟩)) (hpt.1 q).1 by(sp [supFst]; ex g2)).1 (hfst.2.1.sublist (hflSub (sFs G) q))).1; rwa
   [show (supFst G q).length = G[q.val].length by sp [supFst]] at hq); hv hlh : ∀ q : Fin G.length, Thf (akT 3 (i + 1) j
   G[q.val].length) (supLstSet G S q) (sLt G q) ≤ nu1P (i + 1) * ((supLstSet G S q).card + (3 * (j + 1)) ^ 2 *
   (G[q.val].length - 1)) := fun q => by(ob ⟨g1, g2⟩ := hGe G[q.val] (zgm q.isLt);
   hv hq := ((pettie_lemma7_8_tight_order5_blocked (i + 1) j _ _ (znn by(sp [supLst]; ex g1)) (fun b hb => hlst.1 b (lF2
   ⟨q, List.mem_finRange q, hb⟩)) (hpt.1 q).2 by(sp [supLst]; ex g2)).1 (hlst.2.1.sublist (hflSub (sLt G) q))).2; rwa
   [show (supLst G q).length = G[q.val].length by sp [supLst]] at hq); ex b2 hne hB hS hl hGf hlc hsp hcw3 hfe.2.2.1
   hfe.2.2.2 ha5 hh5 hl5 hfd hlh)))
/-- Count of per-color symbol transitions along a `k`-colored sequence `L : List (α × Fin k)`. -/
def countColorChanges {α : Type*} [DecidableEq α] {k : Nat} (cur : Fin k → Option α) : List (α × Fin k) → Nat
 | [] => 0
 | (a, c) :: rest => if cur c = some a then countColorChanges cur rest else 1 + countColorChanges (fun c' => if c' = c
   then some a else cur c') rest
private theorem o1 {α : Type*} [DecidableEq α] {k : Nat} : ∀ (L : List (α × Fin k)) (c1 : Fin k → Option α),
  countColorChanges c1 L = ∑ c : Fin k, let st := (L.filter (fun p => decide (p.2 = c))).map Prod.fst
    match c1 c with | none => (cma st).length | some x => (cma (x :: st)).length - 1
 | [], c1 => by
  so [countColorChanges, List.filter_nil, List.map_nil]; symm; ex Finset.sum_eq_zero fun c _ => by(cases c1 c <;>
   sp [compressAdj])
 | (a, c₀) :: rest, c1 => by
  so [countColorChanges]; bc he : c1 c₀ = some a; ex by(so [he, ↓reduceIte, o1 rest c1]; rf fsc rfl fun c _ => ?_;
   bc c2 : c₀ = c; { sb c2; so [lFic, decide_true, lmc, he, compressAdj, ↓reduceIte] }; { sp [c2] })
  · so [he, ↓reduceIte, o1 rest (fun c' => if c' = c₀ then some a else c1 c')]
    hv hs : ∀ c : Fin k,
     (match c1 c with
       | none => (cma ((((a, c₀) :: rest).filter (fun p => decide (p.2 = c))).map Prod.fst)).length | some x => (cma
     (x :: (((a, c₀) :: rest).filter (fun p => decide (p.2 = c))).map Prod.fst)).length - 1) = (if c = c₀ then 1 else 0)
     + (match (if c = c₀ then some a else c1 c) with
         | none => (cma ((rest.filter (fun p => decide (p.2 = c))).map Prod.fst)).length | some x => (cma (x ::
     (rest.filter (fun p => decide (p.2 = c))).map Prod.fst)).length - 1) := fun c => by
     bc c2 : c = c₀
     · sb c2; let st := (rest.filter (fun p => decide (p.2 = c))).map Prod.fst; hv hp : 1 ≤ (cma (a ::
        st)).length := by(ob ⟨_, ht⟩ := compressAdj_head a st; rw [ht]; simp)
       cases hc : c1 c with
       | none => ex by(so [lFic, decide_true, lmc, ↓reduceIte]; change (cma (a :: st)).length = 1 + ((cma (a ::
         st)).length - 1); om)
       | some x => ex by(have : x ≠ a := fun h => he (h ▸ hc); so [lFic, decide_true, lmc, ↓reduceIte, compressAdj,
         this, llc]; change (cma (a :: st)).length + 1 - 1 = 1 + ((cma (a :: st)).length - 1); om)
     ex by(have : c₀ ≠ c := fun h => c2 h.symm; sp [c2, this])
    rw [fsc rfl fun c _ => hs c, fsa, Finset.sum_eq_single (f := fun c : Fin k => if c = c₀ then 1 else 0) c₀ (fun _ _
     h => by(sp [h])) (fun h => absurd (fmu c₀) h)]; simp
private theorem x2 {α : Type*} [DecidableEq α] {s : Nat} {w : List α} {S : Finset α} (hw : IsDSSeq s w) (hS : w.toFinset
 ⊆ S) : w.length ≤ dsl s S.card := by
 let L := S.toList; hv c1 : L.length = S.card := Finset.length_toList S; hv c4 : L.Nodup := Finset.nodup_toList S;
  hv c2 : ∀ x ∈ w, L.idxOf x < S.card := fun x hx => by(rw [← c1, List.idxOf_lt_length_iff]; ex Finset.mem_toList.mpr
  (hS (lt2 hx))); let wf : List (Fin S.card) := w.attach.map fun ⟨x, hx⟩ => ⟨L.idxOf x, c2 x hx⟩
 hv c5 : IsDSSeq s wf := by
  cn; ex by(rw [IsAdjFree, List.isChain_iff_getElem]; it i hi; hv hi' : i + 1 < w.length := by(simpa [wf] using hi);
   so [wf, lgm, List.getElem_attach]; it he; hv h1 := lgi (c1.symm ▸ c2 (w[i]'by(om)) (zgm zO)); hv h2 := lgi (c1.symm ▸
   c2 (w[i + 1]'hi') (zgm hi')); ex (List.isChain_iff_getElem.mp hw.1) i hi' by(rw [← h1, ← h2]; congr 1; ex cAg Fin.val
   he))
  · it a b c7 c3; hv h1 := List.Sublist.map (fun i : Fin S.card => L[i.val]'(c1.symm ▸ i.isLt)) c3; rw [lmm] at h1;
     hv h2 : (w.attach.map ((fun i : Fin S.card => L[i.val]'(c1.symm ▸ i.isLt)) ∘ fun p : {x // x ∈ w} => (⟨L.idxOf p.1,
     c2 p.1 p.2⟩ : Fin S.card))) = w := by(rw [List.map_congr_left (g := Subtype.val) fun ⟨x, hx⟩ _ => lgi (c1.symm ▸ c2
     x hx)]; simp)
    hv c6 : ∀ (k : Nat) (x y : Fin S.card), (aw x y k).map (fun i => L[i.val]'(c1.symm ▸ i.isLt)) = aw
     (L[x.val]'(c1.symm ▸ x.isLt)) (L[y.val]'(c1.symm ▸ y.isLt)) k := fun k => by
     induction k with | zero => intros; rfl | succ k ih => it x y; sp [altWord, ih]
    rw [h2, c6] at h1; ex hw.2 _ _ (fun he => c7 (Fin.ext ((lnj c4).mp he))) h1
 simpa [wf] using ldis s S.card wf c5
private def f6 {α : Type*} [DecidableEq α] {k : Nat} (cur : Fin k → Option α) : List (α × Fin k) → List (α × Fin k) ×
 Option ((α × Fin k) × List (α × Fin k))
 | [] => ([], none) | p :: ps => if cur p.2 = some p.1 then let r := f6 cur ps; (p :: r.1, r.2) else ([], some (p, ps))
private theorem r8 {α : Type*} [DecidableEq α] {k : Nat} (cur : Fin k → Option α) :
  ∀ L : List (α × Fin k), let r := f6 cur L
    countColorChanges cur r.1 = 0 ∧ match r.2 with
    | none => L = r.1 | some (p, post) => L = r.1 ++ p :: post ∧ countColorChanges cur L = 1 + countColorChanges (fun
      c' => if c' = p.2 then some p.1 else cur c') post
 | [] => by(sp [f6, countColorChanges])
 | (a, c) :: ps => by
  so [f6]; bc he : cur c = some a
  · so [he, ↓reduceIte]; hv ih := r8 cur ps; dsimp only at ih; rf ⟨by(sp [countColorChanges, he, ih.1]), ?_⟩
    cases hr : (f6 cur ps).2 with
    | none => ex by(rw [hr] at ih; ex cAg ((a, c) :: ·) ih.2)
    | some pr => ex by(rc pr with ⟨p, post⟩; rw [hr] at ih; ex ⟨by(rw [lca]; ex cAg ((a, c) :: ·) ih.2.1), by(sp
      [countColorChanges, he, ih.2.2])⟩)
  ex by(so [he, ↓reduceIte]; ex ⟨rfl, rfl, by(sp [countColorChanges, he])⟩)
/-- Pettie (2015) Thm 7.9 (`doi:10.1145/2794075`): `k`-color `2`-sparse shuffle bound `(1 + ∑ |w_c|) * (λ_s(k)+1)`. -/
theorem twoSparse_shuffle_length_le {α : Type*} [DecidableEq α] {s k : Nat} (L : List (α × Fin k)) (hDS : IsDSSeq s
 (L.map Prod.fst)) : L.length ≤ (1 + ∑ c : Fin k, (compressAdj ((L.filter (fun p => decide (p.2 = c))).map
 Prod.fst)).length) * (dsLambda s k + 1) := by
 hv hz : ∀ (L : List (α × Fin k)) (cur : Fin k → Option α), IsDSSeq s (L.map Prod.fst) → countColorChanges cur L = 0 →
  L.length ≤ dsl s k := fun L cur hds h0 => by
  hv c8 : ∀ p ∈ L, cur p.2 = some p.1 := by
   clear hds; induction L with | nil => it p hp; simp at hp | cons p ps ih =>
    so [countColorChanges] at h0; bc he : cur p.2 = some p.1; ex by(so [he, ↓reduceIte] at h0; it q hq; rc lc1 hq with
     rfl | hq'; { ex he }; { ex ih h0 q hq' }); ex by(so [he, ↓reduceIte] at h0; om)
  let S : Finset α := (fsu : Finset (Fin k)).biUnion fun c => match cur c with | some a => {a} | none => ∅
  hv d0 : S.card ≤ k := by(hv h1 : S.card ≤ ∑ c : Fin k,
   (match cur c with | some a => ({a} : Finset α) | none => ∅).card := fcbl; hv h2 : (∑ c : Fin k,
   (match cur c with | some a => ({a} : Finset α) | none => ∅).card) ≤ ∑ _c : Fin k, 1 := Finset.sum_le_sum fun c
   _ => by(cases cur c <;> simp); simp at h2; om); hv c6 : (L.map Prod.fst).toFinset ⊆ S := fun a ha => by(rc lM1
   (List.mem_toFinset.mp ha) with ⟨p, hp, rfl⟩; ex fb2 ⟨p.2, fmu _, by(rw [c8 p hp]; simp)⟩); hv hl := x2 hds c6;
   have := dsLambda_mono_n s d0; so [llm] at hl; om
 hv hm : ∀ (M : Nat) (L : List (α × Fin k)) (cur : Fin k → Option α), IsDSSeq s (L.map Prod.fst) → countColorChanges cur
  L ≤ M → L.length ≤ (M + 1) * (dsl s k + 1) := fun M => by
  induction M with | zero => it L cur hds h0; have := hz L cur hds zO; nl | succ M ih =>
   it L cur hds hle; hv c2 := r8 cur L; dsimp only at c2
   cases hr : (f6 cur L).2 with
   | none => ex by(rw [hr] at c2; have := hz L cur hds by(rw [c2.2]; ex c2.1); nl)
   | some pr =>
    rc pr with ⟨p, c1⟩; rw [hr] at c2; let c3 := (f6 cur L).1; hv c9 : L = c3 ++ p :: c1 := c2.2.1; hv c5 : L.map
     Prod.fst = c3.map Prod.fst ++ (p.1 :: c1.map Prod.fst) := by(rw [c9, List.map_append, lmc]); hv c7 : IsDSSeq s
     (c3.map Prod.fst) := ⟨IsAdjFree.of_append_left (v := p.1 :: c1.map Prod.fst) (c5 ▸ hds.1), hds.2.sublist (c5 ▸ zsal
     _ _)⟩
    hv c4 : IsDSSeq s (c1.map Prod.fst) := ⟨by
            hv h1 := IsAdjFree.of_append_right (u := c3.map Prod.fst) (c5 ▸ hds.1)
            cases hpm : c1.map Prod.fst with
            | nil => sp [IsAdjFree]
            | cons y ys => rw [hpm] at h1; ex (List.isChain_cons_cons.mp h1).2,
          hds.2.sublist (c5 ▸ (lcs _ _).trans (zsar _ _))⟩
    have := hz c3 cur c7 c2.1; have := ih c1 (fun c' => if c' = p.2 then some p.1 else cur c') c4 zO; have : L.length =
     c3.length + 1 + c1.length := by(rw [c9, lla, llc]; om); nl
 hv h1 := hm (countColorChanges (fun _ => none) L) L (fun _ => none) hDS (le_refl _); rw [o1 L (fun _ => none)] at h1;
  simpa [Nat.add_comm] using h1
private theorem o2 {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) : ∀ L : List α, (cma (L.map f)).length ≤
 (cma L).length
 | [] => by sp [compressAdj] | [_] => by sp [compressAdj]
 | x :: y :: r => by(hv ih := o2 f (y :: r); bc c1 : x = y; ex by(sb c1; simpa [compressAdj] using ih); ex by(bc hf : f
   x = f y <;> so [lmc, compressAdj, c1, hf, ↓reduceIte, llc]; ex zlt ih (Nat.le_succ _); ex Nat.succ_le_succ ih))
private theorem r2 (i : Nat) : nu2P i ≤ 64 * 2 ^ i := by
 hv c1 : nu2P i ≤ (i + 3) ^ 3 + 8 * (i + 1) := by(unfold nu2P; have := b5 i; nl)
 hv hp : ∀ n : Nat, (n + 3) ^ 3 + 8 * (n + 1) ≤ 64 * 2 ^ n := fun n => by
  induction n with | zero => dc | succ k ih =>
   bc hk : k ≤ 4; ex by(rc (by om : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> dc);
    ex by(have : (k + 4) ^ 3 + 8 * (k + 2) ≤ 2 * ((k + 3) ^ 3 + 8 * (k + 1)) := by(nlinarith [sq_nonneg k]); rw [show k
    + 1 + 3 = k + 4 by om, show k + 1 + 1 = k + 2 by om, nps 2 k]; ln)
 ex zlt c1 (hp i)
private theorem a7 (i : Nat) : 2 ^ (i + 17) * ackP i 2 ≤ ackP (i + 2) 2 := by(hv h1 : 2 ^ (i + 3) * ackP i 2 ≤ ackP (i +
 1) 2 := by(rw [ass, ac1, show i + 3 = i + 1 + 2 by om]; ex zml _ (amr i
 (by have : 2 ^ 3 ≤ 2 ^ (i + 1 + 2) := zpr zO zO; om))); hv h2 : 2048 ≤ ackP (i + 1) 2 := by(rw [show (2048 : Nat) =
 ackP 1 2 by sp [ass, ac1, ak0]]; ex aml zO 2); hv h3 : 2 ^ 14 ≤ ackP i (ackP (i + 1) 2 - 1) := zlt
 (by sp [ak0] : 2 ^ 14 ≤ ackP 0 13) (zlt (aml zO 13) (amr i zO)); hv h4 : ackP (i + 1) 3 ≤ ackP (i + 2) 2 := by(rw [ass
 (i + 1) 1, ac1]; ex zlt (amr (i + 1) (by have : 2 ^ 4 ≤ 2 ^ (i + 1 + 1 + 2) := zpr zO zO; om)) (zlm _ (npp zO))); rw
 [show 2 ^ (i + 17) * ackP i 2 = (2 ^ (i + 3) * ackP i 2) * 2 ^ 14 by rw [show i + 17 = (i + 3) + 14 by om, npa]; rg];
 ex zlt (zlt (zmm h1 h3) (ass i 2).symm.le) h4)
private theorem m9 {s n γ : Nat} (hs : 4 ≤ s) (w : List (Fin n)) (hw : IsDSSeq s w) (hne : w ≠ []) (hseg : ∀ seg : List
 (Fin n), IsDSSeq (s - 2) seg → seg.toFinset ⊆ fsu → seg.length ≤ γ * seg.toFinset.card) :
  let c := s - 2; w.length ≤ γ * (muP s (iak (2 * n) - 1) * ((1 + (3 * c) ^ c * 2) * n)) := by
 let c := s - 2; ob ⟨B, hBne, hBnd, hBalt, hBS, hBl, hwle⟩ := ds_greedy_blocked_reduction (s := s) zO hw (fsubu _) hne γ
  hseg; so [fcu, fcf] at hBl hwle; let i := iak (2 * n) - 1; hv hBa : B.length ≤ (ackP i 2) ^ c := zlt (zlt (zlt hBl
  (Nat.sub_le _ 1)) (laia (2 * n))) ((Nat.pow_one (ackP i 2)).symm.trans_le (zpr (nll zD (ag2 i 2)) (by om : 1 ≤ c)));
  hv hub := (pettie_lemma5_3_blocked_bound s zO c zO (le_refl _) i 2 B fsu hBne hBnd hBalt hBS hBa).1; so [fcu, fcf]
  at hub; hv hK : n + (c * (2 + 1)) ^ (s - 2) * (B.length - 1) ≤ (1 + (3 * c) ^ c * 2) * n := by(rw [show c * (2 + 1) =
  3 * c by rg]; hv hz := zml ((3 * c) ^ c) (by om : B.length - 1 ≤ 2 * n); so [nam, Nat.one_mul, nms] at hz ⊢; lo [hz]);
  ex zlt hwle (zml _ (zlt hub (zml _ hK)))
/-- Order-4 upper bound (Agarwal–Sharir–Shor 1989 / Pettie 2015): `dsLambda 4 n ≤ 2336 * n * 2 ^ invAck (2 * n)`. -/
theorem agarwal_sharir_shor_lambda4_upper (n : Nat) : dsLambda 4 n ≤ 2336 * n * 2 ^ invAck (2 * n) := by(rf (dsli 4 n
 _).mpr fun w hw => ?_; bc hne : w = []; { sp [hne] }; hv hs := m9 (s := 4) zO w hw hne (γ := 2) fun seg hseg _ => by(hv
 h := x2 hseg (Finset.Subset.refl _); rw [dsLambda_two_eq] at h; split_ifs at h <;> om); hv hip : 1 ≤ iak (2 * n) := iap
 (2 * n); hv hm4 : muP 4 (iak (2 * n) - 1) ≤ 16 * 2 ^ iak (2 * n) := by(so [muP, ↓reduceIte]; change 2 ^ nch (iak (2 *
 n) - 1 + 1 + 1 + 3) 1 - 3 * (2 * (iak (2 * n) - 1 + 1 + 1 + 1)) ^ 1 ≤ _; rw [nc1]; ex zlt (Nat.sub_le _ _) by(rw [show
 invAck (2 * n) - 1 + 1 + 1 + 3 = invAck (2 * n) + 4 by om, npa]; ring_nf; rfl)); rw [show 2336 * n * 2 ^ invAck (2 * n)
 = 2 * ((16 * 2 ^ invAck (2 * n)) * ((1 + (3 * 2) ^ 2 * 2) * n)) by rg]; ex zlt hs (zml 2 (zmr _ hm4)))
/-- All-order upper bound (Agarwal–Sharir–Shor 1989, Nivasch 2010, Pettie 2015 Thm 1.1) for even and odd orders. -/
theorem agarwal_sharir_shor_pettie_upper : (∀ t : Nat, 1 ≤ t → ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, dsLambda (2 * t + 2) n ≤ C
 * n * 2 ^ Nat.choose (invAck (2 * n) + t + 4) t) ∧ (∀ t : Nat, 1 ≤ t → ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, dsLambda (2 * t +
 3) n ≤ C * n * (invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ Nat.choose (invAck (2 * n) + t + 4) t) := by
 hv d5 : ∀ t : Nat, 1 ≤ t → ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, dsl (2 * t + 2) n ≤ C * n * 2 ^ nch (iak (2 * n) + t + 4)
  t := by
  it t; induction t with | zero => it h; om | succ t ih =>
   intro _; bc c1 : t = 0; ex by(sb c1; ex ⟨2336, by(om), fun n => zlt (agarwal_sharir_shor_lambda4_upper n) (zml _ (zpr
    zO by(rw [nc1]; om)))⟩); ex by(ob ⟨Cp, c4, hp⟩ := ih zO; let s := 2 * (t + 1) + 2; let c := s - 2; let K := 1 + (3 *
    c) ^ c * 2; rf ⟨Cp * K, nmp c4 zO, fun n => (dsli s n _).mpr fun w hw => ?_⟩; bc c3 : w = []; { sp [c3] }; let
    γ := Cp * 2 ^ nch (iak (2 * n) + t + 4) t; hv c5 := m9 (s := s) zO w hw c3 (γ := γ) fun seg hseg _ => by(hv h1 := x2
    hseg (Finset.Subset.refl _); rw [show s - 2 = 2 * t + 2 by om] at h1; hv hc : seg.toFinset.card ≤ n := by(simpa
    using zfcl (fsubu seg.toFinset)); hv c2 := nclc t (by
    have := iam (by om : 2 * seg.toFinset.card ≤ 2 * n); om : iak (2 * seg.toFinset.card) + t + 4 ≤ iak (2 * n) + t +
     4); ex zlt (zlt h1 (hp _)) by(rw [show γ * seg.toFinset.card = Cp * seg.toFinset.card * 2 ^ Nat.choose (invAck (2 *
     n) + t + 4) t by dsimp [γ]; rg]; ex zml _ (zpr zO c2))); hv d3 := iap (2 * n); hv c7 : muP s (iak (2 * n) - 1) ≤ 2
    ^ nch (iak (2 * n) + t + 4) (t + 1) := by(so [muP, show ¬ s ≤ 1 by om, show s ≠ 2 by om, show s ≠ 3 by om, show s %
    2 = 0 by om, ↓reduceIte, show (s - 2) / 2 = t + 1 by om, show invAck (2 * n) - 1 + 1 + (t + 1) + 3 = invAck (2 * n)
    + t + 4 by om]; ex Nat.sub_le _ _); hv c6 : nch (iak (2 * n) + t + 4) t + nch (iak (2 * n) + t + 4) (t + 1) = nch
    (iak (2 * n) + (t + 1) + 4) (t + 1) := by(hv c2 := ncs (iak (2 * n) + t + 4) t; so [nsa] at c2; rw [show invAck (2 *
    n) + (t + 1) + 4 = invAck (2 * n) + t + 4 + 1 by om]; ex c2.symm); rw [← c6, npa, show Cp * K * n * (2 ^ Nat.choose
    (invAck (2 * n) + t + 4) t * 2 ^ Nat.choose (invAck (2 * n) + t + 4) (t + 1)) = γ * (2 ^ Nat.choose (invAck (2 * n)
    + t + 4) (t + 1) * (K * n)) by dsimp [γ]; rg]; ex zlt c5 (zml _ (zmr _ c7)))
 rf ⟨d5, fun t => ?_⟩
 induction t with | zero => it h; om | succ t ih =>
  intro _; let s := 2 * (t + 1) + 3; let c := s - 2; let K := 1 + (3 * c) ^ c * 2; hv d1 : ∃ Cp : Nat, 1 ≤ Cp ∧ ∀ m :
   Nat, dsl (s - 2) m ≤ Cp * m * (iak (2 * m)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ (if t = 0 then 0 else nch (iak (2 * m) +
   t + 4) t) := by(bc c1 : t = 0; ex by(sb c1; ex ⟨22, by(om), fun m => by(rw [show s - 2 = 3 by dc]; simpa using (hsl3
   m).2)⟩); ex by(ob ⟨Cp, c4, hp⟩ := ih zO; ex ⟨Cp, c4, fun m => by(simpa [c1, show s - 2 = 2 * t + 3 by om] using hp
   m)⟩)); ob ⟨Cp, c4, hp⟩ := d1; let Cm := Cp * K * (3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2)); rf ⟨Cm, nmp (nmp c4 zO) (nmp
   (nmp zO (npp zO)) (npp zO)), fun n => (dsli s n _).mpr fun w hw => ?_⟩; bc c3 : w = []; { sp [c3] }; let γ := Cp *
   (iak (2 * n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ (if t = 0 then 0 else nch (iak (2 * n) + t + 4) t); hv c5 := m9
   (s := s) zO w hw c3 (γ := γ) fun seg hseg _ => by(hv h1 := x2 hseg (Finset.Subset.refl _); hv hc : seg.toFinset.card
   ≤ n := by(simpa using zfcl (fsubu seg.toFinset)); hv d4 := iam (by om : 2 * seg.toFinset.card ≤ 2 * n); hv d2 : 2 ^
   (if t = 0 then 0 else nch (iak (2 * seg.toFinset.card) + t + 4) t) ≤ 2 ^ (if t = 0 then 0 else nch (iak (2 * n) + t +
   4) t) := by(bc c1 : t = 0; { sp [c1] }; so [c1, ↓reduceIte]; ex zpr zO (nclc t zO)); ex zlt (zlt h1 (hp _)) by(rw
   [show γ * seg.toFinset.card = Cp * seg.toFinset.card * (invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ (if t = 0
   then 0 else Nat.choose (invAck (2 * n) + t + 4) t) by dsimp [γ]; rg]; ex zmm (zml _ (zpl d4 _)) d2)); hv d3 := iap (2
   * n); hv c7 : muP s (iak (2 * n) - 1) ≤ 3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2) * (iak (2 * n)) ^ (t + 2) * 2 ^ nch (iak
   (2 * n) + t + 4) (t + 1) := by(so [muP, show ¬ s ≤ 1 by om, show s ≠ 2 by om, show s ≠ 3 by om, show s % 2 ≠ 0 by om,
   ↓reduceIte, show (s - 2) / 2 = t + 1 by om, show invAck (2 * n) - 1 + 1 + (t + 1) + 3 = invAck (2 * n) + t + 4 by om,
   show invAck (2 * n) - 1 + 1 + (t + 1) + 1 = invAck (2 * n) + t + 2 by om]; hv hp := zpl
   (by nl : iak (2 * n) + t + 2 ≤ (t + 3) * iak (2 * n)) (t + 2); rw [nmpw] at hp; rw [show 3 * 2 ^ (t + 1) * (t + 3) ^
   (t + 2) * (invAck (2 * n)) ^ (t + 2) * 2 ^ Nat.choose (invAck (2 * n) + t + 4) (t + 1) = 3 * 2 ^ (t + 1) * ((t + 3) ^
   (t + 2) * (invAck (2 * n)) ^ (t + 2)) * 2 ^ Nat.choose (invAck (2 * n) + t + 4) (t + 1) by rg]; ex zmr _ (zml _ hp));
   hv c9 : (t + 1) * (t + 2) / 2 + (t + 2) = (t + 2) * (t + 3) / 2 := by(rw [show (t + 2) * (t + 3) = (t + 1) * (t + 2)
   + 2 * (t + 2) by rg, Nat.add_mul_div_left _ _ zO]); hv c8 : (if t = 0 then 0 else nch (iak (2 * n) + t + 4) t) + nch
   (iak (2 * n) + t + 4) (t + 1) ≤ nch (iak (2 * n) + (t + 1) + 4) (t + 1) := by(bc c1 : t = 0; ex by(sb c1;
   so [↓reduceIte, Nat.zero_add]; ex nclc 1 zO); ex by(so [c1, ↓reduceIte]; hv c2 := ncs (iak (2 * n) + t + 4) t;
   so [nsa] at c2; rw [show invAck (2 * n) + (t + 1) + 4 = invAck (2 * n) + t + 4 + 1 by om]; ex c2.symm.le));
   hv d0 := zlt c5 (zml _ (zmr _ c7)); rw [show γ * (3 * 2 ^ (t + 1) * (t + 3) ^ (t + 2) * (invAck (2 * n)) ^ (t + 2) *
   2 ^ Nat.choose (invAck (2 * n) + t + 4) (t + 1) * (K * n)) = Cm * n * ((invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) *
   (invAck (2 * n)) ^ (t + 2)) * (2 ^ (if t = 0 then 0 else Nat.choose (invAck (2 * n) + t + 4) t) * 2 ^ Nat.choose
   (invAck (2 * n) + t + 4) (t + 1)) by dsimp [γ, Cm]; rg, ← npa, c9, ← npa] at d0; ex zlt d0 (zml _ (zpr zO c8))
private theorem q3 {n k : Nat} {c1 : List (List (Fin n))} (c2 : Fin c1.length → Fin n → Bool) (hk : 1 ≤ k) {p1 p2 : Fin
 c1.length × Fin n} (c5 : p1 ≠ p2) (c4 : (aw p1 p2 (k + 2)).Sublist ((lfr c1.length).flatMap fun q => (c1[q.val].filter
 fun x => c2 q x).map (q, ·))) : p1.1 = p2.1 ∧ p1.2 ≠ p2.2 ∧ (aw p1.2 p2.2 (k + 2)).Sublist (c1[p1.1.val].filter fun
 x => c2 p1.1 x) := by
 hv c3 : ∀ (u : Fin c1.length × Fin n) (q : Fin c1.length), u ∈ (c1[q.val].filter fun x => c2 q x).map (q, ·) → q =
  u.1 := fun _ _ h => by(rc lM1 h with ⟨_, _, he⟩; ex (pmi he).1); ob ⟨h1, h2⟩ := unique_slice_altWord_sublist
  (m := c1.length) (H := fun q => (c1[q.val].filter fun x => c2 q x).map (q, ·)) (by om : 3 ≤ k + 2) (c3 p1) (c3 p2) c4;
  hv hm := List.Sublist.map Prod.snd h2
 hv ha : ∀ (r : Nat) (x y : Fin c1.length × Fin n), (aw x y r).map Prod.snd = aw x.2 y.2 r := fun r => by
  induction r with | zero => intros; rfl | succ r ih => it x y; sp [altWord, ih]
 rw [ha, lmm, show (Prod.snd ∘ fun x : Fin n => (p1.1, x)) = id from funext fun _ => rfl, List.map_id] at hm; ex ⟨h1,
  fun he => c5 (Prod.ext h1 he), hm⟩
private theorem b9 {n : Nat} {w : List (Fin n)} (hw : IsDSSeq 5 w) {segs : List (List (Fin n))} (hfl : segs.flatten = w)
 (tHat : BTree) (hlc : tHat.leafCount = segs.length) (col : Fin segs.length → Fin n → Fin 5) (hgd : ∀ (q : Fin
 segs.length) (x : Fin n), col q x = ⟨4, by(dc)⟩ → some q.val ≠ fIo x (segs.map List.dedup) ∧ some q.val ≠ lIo x
 (segs.map List.dedup) ∧ q.val ∉ tdf x tHat (segs.map List.dedup) ∧ q.val ∉ thf x tHat (segs.map List.dedup)) : (cma
 ((lfr segs.length).flatMap fun q => segs[q.val].filter fun x => decide (col q x = ⟨4, by(dc)⟩))).length ≤ 2 * (segs.map
 List.dedup).flatten.length := by
 let hatB := segs.map List.dedup; hv hhl : hatB.length = segs.length := llm _; hv hhm : ∀ (q : Fin segs.length) (x : Fin
  n), x ∈ hatB[q.val]'(hhl.symm ▸ q.isLt) ↔ x ∈ segs[q.val] := fun q x => by(dsimp [hatB]; rw [lgm, lmdd]); let
  t4 := (lfr segs.length).flatMap fun q => (segs[q.val].filter fun x => decide (col q x = ⟨4, by(dc)⟩)).map (q, ·);
  hv hm4 : t4.map Prod.snd = (lfr segs.length).flatMap fun q => segs[q.val].filter fun x => decide (col q x = ⟨4,
  by(dc)⟩) := by(dsimp [t4]; rw [lmF]; congr 1; funext q; rw [lmm]; ex List.map_id'' (fun _ => rfl) _)
 hv ha2 : iaf 2 t4 := fun p1 p2 hne hsub => by
  ob ⟨_, hab, hms⟩ := q3 (fun q x => decide (col q x = ⟨4, by(dc)⟩)) (by om : 1 ≤ 2) hne hsub; let q := p1.1; let
   a := p1.2; let b := p2.2; hv hgp : ∀ x, x ∈ segs[q.val].filter (fun y => decide (col q y = ⟨4, by(dc)⟩)) → x ∈
   hatB[q.val]'(hhl.symm ▸ q.isLt) ∧ x ∈ (hatB.take q.val).flatten ∧ x ∈ (hatB.drop (q.val + 1)).flatten ∧ q.val ∉ tdf x
   tHat hatB ∧ q.val ∉ thf x tHat hatB := fun x hx => by(rc liF1 hx with ⟨hs, hc⟩; hv xh := (hhm q x).mpr hs; ob ⟨nf,
   nl, nd, nh⟩ := hgd q x (odet hc); ex ⟨xh, by(bn h; ex nf ((x0 x hatB q.val).mpr ⟨hhl.symm ▸ q.isLt, xh, h⟩).symm),
   by(bn h; ex nl ((x1 x hatB q.val).mpr ⟨hhl.symm ▸ q.isLt, xh, h⟩).symm), nd, nh⟩); ob ⟨ah, ap, as, da, ha⟩ := hgp a
   (hms.subset (by sp [altWord] : a ∈ aw a b 4)); ob ⟨bh, bp, bs, db, hb⟩ := hgp b (hms.subset
   (by sp [altWord] : b ∈ aw a b 4)); hv hne4 := btree_lemma43_nested hab tHat hatB q.val (hhl.symm ▸ q.isLt) (hhl.trans
   hlc.symm) ah bh ap as bp bs da ha db hb
  hv hdf : ∀ L : List (List (Fin n)), (L.map List.dedup).flatten.Sublist L.flatten := fun L => by
   induction L with | nil => ex List.Sublist.slnil | cons b bs ih => ex (ldds b).append ih
  hv hns : AreNested a b (segs.take q.val).flatten (segs.drop (q.val + 1)).flatten := hne4.mono by(dsimp [hatB]; rw [←
   lmt]; ex hdf (segs.take q.val)) by(dsimp [hatB]; rw [← lmd]; ex hdf (segs.drop (q.val + 1))); hv hsw : w = (segs.take
   q.val).flatten ++ segs[q.val] ++ (segs.drop (q.val + 1)).flatten := by(hv h4 := cAg lfl (show segs = segs.take q.val
   ++ (segs[q.val] :: segs.drop (q.val + 1)) by rw [← ldgc q.isLt]; ex (ltd q.val segs).symm); so [lfa, lfc] at h4;
   ex hfl.symm.trans by(simpa [laa] using h4)); hv hm4s := hms.trans lFis;
   hv hm3s := (by simpa using asa a b 3 1 : (aw a b 3).Sublist (aw a b 4)).trans hm4s; rc hns with ⟨hp, hs⟩ | ⟨hp, hs⟩;
   ex by(ex hw.2 a b hab by(rw [hsw]; simpa [altWord, a, b, q] using (hp.append hm3s).append hs)); ex by(ex hw.2 b a
   hab.symm by(rw [hsw]; simpa [altWord, a, b, q] using ((lcc b (List.nil_sublist [a])).trans hp |>.append hm4s).append
   hs))
 let F4 : Finset (Fin segs.length × Fin n) := (cma t4).toFinset; hv hF4 : F4.card ≤ hatB.flatten.length := by(hv hnd :
  hatB.flatten.length = ∑ q : Fin segs.length, (hatB[q.val]'(hhl.symm ▸ q.isLt)).length := by(rw [llfl, show hatB.map
  List.length = (List.finRange segs.length).map fun q => (hatB[q.val]'(hhl.symm ▸ q.isLt)).length from leg by(sp [hhl])
  fun _ _ _ => by(simp)]; hv htf : (lfr segs.length).toFinset = fsu := by(ext q; simp); rw [← htf, List.sum_toFinset _
  (lnfr _)]); hv hsu : F4 ⊆ (fsu : Finset (Fin segs.length)).biUnion fun q => (hatB[q.val]'(hhl.symm ▸
  q.isLt)).toFinset.map ⟨fun x => (q, x), fun _ _ h => (pmi h).2⟩ := fun p hp => by(rc lF1 ((casl t4).subset
  (List.mem_toFinset.mp hp)) with ⟨q', _, hq'⟩; rc lM1 hq' with ⟨y, hy, he⟩; rc p with ⟨p1, p2⟩; rc pmi he with ⟨rfl,
  rfl⟩; ex fb2 ⟨q', fmu _, Finset.mem_map.mpr ⟨y, lt2 ((hhm q' y).mpr (liF1 hy).1), rfl⟩⟩); ex zlt (zlt (zfcl hsu) fcbl)
  (by rw [hnd]; ex zfsl fun q _ => by(rw [fcm]; ex List.toFinset_card_le _))); hv hd2 := x2 (cads ha2)
  (Finset.Subset.refl F4); rw [dsLambda_two_eq] at hd2; dsimp [hatB] at hF4 ⊢; hv hca := o2 Prod.snd t4; rw [hm4]
  at hca; ex zlt hca by(split_ifs at hd2 <;> om)
/-- Pettie (2015) Theorem 7.9 (`doi:10.1145/2794075`): exact order-5 upper bound `λ_5(n) = O(n α(n) 2^{α(n)})`. -/
theorem pettie15_thm7_9_lambda5_upper : ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, dsLambda 5 n ≤ C * n * invAck (2 * n) * 2 ^ invAck
 (2 * n) := by
 let C : Nat := (dsl 5 5 + 1) * 20000000; rf ⟨C, nmp zO zO, fun n => (dsli 5 n _).mpr fun w hw => ?_⟩; bc d3 : w = [];
 { sp [d3] }
 hv h9 : 1 ≤ n := by cases w with | nil => ex absurd rfl d3 | cons x _ => ex Nat.pos_of_ne_zero (Fin.pos x).ne'
 ob ⟨d2, d8, d1, e0⟩ := greedyAltSegments_spec_and_bound (s := 5) zO hw.2 (fsubu _) d3; so [fcu, fcf] at e0; let
  c1 := greedyAltSegments 3 w; change c1 ≠ [] at d2; change c1.flatten = w at d8; change ∀ seg ∈ c1, seg ≠ [] ∧ iaf 3
  seg at d1; change c1.length ≤ 2 * n - 1 at e0; let c2 := c1.map List.dedup; hv e5 : c2.length = c1.length := llm _;
  hv d4 : c2 ≠ [] := fun h => d2 (List.map_eq_nil_iff.mp h); hv e4 : indb c2 := fun b hb => by(rc lM1 hb with ⟨_, _,
  rfl⟩; ex List.nodup_dedup _); hv j5 : iaf 5 c2.flatten := hw.2.sublist (d8 ▸ map_dedup_flatten_sublist c1); let
  i := iak (2 * n) - 1; hv j4 : 1 ≤ iak (2 * n) := iap (2 * n); hv c7 : c2.length ≤ (ackP i 2) ^ 3 := zlt (zlt (zlt (e5
  ▸ e0) (Nat.sub_le _ 1)) (laia (2 * n))) ((Nat.pow_one _).symm.trans_le (zpr (nll zD (ag2 i 2)) (by dc : 1 ≤ 3))); let
  c3 := akT 3 i 2 c2.length; hv j3 : c3.leafCount = c2.length := f0 zO i 2 c2.length (zlp d4) c7; ob ⟨d6,
  e8⟩ := (pettie_lemma7_8_tight_order5_blocked i 2 c2 fsu d4 e4 (fsubu _) c7).2 j5; so [fcu, fcf] at d6 e8; hv c8 : n +
  (3 * (2 + 1)) ^ 3 * (c2.length - 1) ≤ 1459 * n := by(rw [e5]; om); hv e1 : tfe c3 fsu c2 ≤ nu2P i * (1459 * n) := zlt
  d6 (zml _ c8); hv d5 : c2.flatten.length ≤ mu5Tight i * (1459 * n) := zlt e8 (zml _ c8)
 let c4 : Fin c1.length → Fin n → Fin 5 := fun q x =>
  let f := fIo x c2; let l := lIo x c2
  if some q.val = f ∧ some q.val = l then ⟨0, by(dc)⟩ else if some q.val = f then ⟨1, by(dc)⟩
  else if some q.val = l then ⟨2, by(dc)⟩
  else if q.val ∈ tdf x c3 c2 ∨ q.val ∈ thf x c3 c2 then ⟨3, by(dc)⟩ else ⟨4, by(dc)⟩
 let L : List (Fin n × Fin 5) := (lfr c1.length).flatMap fun q => c1[q.val].map fun x => (x, c4 q x); hv f2 : L.map
  Prod.fst = w := by(rw [← d8]; dsimp [L]; rw [lmF]; hv h1 : (lfr c1.length).flatMap (fun q => (c1[q.val].map fun
  x => (x, c4 q x)).map Prod.fst) = (lfr c1.length).flatMap fun q => c1[q.val] := by(congr 1; funext q; rw [lmm];
  ex List.map_id'' (fun _ => rfl) _); rw [h1, List.flatMap_def, mgfr]); hv e6 := twoSparse_shuffle_length_le L (f2.symm
  ▸ hw); rw [show L.length = w.length by simpa using cAg List.length f2] at e6; let st (c : Fin 5) : List (Fin
  n) := (L.filter (fun p => decide (p.2 = c))).map Prod.fst
 hv d0 : ∀ c : Fin 5, st c = (lfr c1.length).flatMap fun q => c1[q.val].filter fun x => decide (c4 q x = c) := fun
  c => by
  dsimp [st, L]; rw [lfiF, lmF]; congr 1; funext q
  induction c1[q.val] with | nil => rfl | cons x xs ih => so [lmc, lFic]; bc h : c4 q x = c <;> sp [h, ih]
 hv c9 : ∀ (c : Fin 5) (idx : Fin n → Option Nat), (∀ q x, x ∈ c1[q.val] → c4 q x = c → some q.val = idx x) → (cma (st
  c)).length ≤ 22 * n * iak (2 * n) := fun c idx hidx => by(rf (hsl3 n).1 _ (cads fun a b hab hsub => ?_); rw [d0 c]
  at hsub; hv c6 : ∀ (q : Fin c1.length) x, x ∈ c1[q.val].filter (fun y => decide (c4 q y = c)) → some q.val = idx
  x := fun q x hx => by(rc liF1 hx with ⟨h1, h2⟩; ex hidx q x h1 (odet h2)); rc lF1 (hsub.subset
  (by sp [altWord] : a ∈ aw a b 5)) with ⟨qa, _, h8⟩; rc lF1 (hsub.subset (by sp [altWord] : b ∈ aw a b 5)) with ⟨qb, _,
  h7⟩; hv g2 := unique_slice_altWord_sublist (m := c1.length) (by om : 3 ≤ 3 + 2) (H := fun q => c1[q.val].filter fun
  y => decide (c4 q y = c)) (u := a) (v := b) (q_u := qa) (q_v := qb) (fun q hq => Fin.ext (osi ((c6 q a hq).trans (c6
  qa a h8).symm))) (fun q hq => Fin.ext (osi ((c6 q b hq).trans (c6 qb b h7).symm))) hsub; ex (d1 c1[qa.val] (zgm
  qa.isLt)).2 a b hab (g2.2.trans lFis))
 hv k2 : (cma (st ⟨0, by(dc)⟩)).length ≤ 22 * n * iak (2 * n) := c9 ⟨0, by(dc)⟩ (fun x => fIo x c2) fun q x _ hc => by
  dsimp [c4] at hc; split_ifs at hc with h1; { ex h1.1 }; all_goals ex absurd (cAg Fin.val hc) zD
 hv k1 : (cma (st ⟨1, by(dc)⟩)).length ≤ 22 * n * iak (2 * n) := c9 ⟨1, by(dc)⟩ (fun x => fIo x c2) fun q x _ hc => by
  dsimp [c4] at hc; split_ifs at hc with h1 h2; { ex absurd (cAg Fin.val hc) zD }; { ex h2 };
   all_goals ex absurd (cAg Fin.val hc) zD
 hv j9 : (cma (st ⟨2, by(dc)⟩)).length ≤ 22 * n * iak (2 * n) := c9 ⟨2, by(dc)⟩ (fun x => lIo x c2) fun q x _ hc => by
  dsimp [c4] at hc; split_ifs at hc with h1 h2 h3; { ex absurd (cAg Fin.val hc) zD }; { ex absurd (cAg Fin.val hc) zD };
   { ex h3 }; all_goals ex absurd (cAg Fin.val hc) zD
 hv j8 : (cma (st ⟨3, by(dc)⟩)).length ≤ 6200000 * n * iak (2 * n) * 2 ^ iak (2 * n) := by(let t3 := (lfr
  c1.length).flatMap fun q => (c1[q.val].filter fun x => decide (c4 q x = ⟨3, by(dc)⟩)).map (q, ·); hv j2 : t3.map
  Prod.snd = st ⟨3, by(dc)⟩ := by(rw [d0]; dsimp [t3]; rw [lmF]; congr 1; funext q; rw [lmm]; ex List.map_id'' (fun
  _ => rfl) _); hv n0 : iaf 3 t3 := fun p1 p2 d3 hsub => by(ob ⟨_, hab, j0⟩ := q3 (fun q x => decide (c4 q x = ⟨3,
  by(dc)⟩)) zO d3 hsub; ex (d1 c1[p1.1.val] (zgm p1.1.isLt)).2 p1.2 p2.2 hab (j0.trans lFis)); let F3 : Finset (Fin
  c1.length × Fin n) := (cma t3).toFinset; hv n2 : F3.card ≤ tfe c3 fsu c2 := by(let g1 : Fin c1.length × Fin n ↪ Fin n
  × Nat := ⟨fun p => (p.2, p.1.val), fun _ _ h => Prod.ext (Fin.ext (pmi h).2) (pmi h).1⟩; hv h0 : F3.map g1 ⊆ (fsu :
  Finset (Fin n)).biUnion fun a => (tdf a c3 c2 ++ thf a c3 c2).toFinset.map ⟨fun k => (a, k), fun _ _ h => (pmi
  h).2⟩ := fun p hp => by(rc Finset.mem_map.mp hp with ⟨⟨q, x⟩, h6, rfl⟩; rc lF1 ((casl t3).subset (List.mem_toFinset.mp
  h6)) with ⟨q', _, hq'⟩; rc lM1 hq' with ⟨y, hy, he⟩; rc pmi he with ⟨rfl, rfl⟩; hv c5 : c4 q' y = ⟨3, by(dc)⟩ := odet
  (liF1 hy).2; hv j6 : q'.val ∈ tdf y c3 c2 ∨ q'.val ∈ thf y c3 c2 := by(dsimp [c4] at c5; split_ifs
  at c5 with h1 h2 h3 h4; ex absurd (cAg Fin.val c5) zD; ex absurd (cAg Fin.val c5) zD; ex absurd (cAg Fin.val c5) zD;
  ex h4; ex absurd (cAg Fin.val c5) zD); ex fb2 ⟨y, fmu _, Finset.mem_map.mpr ⟨q'.val, lt2 (la2 j6), rfl⟩⟩); rw [← fcm
  g1]; ex zlt (zlt (zfcl h0) fcbl) (by
  rw [show totalFeathers c3 Finset.univ c2 = ∑ a : Fin n, ((treeDoveFeathers a c3 c2).length + (treeHawkFeathers a c3
   c2).length) by rw [fsa]; rfl]; ex zfsl fun a _ => by(rw [fcm, ← lla]; ex List.toFinset_card_le _))); hv d7 : 2 *
  F3.card ≤ ackP (i + 2) 2 := by(hv h2048 : 1459 * 64 * 2 ^ i ≤ 2 ^ (i + 17) := by(rw [npa, nmc (2 ^ i)]; ex zmr _ zD);
  hv n1 : 2 * F3.card ≤ 1459 * nu2P i * (2 * n) := by(have : 2 * (nu2P i * (1459 * n)) = 1459 * nu2P i * (2 *
  n) := by(rg); om); ex zlt n1 (zlt (zmm (zml _ (r2 i)) (laia (2 * n))) (zlt (zmr _ by(ln)) (a7 i)))); hv e3 : iak (2 *
  F3.card) ≤ 3 * iak (2 * n) := by(have := (ials (2 * F3.card) (i + 2)).mpr d7; om); hv e2 : nu2P i ≤ 32 * 2 ^ iak (2 *
  n) := by(have := r2 i; have : 2 ^ iak (2 * n) = 2 * 2 ^ i := by(rw [show invAck (2 * n) = i + 1 by om, nps]; rg); om);
  hv f1 : (cma (st ⟨3, by(dc)⟩)).length ≤ 22 * ((32 * 2 ^ iak (2 * n)) * (1459 * n)) * (3 * iak (2 * n)) := zlt by(rw [←
  j2]; ex o2 Prod.snd t3) (zlt (zlt (x2 (cads n0) (Finset.Subset.refl F3)) (hsl3 F3.card).2) (zmm (zml 22 (zlt (zlt n2
  e1) (zmr _ e2))) e3)); rw [show 22 * (32 * 2 ^ invAck (2 * n) * (1459 * n)) * (3 * invAck (2 * n)) = 3081408 * n *
  invAck (2 * n) * 2 ^ invAck (2 * n) by rg] at f1; ex zlt f1 (zmr _ (zmr _ (zmr _ zO))))
 hv j7 : (cma (st ⟨4, by(dc)⟩)).length ≤ 1000000 * n * iak (2 * n) * 2 ^ iak (2 * n) := by
  hv h2 : (cma (st ⟨4, by(dc)⟩)).length ≤ 2 * c2.flatten.length := by
   rw [d0]; ex b9 hw d8 c3 (j3.trans e5) c4 fun q x hc => by
    dsimp [c4] at hc; split_ifs at hc with h1 h2 h3 h4; all_goals try ex absurd (cAg Fin.val hc) zD
    ex ⟨h2, h3, fun h => h4 (Oil h), fun h => h4 (Oir h)⟩
  hv j1 : mu5Tight i = 256 * iak (2 * n) * 2 ^ iak (2 * n) := by(unfold mu5Tight; rw [show i + 1 = invAck (2 * n) by om,
   show i + 9 = invAck (2 * n) + 8 by om, npa]; rg); hv e9 := zlt h2 (zml 2 d5); rw [show 2 * (mu5Tight i * (1459 * n))
   = 747008 * n * invAck (2 * n) * 2 ^ invAck (2 * n) by rw [j1]; rg] at e9; ex zlt e9 (zmr _ (zmr _ (zmr _ zO)))
 hv h5 : (∑ c : Fin 5, (cma (st c)).length) = (cma (st ⟨0, by(dc)⟩)).length + (cma (st ⟨1, by(dc)⟩)).length + (cma (st
  ⟨2, by(dc)⟩)).length + (cma (st ⟨3, by(dc)⟩)).length + (cma (st ⟨4, by(dc)⟩)).length := by(rw [show (Finset.univ :
  Finset (Fin 5)) = {⟨0, by(dc)⟩, ⟨1, by(dc)⟩, ⟨2, by(dc)⟩, ⟨3, by(dc)⟩, ⟨4, by(dc)⟩} by dc]; sp [Finset.sum_insert];
  om); hv e7 : 1 ≤ 2 ^ iak (2 * n) := zop _ 2 zO; hv d9 : 1 + ∑ c : Fin 5, (cma (st c)).length ≤ 20000000 * n * iak (2 *
  n) * 2 ^ iak (2 * n) := by(rw [h5]; hv h1 : 1 ≤ n * iak (2 * n) * 2 ^ iak (2 * n) := nmp (nmp h9 j4) e7; hv h2 : 22 *
  n * iak (2 * n) ≤ 22 * n * iak (2 * n) * 2 ^ iak (2 * n) := zrm _ e7; lo [h1, h2, k2, k1, j9, j8, j7]); rw [show C * n
  * invAck (2 * n) * 2 ^ invAck (2 * n) = (20000000 * n * invAck (2 * n) * 2 ^ invAck (2 * n)) * (dsLambda 5 5 +
  1) by dsimp [C]; rg]; ex zlt e6 (zmr _ d9)
private theorem r3 (k v : Nat) : (lrp k v).sum = k * v := by
 induction k with | zero => simp | succ k ih => sp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
private theorem r5 {α β : Type*} [DecidableEq β] (L : List α) (f : α → List β) (x : β) : (L.flatMap f).count x = (L.map
 fun a => (f a).count x).sum := by
 induction L with | nil => simp | cons _ _ ih => sp [lcp, ih]
private theorem m8 {α : Type*} {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l → ([a, b] : List α).Sublist l ∨
 ([b, a] : List α).Sublist l
 | [], ha, _ => by(simp at ha)
 | x :: xs, ha, hb => by(rc lc1 ha with rfl | ha' <;> rc lc1 hb with h | hb'; ex absurd h.symm hab; ex Oil (lcc a
   (zss.mpr hb')); ex by(sb h; ex Oir (lcc b (zss.mpr ha'))); ex (m8 hab ha' hb').elim (fun h => Oil (List.Sublist.cons
   x h)) (fun h => Oir (List.Sublist.cons x h)))
private theorem r9 (n : Nat) (q : Fin n) : lfr n = (lfr n).take q.val ++ q :: (lfr n).drop (q.val + 1) := by(hv h : (lfr
 n).drop q.val = q :: (lfr n).drop (q.val + 1) := by(rw [ldgc zP]; simp); rw [← h]; ex (ltd q.val _).symm)
private def v3 {α : Type*} [DecidableEq α] : List α → List α → List α
 | _, [] => [] | seen, x :: xs => if x ∈ seen then v3 seen xs else x :: v3 (x :: seen) xs
/-- Distinct elements of `L` listed in the exact order of their first appearance in `L`. -/
def firstAppearOrder {α : Type*} [DecidableEq α] (L : List α) : List α := v3 [] L
local notation "fao" => firstAppearOrder
private theorem f7 {α : Type*} [DecidableEq α] : ∀ (L c1 : List α), (v3 c1 L).Nodup ∧ (∀ x, x ∈ v3 c1 L ↔ x ∈ L ∧ x ∉
 c1)
 | [], _ => ⟨List.nodup_nil, fun _ => by(sp [v3])⟩
 | x :: xs, c1 => by(so [v3]; bc hx : x ∈ c1; ex by(so [hx, ↓reduceIte]; ob ⟨c2, hm⟩ := f7 xs c1; ex ⟨c2, fun y => by(rw
   [hm]; ex ⟨fun ⟨h1, h2⟩ => ⟨lm1 x h1, h2⟩, fun ⟨h1, h2⟩ => (lc1 h1).elim (fun h => absurd hx (h ▸ h2)) (⟨·, h2⟩)⟩)⟩);
   ex by(so [hx, ↓reduceIte]; ob ⟨c2, hm⟩ := f7 xs (x :: c1); rf ⟨List.nodup_cons.mpr ⟨fun h => ((hm x).mp h).2 lm0,
   c2⟩, fun y => ?_⟩; rw [List.mem_cons, hm]; cn; ex by(rintro (rfl | ⟨h1, h2⟩); { ex ⟨lm0, hx⟩ };
   { ex ⟨lm1 x h1, fun hs => h2 (lm1 x hs)⟩ }); ex by(rintro ⟨h1, h2⟩; rc lc1 h1 with rfl | h1'; { ex Oil rfl };
   ex by(bc c3 : y = x; { ex Oil c3 }; { ex Oir ⟨h1', fun hs => (lc1 hs).elim c3 h2⟩ }))))
private theorem s7 {α : Type*} [DecidableEq α] (L : List α) : (fao L).Nodup ∧ ∀ x, x ∈ fao L ↔ x ∈ L :=
 let h := f7 L []; ⟨h.1, fun x => by(simpa [firstAppearOrder] using h.2 x)⟩
private theorem u3 {α : Type*} [DecidableEq α] {a b : α} (c5 : a ≠ b) : ∀ (L c1 : List α), [a, b].Sublist (v3 c1 L) → ∃
 u v : List α, L = u ++ a :: v ∧ b ∉ u
 | [], _, hs => by(sp [v3] at hs)
 | x :: xs, c1, hs => by
  so [v3] at hs; bc hx : x ∈ c1; ex by(so [hx, ↓reduceIte] at hs; hv c2 : x ≠ b := fun h => ((f7 xs c1).2 b).mp
   (hs.subset zP) |>.2 (h ▸ hx); ob ⟨u, v, he, c3⟩ := u3 c5 xs c1 hs; ex ⟨x :: u, v, by(sp [he]), fun hm => (lc1
   hm).elim c2.symm c3⟩)
  · so [hx, ↓reduceIte] at hs; bc c4 : x = a; ex by(sb c4; ex ⟨[], xs, rfl, by(simp)⟩)
    · hv hs' : [a, b].Sublist (v3 (x :: c1) xs) := by cases hs with
      | cons _ h' => ex h'
      | cons_cons _ _ => ex absurd rfl c4
      hv c2 : x ≠ b := fun h => ((f7 xs (x :: c1)).2 b).mp (hs'.subset zP) |>.2 (h ▸ lm0); ob ⟨u, v, he, c3⟩ := u3 c5 xs
       (x :: c1) hs'; ex ⟨x :: u, v, by(sp [he]), fun hm => (lc1 hm).elim c2.symm c3⟩
private theorem v1 {α : Type*} {x y : α} {L : List α} (c1 : ¬ ([x, y] : List α).Sublist L) {u v : α} {k : Nat} (c2 : u =
 x ∧ v = y ∨ u = y ∧ v = x) (hs : (aw u v k).Sublist L) : k ≤ 2 ∧ (k = 2 → u = y ∧ v = x) := by(hv c3 : k ≤ 2 := by(bn
 hg; hv h3 : (aw u v 3).Sublist L := by(rw [show k = 3 + (k - 3) by om] at hs; ex (asa u v 3 (k - 3)).trans hs); rc c2
 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex c1 ((by sp [altWord] : ([u, v] : List α).Sublist (aw u v 3)).trans h3); ex c1 ((lcs u
 [v, u]).trans by(simpa [altWord] using h3))); rf ⟨c3, fun hk => ?_⟩; sb hk; rc c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩;
 ex absurd by(simpa [altWord] using hs) c1; ex ⟨rfl, rfl⟩)
private theorem o5 {α : Type*} {A B C : List α} {u v : α} {n : Nat} (hs : (aw u v n).Sublist (A ++ B ++ C)) : ∃ p m q :
 Nat, p + m + q = n ∧ (aw u v p).Sublist A ∧ (aw (if p % 2 = 0 then u else v) (if p % 2 = 0 then v else u) m).Sublist B
 ∧ (aw (if (p + m) % 2 = 0 then u else v) (if (p + m) % 2 = 0 then v else u) q).Sublist C := by
 rc ls1 hs with ⟨w12, w3, h123, h12, h3⟩; rc ls1 h12 with ⟨w1, w2, hw12, h1, h2⟩; let p := w1.length; let
  m := w2.length; let q := w3.length; hv hl : p + m + q = n := by(have := cAg lln h123; rw [hw12, lla, lla,
  altWord_length] at this; om)
 hv hsp : ∀ (x y : α) (k1 k2 : Nat), aw x y (k1 + k2) = aw x y k1 ++ aw (if k1 % 2 = 0 then x else y) (if k1 % 2 = 0
  then y else x) k2 := fun x y k1 k2 => by
  induction k1 generalizing x y with | zero => sp [altWord] | succ k1 ih =>
   rw [Nat.succ_add, altWord, altWord, ih y x, lca]; bc hp : k1 % 2 = 0 <;> sp [hp, show (k1 + 1) % 2 = 0 ↔ k1 % 2 ≠
    0 by om]
 hv he12 : aw u v n = aw u v (p + m) ++ aw (if (p + m) % 2 = 0 then u else v) (if (p + m) % 2 = 0 then v else u)
  q := by(rw [← hl]; ex hsp u v (p + m) q); rw [hw12] at h123; have ⟨ha12, ha3⟩ := List.append_inj (h123.symm.trans
  he12) by(sp [p, m]); have ⟨ha1, ha2⟩ := List.append_inj (ha12.trans (hsp u v p m)) by(sp [p]); ex ⟨p, m, q, hl, ha1 ▸
  h1, ha2 ▸ h2, ha3 ▸ h3⟩
/-- Alternation-free splicing lemma for Nivasch (2010) Lemma 7.3 (even `s ≥ 4`) and Pettie (2015) Lemma 6.1 (`s = 5`).
-/
theorem splice_no_altWord {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {pref M suff : List α} (hpref : ¬ ([a,
 b] : List α).Sublist pref) (hsuff : ¬ ([b, a] : List α).Sublist suff) : (∀ (r : Nat), 2 ≤ r → r % 2 = 0 → (∀ u v, M = u
 ++ a :: v → b ∉ u → ¬ (altWord a b r).Sublist M) → (∃ u v, M = u ++ a :: v ∧ b ∉ u) → ¬ (altWord a b (r + 2)).Sublist
 (pref ++ M ++ suff) ∧ ¬ (altWord b a (r + 2)).Sublist (pref ++ M ++ suff)) ∧ ((∃ u v, M = u ++ a :: v ∧ b ∉ u) → ¬
 (altWord a b 6).Sublist M → ((a ∉ pref ∧ b ∉ pref) ∨ (a ∉ suff ∧ b ∉ suff)) → ¬ (altWord a b 7).Sublist (pref ++ M ++
 suff) ∧ ¬ (altWord b a 7).Sublist (pref ++ M ++ suff)) ∧ (¬ (altWord a b 3).Sublist M → ¬ (altWord b a 3).Sublist M → ¬
 (altWord a b 7).Sublist (pref ++ M ++ suff) ∧ ¬ (altWord b a 7).Sublist (pref ++ M ++ suff)) := by
 hv hba : (∃ u v, M = u ++ a :: v ∧ b ∉ u) → ∀ k, (aw b a k).Sublist M → (aw a b (k + 1)).Sublist M := by
   rintro ⟨u, v, hM, hbu⟩ k hs; cases k with
   | zero => ex by(rw [hM]; ex zss.mpr (zmar u lm0))
   | succ k' =>
     rw [hM] at hs ⊢; rc ls1 hs with ⟨w1, _, hw, hw1, hw2⟩; cases w1 with
     | nil => ex by(so [lna] at hw; rw [← hw] at hw2; ex (by
       cases hw2 with | cons _ h' => ex lcc a h' | cons_cons _ _ => ex absurd rfl hab : (a :: aw b a (k' + 1)).Sublist
        (a :: v)).trans (zsar u (a :: v)))
     | cons z _ => ex absurd (hw1.subset ((by simpa [altWord] using cAg List.head? hw : b = z) ▸ lm0)) hbu
 hv hfl : ∀ {u v : α} (k : Nat), (u = a ∧ v = b ∨ u = b ∧ v = a) → ((if k % 2 = 0 then u else v) = a ∧ (if k % 2 = 0
  then v else u) = b ∨ (if k % 2 = 0 then u else v) = b ∧ (if k % 2 = 0 then v else u) = a) := fun k huv => by(si <;>
  rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp); hv hml : ∀ {k m : Nat} {x' y' : α}, ¬ (aw x' y' k).Sublist M → (aw x'
  y' m).Sublist M → m + 1 ≤ k := fun {k m _ _} hno hs => by(bn hg; rw [show m = k + (m - k) by om] at hs; ex hno ((asa _
  _ k (m - k)).trans hs)); hv hpair : ∀ {n : Nat}, (∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → ¬ (aw u v n).Sublist (pref
  ++ M ++ suff)) → ¬ (aw a b n).Sublist (pref ++ M ++ suff) ∧ ¬ (aw b a n).Sublist (pref ++ M ++ suff) := fun h => ⟨h a
  b (Oil ⟨rfl, rfl⟩), h b a (Oir ⟨rfl, rfl⟩)⟩; rf ⟨fun r hr hrev hnoM hpreM => hpair fun u v huv hsub => ?_, fun hpreM
  hno6 hor => hpair fun u v huv hs => ?_, fun h3a h3b => hpair fun u v huv hs => ?_⟩; ex by(hv hno_ab : ¬ (aw a b
  r).Sublist M := let ⟨u0, v0, hM, hbu⟩ := hpreM; hnoM u0 v0 hM hbu; hv hno_ba : ¬ (aw b a (r - 1)).Sublist M := fun
  h => hno_ab by(simpa [show r - 1 + 1 = r by om] using hba hpreM (r - 1) h); ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hsub;
  ob ⟨hp_le, hp2⟩ := v1 hpref huv hp; ob ⟨hq_le, hq2⟩ := v1 hsuff (hfl (p + m) huv).symm hq;
  rc (by om : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl; ex by(so [Nat.zero_mod, ↓reduceIte] at hm; rc huv with ⟨rfl,
  rfl⟩ | ⟨rfl, rfl⟩; ex by(have := hml hno_ab hm; om); ex by(have := hml hno_ba hm; om)); ex by(so [show 1 % 2 ≠
  0 by dc, ↓reduceIte] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex by(have := hml hno_ba hm; om); ex by(hv hm1 := hml
  hno_ab hm; have : q ≤ 1 := by(bn hg; hv hq2' := hq2 zO; so [show (1 + m) % 2 = 0 by om, ↓reduceIte] at hq2'; ex hab
  hq2'.1.symm); om)); ex by(ob ⟨rfl, rfl⟩ := hp2 rfl; so [show 2 % 2 = 0 by dc, ↓reduceIte] at hm; hv hm2 := hml hno_ba
  hm; have : q ≤ 1 := by(bn hg; hv hq2' := hq2 zO; so [show (2 + m) % 2 = 0 by om, ↓reduceIte] at hq2'; ex hab
  hq2'.1.symm); om))
 · hv hno5 : ¬ (aw b a 5).Sublist M := fun h => hno6 (hba hpreM 5 h); ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hs;
    ob ⟨hp_le, hp2⟩ := v1 hpref huv hp; hv huv_pm := hfl (p + m) huv; ob ⟨hq_le, hq2⟩ := v1 hsuff huv_pm.symm hq; rc hor
    with ⟨han, hbn⟩ | ⟨han, hbn⟩
   · hv hp0 : p = 0 := by cases p with
     | zero => rfl
     | succ _ =>
      {
       hv hmem : u ∈ pref := hp.subset by(sp [altWord]); rc huv with ⟨rfl, _⟩ | ⟨rfl, _⟩; ex absurd hmem han; ex absurd
        hmem hbn }
     sb hp0; so [Nat.zero_mod, ↓reduceIte] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex by(hv hm5 := hml hno6 hm;
      have : q ≤ 1 := by(bn hg; hv hq2' := hq2 zO; so [show (0 + m) % 2 ≠ 0 by om, ↓reduceIte] at hq2'; ex hab
      hq2'.1.symm); om); ex by(have := hml hno5 hm; om)
   · hv hq0 : q = 0 := by cases q with
     | zero => rfl
     | succ _ =>
      {
       hv hmem : (if (p + m) % 2 = 0 then u else v) ∈ suff := hq.subset by(sp [altWord]); rc huv_pm with ⟨h1, _⟩ | ⟨h1,
        _⟩; ex absurd (h1 ▸ hmem) han; ex absurd (h1 ▸ hmem) hbn }
     sb hq0; rc (by om : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl; ex by(so [Nat.zero_mod, ↓reduceIte] at hm; rc huv
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; { have := hml hno6 hm; om }; { have := hml hno5 hm; om }); ex by(so [show 1 % 2 ≠
      0 by dc, ↓reduceIte] at hm; rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; { have := hml hno5 hm; om };
      { have := hml hno6 hm; om }); ex by(ob ⟨rfl, rfl⟩ := hp2 rfl; so [show 2 % 2 = 0 by dc, ↓reduceIte] at hm;
      have := hml hno5 hm; om)
 ex by(ob ⟨p, m, q, hlen, hp, hm, hq⟩ := o5 hs; ob ⟨hp_le, _⟩ := v1 hpref huv hp; ob ⟨hq_le, _⟩ := v1 hsuff (hfl (p + m)
  huv).symm hq; have : m ≤ 2 := by(split_ifs at hm <;> rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex Nat.lt_succ_iff.mp (hml
  h3a hm); ex Nat.lt_succ_iff.mp (hml h3b hm); ex Nat.lt_succ_iff.mp (hml h3b hm); ex Nat.lt_succ_iff.mp (hml h3a hm));
  om)
/-- `NoBaBracketBa`: if `[a, b].Sublist B[i]` (`a ≠ b`), neither `[a, b]` precedes nor `[b, a]` follows block `i`. -/
def NoBaBracketBa {α : Type*} (B : List (List α)) : Prop :=
 ∀ (i : Nat) (hi : i < B.length) (a b : α), a ≠ b → ([a, b] : List α).Sublist B[i] →
  ¬ ([a, b] : List α).Sublist (B.take i).flatten ∧ ¬ ([b, a] : List α).Sublist (B.drop (i + 1)).flatten
private theorem s6 {α : Type*} {B : List (List α)} (hNB : NoBaBracketBa B) {i j : Nat} (hi : i < B.length) (hj : j <
 B.length) {a b : α} (hab : a ≠ b) (hai : a ∈ B[i]) (hbi : b ∈ B[i]) (haj : a ∈ B[j]) (hbj : b ∈ B[j]) : i = j := by(hv
 hsubF : ∀ {L : List (List α)} {c w : List α}, c ∈ L → w.Sublist c → w.Sublist L.flatten := fun hc hw => by(rc
 List.mem_iff_append.mp hc with ⟨_, _, he⟩; rw [he, lfa, lfc]; ex hw.trans ((zsal _ _).trans (zsar _ _))); hv hmt : ∀ {p
 q : Nat} (hpq : p < q) (hq : q < B.length) {w : List α}, w.Sublist B[p] → w.Sublist (B.take q).flatten := fun {p q} hpq
 hq {w} hw => by(hv hg : (B.take q)[p]'by(rw [lltl (Nat.le_of_lt hq)]; ex hpq) = B[p] := lgt; ex hsubF (hg ▸ zgm _) hw);
 hv hmd : ∀ {p q : Nat} (hpq : p < q) (hq : q < B.length) {w : List α}, w.Sublist B[q] → w.Sublist (B.drop (p +
 1)).flatten := fun {p q} hpq hq {w} hw => by(hv hg : (B.drop (p + 1))[q - (p + 1)]'by(rw [lld]; om) = B[q] := by(rw
 [lgd]; congr 1; om); ex hsubF (hg ▸ zgm _) hw); bn hne; hv hlt : ∀ {p q : Nat} (hpq : p < q) (hq : q < B.length), a ∈
 B[p] → b ∈ B[p] → a ∈ B[q] → b ∈ B[q] → False := fun {p q} hpq hq hap hbp haq hbq => by(rc m8 hab hap hbp with
 hp_ab | hp_ba <;> rc m8 hab haq hbq with hq_ab | hq_ba; ex (hNB q hq a b hab hq_ab).1 (hmt hpq hq hp_ab); ex (hNB p zO
 a b hab hp_ab).2 (hmd hpq hq hq_ba); ex (hNB p zO b a hab.symm hp_ba).2 (hmd hpq hq hq_ab); ex (hNB q hq b a hab.symm
 hq_ba).1 (hmt hpq hq hp_ba)); rc Nat.lt_or_gt_of_ne hne with h | h; { ex hlt h hj hai hbi haj hbj };
 { ex hlt h hi haj hbj hai hbi })
/-- Shift every symbol in a blocked `Nat` sequence by an additive offset `off`. -/
def shiftBlocks (off : Nat) (B : List (List Nat)) : List (List Nat) := B.map (List.map (· + off))
local notation "shf" => shiftBlocks
/-- Block substitution `substBlock β S_mid` mapping the `k`-th first-appearing symbol of `S_mid` to `β[k]`. -/
def substBlock (β : List Nat) (S_mid : List (List Nat)) : List (List Nat) :=
 let ord := firstAppearOrder S_mid.flatten; S_mid.map fun b => b.filterMap fun x => β[ord.idxOf x]?
local notation "sbl" => substBlock
/-- Compose `S_top` with `S_mid` by replacing every block `β ∈ S_top` with `substBlock β S_mid`. -/
def composeBlocks (S_top S_mid : List (List Nat)) : List (List Nat) := S_top.flatMap fun β => substBlock β S_mid
private def y9 (β : List Nat) (S_bot : List (List Nat)) : List (List Nat) :=
 (lfr S_bot.length).map fun r => match β[r.val]? with | some x => S_bot[r.val] ++ [x] | none => S_bot[r.val]
/-- Shuffle `S_sub` (alphabet `< N_sub`) with disjoint shifted copies of `S_bot` (alphabet `< N_bot`). -/
def shuffleBlocks (N_sub N_bot : Nat) (S_sub S_bot : List (List Nat)) : List (List Nat) :=
 (List.finRange S_sub.length).flatMap fun q => y9 S_sub[q.val] (shiftBlocks (N_sub + q.val * N_bot) S_bot)
/-- Order-2 canonical base sequence `S_2(m) = [[0, ..., m - 1], [m - 1, ..., 0]]`. -/
def baseS2 (m : Nat) : List (List Nat) := [List.range m, (List.range m).reverse]
/-- Chunked order-2 sequence splitting `baseS2 M` into blocks of width `z`. -/
def chunkedS2 (z M : Nat) : List (List Nat) := chunkList z (List.range M) ++ chunkList z (List.range M).reverse
private def y2 {α : Type*} [DecidableEq α] (a : α) (B : List (List α)) : Nat := (fIo a B).getD B.length
private def y6 {α : Type*} [DecidableEq α] (a : α) (B : List (List α)) : Nat := (lIo a B).getD B.length
private theorem t6 {α : Type*} [DecidableEq α] {a : α} {B : List (List α)} : (a ∈ B.flatten → y2 a B < B.length) ∧ (∀
 h : y2 a B < B.length, a ∈ B[y2 a B]'h) ∧ (∀ {q : Nat} (hq : q < B.length), a ∈ B[q] → y2 a B ≤ q) := by
 rf ⟨fun h => by(ob ⟨k, hk⟩ := (x6 a B).mpr h; ob ⟨c2, _⟩ := (x0 a B k).mp hk; sp [y2, hk, c2]),
    fun h => by cases hf : fIo a B with
    | none => sp [y2, hf] at h
    | some k => ob ⟨_, ha, _⟩ := (x0 a B k).mp hf; simpa [y2, hf] using ha,
    fun {q} hq ha => by
      ob ⟨k, hk⟩ := (x6 a B).mpr (lf2 ⟨B[q], zgm hq, ha⟩); ob ⟨_, _, c1⟩ := (x0 a B k).mp hk; so [y2, hk,
       Option.getD_some]
      bn c2; push Not at c2; ex c1 (lf2 ⟨(B.take k)[q]'by(simp; om), zgm _, by(simpa [lgt] using ha)⟩)⟩
private theorem u8 {α : Type*} [DecidableEq α] {a : α} {B : List (List α)} : (a ∈ B.flatten → y6 a B < B.length) ∧ (∀
 h : y6 a B < B.length, a ∈ B[y6 a B]'h) ∧ (∀ {q : Nat} (hq : q < B.length), a ∈ B[q] → q ≤ y6 a B) := by
 rf ⟨fun h => by(ob ⟨k, hk⟩ := (x3 a B).mpr h; ob ⟨hlt, _⟩ := (x1 a B k).mp hk; sp [y6, hk, hlt]),
    fun h => by cases hl : lIo a B with
    | none => sp [y6, hl] at h
    | some k => ob ⟨_, ha, _⟩ := (x1 a B k).mp hl; simpa [y6, hl] using ha,
    fun {q} hq ha => by
      ob ⟨k, hk⟩ := (x3 a B).mpr (lf2 ⟨B[q], zgm hq, ha⟩); ob ⟨_, _, hnot⟩ := (x1 a B k).mp hk; so [y6, hk,
       Option.getD_some]; bn hlt; push Not at hlt
      ex hnot (lf2 ⟨(B.drop (k + 1))[q - (k + 1)]'by(simp; om), zgm _, by(simpa [lgd, show k + 1 + (q - (k + 1)) =
       q by om] using ha)⟩)⟩
/-- Three-fold block composition `Stop ◦ ⟨S_f, S_m, S_l⟩` (Pettie 2015 §6.1) splitting first/mid/last occurrences. -/
def composeBlocks3 (S_top S_f S_m S_l : List (List Nat)) : List (List Nat) :=
 (List.finRange S_top.length).flatMap fun q =>
  let β := S_top[q.val]; let βf := β.filter fun x => decide (q.val = y2 x S_top);
  let βl := β.filter fun x => decide (q.val ≠ y2 x S_top ∧ q.val = y6 x S_top);
  let βm := β.filter fun x => decide (q.val ≠ y2 x S_top ∧ q.val ≠ y6 x S_top)
  substBlock βf S_f ++ substBlock βm S_m ++ substBlock βl S_l
/-- Exact `(B, N)` pair for Nivasch (2010) §7 even-order construction `nivEven t k m` (`s = 2t + 2`). -/
def nivEvenBN : Nat → Nat → Nat → Nat × Nat
 | 0, _, m => (2, m) | _ + 1, 0, m => (1, m) | t + 1, k + 1, 0 => (2 ^ Nat.choose (k + 1) (t + 1), 1)
 | t + 1, k + 1, 1 => (2 ^ Nat.choose (k + 1) (t + 1), 1)
 | t + 1, k + 1, m + 2 =>
  let (f, N0) := nivEvenBN (t + 1) (k + 1) (m + 1); let (Bmid, g) := nivEvenBN t k f;
  let (Btop, Ntop) := nivEvenBN (t + 1) k g; let h := Btop * Bmid; (h * f, Ntop + h * N0)
local notation "nbn" => nivEvenBN
/-- Nivasch (2010) §7 even-order lower-bound construction `nivEven t k m` (`s = 2t + 2`, level `k`, width `m ≥ 1`). -/
def nivEven : Nat → Nat → Nat → List (List Nat)
 | 0, _, m => baseS2 m | _ + 1, 0, m => [List.range m]
 | t + 1, k + 1, 0 => List.replicate (2 ^ Nat.choose (k + 1) (t + 1)) [0]
 | t + 1, k + 1, 1 => List.replicate (2 ^ Nat.choose (k + 1) (t + 1)) [0]
 | t + 1, k + 1, m + 2 =>
  let S0 := nivEven (t + 1) (k + 1) (m + 1); let (f, N0) := nivEvenBN (t + 1) (k + 1) (m + 1);
  let Smid := nivEven t k f; let (_, g) := nivEvenBN t k f; let Stop := nivEven (t + 1) k g;
  let (_, Ntop) := nivEvenBN (t + 1) k g
  shuffleBlocks Ntop N0 (composeBlocks Stop Smid) S0
/-- Pettie (2015) §6.2 order-5 symbol multiplicity `μ_5(i) = (2 * i - 3) * 2 ^ i + 4` for `i ≥ 2`. -/
def pettieMu5 (i : Nat) : Nat := if i ≤ 1 then 2 else (2 * i - 3) * 2 ^ i + 4 local notation "pm5" => pettieMu5
/-- Pettie (2015) Lemma 6.2 block-to-symbol density factor `ξ(i) = 3 ^ i * 2 ^ C(i + 1, 2)`. -/
def pettieXi (i : Nat) : Nat := 3 ^ i * 2 ^ Nat.choose (i + 1) 2 local notation "pxi" => pettieXi
/-- Exact `(B_5(i, j), N_5(i, j))` pair for Pettie (2015) §6.2 order-5 construction. -/
def pettieS5BN : Nat → Nat → Nat × Nat
 | 0, j => nivEvenBN 1 1 j | 1, j => nivEvenBN 1 1 j
 | i + 2, 0 => (pettieMu5 (i + 2), 1) | i + 2, 1 => (pettieMu5 (i + 2), 1)
 | i + 2, j + 2 =>
  let (z, Nbot) := pettieS5BN (i + 2) (j + 1); let (B4, N4) := nivEvenBN 1 (i + 2) z;
  let (Btop, Ntop) := pettieS5BN (i + 1) N4; let h := Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))); (h * z, Ntop + h * Nbot)
/-- Pettie (2015) §6.2 order-5 lower-bound construction `pettieS5 i j` (`i ≥ 1, j ≥ 1`). -/
def pettieS5 : Nat → Nat → List (List Nat)
 | 0, j => nivEven 1 1 j | 1, j => nivEven 1 1 j
 | i + 2, 0 => List.replicate (pettieMu5 (i + 2)) [0] | i + 2, 1 => List.replicate (pettieMu5 (i + 2)) [0]
 | i + 2, j + 2 =>
  let Sbot := pettieS5 (i + 2) (j + 1); let (z, Nbot) := pettieS5BN (i + 2) (j + 1); let S4 := nivEven 1 (i + 2) z;
  let (_, N4) := nivEvenBN 1 (i + 2) z; let Sm := chunkedS2 z N4; let Stop := pettieS5 (i + 1) N4;
  let (_, Ntop) := pettieS5BN (i + 1) N4
  shuffleBlocks Ntop Nbot (composeBlocks3 Stop S4 Sm S4) Sbot
private theorem u6 (c1 : Nat) (B : List (List Nat)) : (shf c1 B).length = B.length ∧ (shf c1 B).flatten = B.flatten.map
 (· + c1) ∧ (∀ i (hi : i < B.length), (shf c1 B)[i]'by(sp [shiftBlocks, hi]) = B[i].map (· + c1)) ∧ (indb B → indb (shf
 c1 B)) ∧ (∀ s, iaf s B.flatten → iaf s (shf c1 B).flatten) ∧ (NoBaBracketBa B → NoBaBracketBa (shf c1 B)) ∧ (∀ x, (shf
 c1 B).flatten.count (x + c1) = B.flatten.count x) ∧ (∀ x, x ∈ (shf c1 B).flatten → c1 ≤ x ∧ x - c1 ∈ B.flatten) := by
 hv c2 : ∀ L : List (List Nat), (shf c1 L).flatten = L.flatten.map (· + c1) := fun L => by
  unfold shiftBlocks; induction L with | nil => rfl | cons _ _ ih => so [lmc, lfc, List.map_append, ih]
 hv c3 : ∀ u l : List Nat, (u.map (· + c1)).Sublist (l.map (· + c1)) → u.Sublist l := fun u l hs => by(hv
  hm := List.Sublist.map (· - c1) hs; rw [lmm, lmm] at hm; rwa [show ((· - c1) ∘ (· + c1)) = id from funext fun
  x => nasc x c1, List.map_id, List.map_id] at hm)
 rf ⟨llm _, c2 B, fun _ _ => by(sp [shiftBlocks]),
    fun hnd b hb => by(rc lM1 hb with ⟨c, hc, rfl⟩; ex (hnd c hc).map fun _ _ h => Nat.add_right_cancel h),
    fun s halt a b hab hs => by
      rw [c2 B] at hs; rc lM1 (hs.subset (by sp [altWord] : a ∈ aw a b (s + 2))) with ⟨a', _, ha⟩; rc lM1 (hs.subset
       (by sp [altWord] : b ∈ aw a b (s + 2))) with ⟨b', _, hb⟩
      sb ha; sb hb; rw [← altWord_map (· + c1) (s + 2) a' b'] at hs; ex halt a' b' (fun h => hab (cAg (· + c1) h)) (c3 _
       _ hs),
    fun hnb i hi a b hab hs => by
      hv hi' : i < B.length := by(simpa [shiftBlocks] using hi); rw [show (shiftBlocks c1 B)[i] = B[i].map (· +
       c1) by sp [shiftBlocks]] at hs; rc lM1 (hs.subset (by simp : a ∈ [a, b])) with ⟨a', _, ha⟩; rc lM1 (hs.subset
       (by simp : b ∈ [a, b])) with ⟨b', _, hb⟩; sb ha; sb hb; ob ⟨h1, h2⟩ := hnb i hi' a' b' (fun h => hab (cAg (· +
       c1) h)) (c3 [a', b'] B[i] by(simpa using hs)); hv c4 : ((shf c1 B).take i).flatten = (B.take i).flatten.map (· +
       c1) := by(unfold shiftBlocks; rw [← lmt]; ex c2 _); hv c5 : ((shf c1 B).drop (i + 1)).flatten = (B.drop (i +
       1)).flatten.map (· + c1) := by(unfold shiftBlocks; rw [← lmd]; ex c2 _)
      ex ⟨fun hs => h1 (c3 [a', b'] _ by(simpa [c4] using hs)), fun hs => h2 (c3 [b', a'] _ by(simpa [c5] using hs))⟩,
    fun x => by rw [c2 B]; generalize B.flatten = L; induction L with
    | nil => simp
    | cons y ys ih => so [lmc, List.count_cons, bie]; bc h : y = x; { sb h; sp [ih] }; { sp [h, ih] },
    fun x hx => by(rw [c2 B] at hx; rc lM1 hx with ⟨y, hy, rfl⟩; ex ⟨Nat.le_add_left c1 y, by(rwa [nasc])⟩)⟩
private theorem v8 {β : List Nat} {c1 : List (List Nat)} (hβ_nd : β.Nodup) (hβ_le : β.length ≤ (fao
 c1.flatten).length) : (sbl β c1).length = c1.length ∧ (indb c1 → indb (sbl β c1)) ∧ (∀ b ∈ sbl β c1, ∃ c ∈ c1, b.length
 ≤ c.length) ∧ (β.length = (fao c1.flatten).length → ∀ i (hi : i < c1.length), ((sbl β c1)[i]'by(sp [substBlock,
 hi])).length = c1[i].length) ∧ (∀ a, a ∈ (sbl β c1).flatten ↔ a ∈ β) ∧ (∀ μ, (∀ x ∈ c1.flatten, c1.flatten.count x = μ)
 → ∀ a ∈ β, (sbl β c1).flatten.count a = μ) ∧ (∀ r, iaf r c1.flatten → iaf r (sbl β c1).flatten) ∧ (∀ a b, a ≠ b → ([a,
 b] : List Nat).Sublist β → ∃ u v : List Nat, (sbl β c1).flatten = u ++ a :: v ∧ b ∉ u) := by
 let c2 := fao c1.flatten; ob ⟨c7, c8⟩ := s7 c1.flatten
 hv d5 : (sbl β c1).flatten = c1.flatten.filterMap (fun x => β[c2.idxOf x]?) := by
   hv ha : ∀ L : List (List Nat), (L.map fun b => b.filterMap fun x => β[c2.idxOf x]?).flatten = L.flatten.filterMap
    (fun x => β[c2.idxOf x]?) := fun L => by
    induction L with | nil => rfl | cons _ _ ih => so [lmc, lfc, List.filterMap_append, ih]
   ex ha c1
 hv c4 : ∀ {x y a : Nat}, x ∈ c2 → y ∈ c2 → β[c2.idxOf x]? = some a → β[c2.idxOf y]? = some a → x = y := fun {x y _} hx
  hy hxa hya => by(hv hi : c2.idxOf x = c2.idxOf y := (lnj hβ_nd).mp ((List.getElem?_eq_some_iff.mp hxa).2.trans
  (List.getElem?_eq_some_iff.mp hya).2.symm); rw [← lgi (li2 hx), ← lgi (li2 hy)]; sp [hi]); hv d0 : ∀ {a : Nat} (ha : a
  ∈ β), β[c2.idxOf (c2[β.idxOf a]'(nll (li2 ha) hβ_le))]? = some a := fun ha => by(hv c6 := li2 ha; rw
  [List.Nodup.idxOf_getElem c7 _ (nll c6 hβ_le), lgqg c6, lgi c6]); hv c9 : ∀ a, a ∈ (sbl β c1).flatten ↔ a ∈ β := fun
  a => by(rw [d5, lmfm]; ex ⟨fun ⟨_, _, h⟩ => let ⟨c6, he⟩ := List.getElem?_eq_some_iff.mp h; he ▸ zgm c6, fun
  ha => ⟨c2[β.idxOf a]'(nll (li2 ha) hβ_le), (c8 _).mp (zgm _), d0 ha⟩⟩); rf ⟨llm _, ?_, fun b hb => by(rc lM1 hb with
  ⟨c, hc, rfl⟩; ex ⟨c, hc, List.length_filterMap_le _ c⟩), ?_, c9, ?_, ?_, ?_⟩
 · it d3 b hb; rc lM1 hb with ⟨c, hc, rfl⟩; hv d6 : ∀ x ∈ c, x ∈ c2 := fun x hx => (c8 x).mpr (lf2 ⟨c, hc, hx⟩);
    hv e3 := d3 c hc; change (c.filterMap fun x => β[c2.idxOf x]?).Nodup; clear d3 hc hb
   induction c with | nil => ex List.nodup_nil | cons x xs ih =>
    rc List.nodup_cons.mp e3 with ⟨e9, d4⟩; so [lfmc]
    cases ho : β[c2.idxOf x]? with
    | none => ex ih (fun y hy => d6 y (lm1 x hy)) d4
    | some a => ex by(rf List.nodup_cons.mpr ⟨fun ha => ?_, ih (fun y hy => d6 y (lm1 x hy)) d4⟩;
      rc List.mem_filterMap.mp ha with ⟨y, hy, hya⟩; ex e9 ((c4 (d6 x lm0) (d6 y (lm1 x hy)) ho hya) ▸ hy))
 · it g2 i hi; so [substBlock, lgm]; change (c1[i].filterMap fun x => β[c2.idxOf x]?).length = c1[i].length; hv d8 : ∀ x
    ∈ c1[i], ∃ a, β[c2.idxOf x]? = some a := fun x hx => by(hv c6 : c2.idxOf x < β.length := by(rw [g2]; ex li2 ((c8
    x).mpr (lf2 ⟨c1[i], zgm hi, hx⟩))); ex ⟨β[c2.idxOf x], lgqg c6⟩)
   generalize c1[i] = c at d8 ⊢; induction c with | nil => rfl | cons x xs ih =>
    ob ⟨a, ha⟩ := d8 x lm0; so [lfmc, ha, llc]; ex cAg (· + 1) (ih fun y hy => d8 y (lm1 x hy))
 · intro μ hμ a ha; hv c6 := li2 ha; hv d1 := nll c6 hβ_le; let x₀ := c2[β.idxOf a]; have hx₀ := d0 ha; rw [d5, ← hμ x₀
    ((c8 x₀).mp (zgm d1))]
   hv e2 : ∀ L : List Nat, (∀ x ∈ L, x ∈ c2) → (L.filterMap fun x => β[c2.idxOf x]?).count a = L.count x₀ := fun L => by
    induction L with | nil => intros; rfl | cons y ys ih =>
     it hL; hv ih' := ih fun z hz => hL z (lm1 y hz); so [lfmc, List.count_cons, bie]
     cases ho : β[c2.idxOf y]? with
     | none => ex by(have : y ≠ x₀ := fun e => by(rw [e, hx₀] at ho; cases ho); sp [this, ih'])
     | some b => ex by(bc e4 : b = a; ex by(sb e4; hv e7 := c4 (hL y lm0) (zgm d1) ho hx₀; sp [e7, ih']; rfl);
       ex by(have : y ≠ x₀ := fun e => by(rw [e, hx₀] at ho; ex e4 (osi ho.symm)); sp [e4, this, ih']))
   ex e2 c1.flatten fun x hx => (c8 x).mpr hx
 · it r e5 a b d2 hs; hv ha := (c9 a).mp (hs.subset by(sp [altWord])); hv hb := (c9 b).mp (hs.subset by(sp [altWord]));
    hv c5 := li2 ha; hv c3 := li2 hb; let xa := c2[β.idxOf a]'(nll c5 hβ_le); let xb := c2[β.idxOf b]'(nll c3 hβ_le);
    hv e0 : xa ≠ xb := fun he => d2 by(rw [← lgi c5, ← lgi c3]; sp [(lnj c7).mp he])
   hv hp : ∀ (u L : List Nat), (∀ y ∈ L, y ∈ c2) → (∀ z ∈ u, z = a ∨ z = b) → u.Sublist (L.filterMap fun y => β[c2.idxOf
    y]?) → (u.map fun z => if z = a then xa else xb).Sublist L := by
    it u L hL hu hs'; induction L generalizing u with
    | nil => ex by(so [lfmn, lsln] at hs'; sb hs'; ex lsr [])
    | cons y ys ih =>
     hv d7 : ∀ z ∈ ys, z ∈ c2 := fun z hz => hL z (lm1 y hz); so [lfmc] at hs'
     cases ho : β[c2.idxOf y]? with
     | none => ex by(so [ho] at hs'; ex (ih u d7 hu hs').trans (lcs y ys))
     | some c =>
      so [ho] at hs'; cases hs' with
      | cons _ h' => ex (ih u d7 hu h').trans (lcs y ys)
      | cons_cons _ h' => ex by(rename_i u'; hv hy : (if c = a then xa else xb) = y := by(rc hu c lm0 with rfl | rfl;
        ex by(so [↓reduceIte]; ex c4 (zgm _) (hL y lm0) (d0 ha) ho); ex by(so [d2.symm, ↓reduceIte]; ex c4 (zgm _) (hL y
        lm0) (d0 hb) ho)); rw [lmc, hy]; ex lcc y (ih u' d7 (fun z hz => hu z (lm1 c hz)) h'))
   rw [d5] at hs; hv d9 := hp (aw a b (r + 2)) c1.flatten (fun y hy => (c8 y).mpr hy) (fun _ hz => mem_altWord hz) hs;
    rw [altWord_map] at d9; so [↓reduceIte, d2.symm] at d9; ex e5 xa xb e0 d9
 · intro a b d2 hsβ; hv ha : a ∈ β := hsβ.subset zP; hv hb : b ∈ β := hsβ.subset zP; hv c5 := li2 ha; hv c3 := li2 hb
   hv e1 : β.idxOf a < β.idxOf b := by
    hv ho : ∀ l : List Nat, l.Nodup → ([a, b] : List Nat).Sublist l → l.idxOf a < l.idxOf b := fun l => by
     induction l with | nil => intro _ hs; simp at hs | cons x xs ih =>
      it g1 hs; rc List.nodup_cons.mp g1 with ⟨hx, d4⟩; bc hxa : x = a; ex by(sb hxa; simpa using
       (by sp [d2] : 0 < (x :: xs).idxOf b))
      · hv hs' : ([a, b] : List Nat).Sublist xs := by cases hs with
        | cons _ h' => ex h'
        | cons_cons _ _ => ex absurd rfl hxa
        hv f1 : x ≠ b := fun e => hx (e ▸ hs'.subset zP); so [List.idxOf_cons, bie, hxa, f1, ↓reduceIte]; have := ih d4
         hs'; om
    ex ho β hβ_nd hsβ
   let xa := c2[β.idxOf a]'(nll c5 hβ_le); let xb := c2[β.idxOf b]'(nll c3 hβ_le); hv e0 : xa ≠ xb := fun
    he => by(have := (lnj c7).mp he; om)
   hv f2 : ∀ (l : List Nat) i j (hij : i < j) (hj : j < l.length), ([l[i]'(Nat.lt_trans hij hj), l[j]'hj] : List
    Nat).Sublist l := fun l => by
    induction l with | nil => intro _ _ _ hj; simp at hj | cons x xs ih =>
     it i j hij hj; cases i with
     | zero => cases j with | zero => om | succ _ => ex lcc x (zss.mpr (zgm by(simpa using hj)))
     | succ i' => cases j with | zero => om | succ j' => ex List.Sublist.cons x (ih i' j' zO by(simpa using hj))
   ob ⟨u, v, hM, h0⟩ := u3 e0 c1.flatten [] (f2 c2 _ _ e1 (nll c3 hβ_le)); rw [d5, hM, List.filterMap_append, lfmc, d0
    ha]; rf ⟨u.filterMap (fun x => β[c2.idxOf x]?), v.filterMap (fun x => β[c2.idxOf x]?), rfl, fun hm => ?_⟩;
    rc List.mem_filterMap.mp hm with ⟨y, e6, e8⟩; ex h0 by(dsimp only [xb]; rw [← c4 ((c8 y).mpr (hM ▸ zmal _ e6)) (zgm
    (nll c3 hβ_le)) e8 (d0 hb)]; ex e6)
private theorem k4 {α : Type*} {a b : α} (c4 : a ≠ b) : ∀ (M B : List (List α)) (hlen : M.length = B.length), (∀ i (hi :
 i < M.length), ∀ x ∈ M[i], x ∈ B[i]'by(om)) → (∀ i (hi : i < B.length), ¬ (a ∈ B[i] ∧ b ∈ B[i])) → ∀ (n : Nat) (u v :
 α), (u = a ∧ v = b ∨ u = b ∧ v = a) → (aw u v n).Sublist M.flatten → (aw u v n).Sublist B.flatten
 | [], [], _, _, _, _, _, _, _, hs => by(simpa using hs)
 | m :: ms, c :: cs, hl, hse, hnb, n, u, v, huv, hs => by
  so [lfc] at hs ⊢; rc ls1 hs with ⟨w1, w2, hw, c2, c3⟩; hv hl' : ms.length = cs.length := by(simpa using hl); hv hm : ∀
   x ∈ m, x ∈ c := hse 0 zP
  cases w1 with
  | nil => ex by(so [lna] at hw; ex (k4 c4 ms cs hl' (fun i hi => hse (i + 1) by(simpa using hi)) (fun i hi => hnb (i +
    1) by(simpa using hi)) n u v huv (hw ▸ c3)).trans (zsar c cs.flatten))
  | cons _ xs =>
   cases xs with
   | nil =>
    have : 1 ≤ n := by cases n with | zero => sp [altWord] at hw | succ _ => om
    ob ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by(om)⟩; so [altWord, List.singleton_append] at hw; rc lci hw with ⟨rfl,
     c1⟩; ex zsa (zss.mpr (hm u (c2.subset lm0))) (k4 c4 ms cs hl' (fun i hi => hse (i + 1) by(simpa using hi)) (fun i
     hi => hnb (i + 1) by(simpa using hi)) n' v u (huv.elim (fun h => Oir ⟨h.2, h.1⟩) (fun h => Oil ⟨h.2, h.1⟩)) (c1 ▸
     c3))
   | cons _ _ => ex by(have : 2 ≤ n := by(have := cAg lln hw; simp at this; om); ob ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n -
     2, by(om)⟩; so [altWord, lca] at hw; rc lci hw with ⟨rfl, hw'⟩; rc lci hw' with ⟨rfl, _⟩; hv hu := hm u (c2.subset
     lm0); hv hv := hm v (c2.subset (lm1 _ lm0)); rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩;
     { ex absurd ⟨hu, hv⟩ (hnb 0 zP) }; { ex absurd ⟨hv, hu⟩ (hnb 0 zP) })
private theorem q5 {s : Nat} {c1 : List (List Nat)} (f : Nat → List Nat → List (List Nat)) (d6 : iaf s c1.flatten) (d3 :
 NoBaBracketBa c1) (d2 : ∀ (q : Nat) (hq : q < c1.length), ∀ x ∈ (f q c1[q]).flatten, x ∈ c1[q]) (c5 : ∀ (q : Nat) (hq :
 q < c1.length) (a b : Nat), a ≠ b → ([a, b] : List Nat).Sublist c1[q] → ∀ (c3 c2 : List Nat), ¬ ([a, b] : List
 Nat).Sublist c3 → ¬ ([b, a] : List Nat).Sublist c2 → (a ∉ (c1.take q).flatten → a ∉ c3) → (b ∉ (c1.take q).flatten → b
 ∉ c3) → (a ∉ (c1.drop (q + 1)).flatten → a ∉ c2) → (b ∉ (c1.drop (q + 1)).flatten → b ∉ c2) → ¬ (aw a b (s +
 2)).Sublist (c3 ++ (f q c1[q]).flatten ++ c2) ∧ ¬ (aw b a (s + 2)).Sublist (c3 ++ (f q c1[q]).flatten ++ c2)) : iaf s
 (((lfr c1.length).flatMap fun q => f q.val c1[q.val]).flatten) := by(let M : List (List Nat) := (lfr c1.length).map fun
 q => (f q.val c1[q.val]).flatten; hv d5 : (((lfr c1.length).flatMap fun q => f q.val c1[q.val]).flatten) =
 M.flatten := by(rw [fmf, List.flatMap_def]); hv d4 : M.length = c1.length := by(sp [M]); hv e3 : ∀ q (hq : q <
 c1.length), M[q]'by(om) = (f q c1[q]).flatten := fun _ _ => by(sp [M]); hv c8 : ∀ q (hq : q < M.length), ∀ x ∈ M[q], x
 ∈ c1[q]'by(om) := fun q hq x hx => by(rw [e3 q zO] at hx; ex d2 q zO x hx); rw [d5]; it a b c4 hs; bc d9 : ∃ (q : Nat)
 (hq : q < c1.length), a ∈ c1[q] ∧ b ∈ c1[q]; ex by(rc d9 with ⟨q, hq, e2, e1⟩; hv d7 : ∀ r (hr : r < c1.length), r ≠ q
 → ¬ (a ∈ c1[r] ∧ b ∈ c1[r]) := fun r hr hne ⟨ha, hb⟩ => hne (s6 d3 hr hq c4 ha hb e2 e1); hv e4 : M.flatten = (M.take
 q).flatten ++ M[q]'by(om) ++ (M.drop (q + 1)).flatten := by(hv h1 : M = M.take q ++ (M[q]'by(om) :: M.drop (q +
 1)) := by(rw [← ldgc (by om : q < M.length)]; ex (ltd q M).symm); hv h2 := cAg lfl h1; so [lfa, lfc] at h2; simpa [laa]
 using h2); hv d8 : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) → ([x, y] : List Nat).Sublist (M.take q).flatten → ([x, y] :
 List Nat).Sublist (c1.take q).flatten := fun x y hxy h => by(simpa [altWord] using k4 c4 (M.take q) (c1.take q) by(rw
 [llt, llt, d4]) (fun i hi z hz => by(have := llt ▸ hi; rw [lgt] at hz ⊢; ex c8 i zO z hz)) (fun i hi => by(have := llt
 ▸ hi; rw [lgt]; ex d7 i zO zO)) 2 x y hxy by(simpa [altWord] using h)); hv e0 : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a)
 → ([x, y] : List Nat).Sublist (M.drop (q + 1)).flatten → ([x, y] : List Nat).Sublist (c1.drop (q + 1)).flatten := fun x
 y hxy h => by(simpa [altWord] using k4 c4 (M.drop (q + 1)) (c1.drop (q + 1)) by(rw [lld, lld, d4]) (fun i hi z
 hz => by(rw [lld] at hi; rw [lgd] at hz ⊢; ex c8 (q + 1 + i) zO z hz)) (fun i hi => by(rw [lld] at hi; rw [lgd]; ex d7
 (q + 1 + i) zO zO)) 2 x y hxy by(simpa [altWord] using h)); hv c9 : ∀ z, z ∈ (M.take q).flatten → z ∈ (c1.take
 q).flatten := fun z hz => by(rc lf1 hz with ⟨_, hc, d1⟩; rc lg1 hc with ⟨i, hi, rfl⟩; rw [llt] at hi; ex lf2 ⟨_, (lgt :
 (c1.take q)[i]'by(simp; om) = _) ▸ zgm _, c8 i zO z by(simpa [lgt] using d1)⟩); hv d0 : ∀ z, z ∈ (M.drop (q +
 1)).flatten → z ∈ (c1.drop (q + 1)).flatten := fun z hz => by(rc lf1 hz with ⟨_, hc, d1⟩; rc lg1 hc with ⟨i, hi, rfl⟩;
 rw [lld] at hi; ex lf2 ⟨_, (lgd : (c1.drop (q + 1))[i]'by(simp; om) = _) ▸ zgm _, c8 (q + 1 + i) zO z by(simpa [lgd]
 using d1)⟩); rw [e4, e3 q hq] at hs; rc m8 c4 e2 e1 with c7 | c6; ex by(ob ⟨h1, h2⟩ := d3 q hq a b c4 c7; ex (c5 q hq a
 b c4 c7 _ _ (fun h => h1 (d8 a b (Oil ⟨rfl, rfl⟩) h)) (fun h => h2 (e0 b a (Oir ⟨rfl, rfl⟩) h)) (fun h hm => h (c9 a
 hm)) (fun h hm => h (c9 b hm)) (fun h hm => h (d0 a hm)) (fun h hm => h (d0 b hm))).1 hs); ex by(ob ⟨h1, h2⟩ := d3 q hq
 b a c4.symm c6; ex (c5 q hq b a c4.symm c6 _ _ (fun h => h1 (d8 b a (Oir ⟨rfl, rfl⟩) h)) (fun h => h2 (e0 a b (Oil
 ⟨rfl, rfl⟩) h)) (fun h hm => h (c9 b hm)) (fun h hm => h (c9 a hm)) (fun h hm => h (d0 b hm)) (fun h hm => h (d0 a
 hm))).2 hs)); ex d6 a b c4 (k4 c4 M c1 d4 c8 (fun q hq h => d9 ⟨q, hq, h⟩) (s + 2) a b (Oil ⟨rfl, rfl⟩) hs))
private theorem t5 {c1 c2 : Nat} {c4 c3 : List (List Nat)}
  (d2 : ∀ x ∈ c4.flatten, x < c1) (d9 : ∀ y ∈ c3.flatten, y < c2) :
  let c5 : Fin c4.length → List (List Nat) := fun q => y9 c4[q.val] (shf (c1 + q.val * c2) c3)
  (∀ q, (c5 q).length = c3.length) ∧
  (∀ q r (hr : r < c3.length), (c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr) =
      match c4[q.val][r]? with
        | some x => c3[r].map (· + (c1 + q.val * c2)) ++ [x] | none => c3[r].map (· + (c1 + q.val * c2))) ∧
  (shuffleBlocks c1 c2 c4 c3).length = c4.length * c3.length ∧
  (∀ q z, z ∈ (c5 q).flatten → (z < c1 ∧ z ∈ c4[q.val]) ∨ (c1 + q.val * c2 ≤ z ∧ z < c1 + (q.val + 1) * c2)) ∧
  (∀ (k : Nat), k ≤ c4.length → (((lfr c4.length).take k).map c5).flatten.length = k * c3.length) ∧
  (∀ q r (hr : r < c3.length), ((c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr)).filter (fun z => decide (c1 ≤ z)) =
   c3[r].map (· + (c1 + q.val * c2))) ∧
  (∀ q z, c1 + q.val * c2 ≤ z → z < c1 + (q.val + 1) * c2 → ∀ q' : Fin c4.length, q' ≠ q → z ∉ (c5 q').flatten) := by
 it c5; hv c8 : ∀ q : Fin c4.length, (c5 q).length = c3.length := fun _ => by(sp [c5, y9, shiftBlocks])
 hv d4 : ∀ q r (hr : r < c3.length), (c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr) =
   match c4[q.val][r]? with
     | some x => c3[r].map (· + (c1 + q.val * c2)) ++ [x] | none => c3[r].map (· + (c1 + q.val * c2)) := fun _ _
    _ => by sp [c5, y9, shiftBlocks]
 hv d6 : (shuffleBlocks c1 c2 c4 c3).length = c4.length * c3.length := by(rw [shuffleBlocks, llF]; rw [show
  ((List.finRange c4.length).map fun q => (c5 q).length) = List.replicate c4.length c3.length from leg zP fun _ _
  _ => by(sp [c8]), r3])
 hv d3 : ∀ q z, z ∈ (c5 q).flatten → (z < c1 ∧ z ∈ c4[q.val]) ∨ (c1 + q.val * c2 ≤ z ∧ z < c1 + (q.val + 1) * c2) := fun
  q z hz => by
  rc lf1 hz with ⟨_, hb, c7⟩; rc lM1 hb with ⟨r, _, rfl⟩; hv hr : r.val < c3.length := by(simpa [shiftBlocks] using
   r.isLt); hv d1 : ∀ y ∈ (shf (c1 + q.val * c2) c3)[r.val]'r.isLt, c1 + q.val * c2 ≤ y ∧ y < c1 + (q.val + 1) *
   c2 := fun y hy => by(so [shiftBlocks, lgm, List.mem_map] at hy; rc hy with ⟨w, hw, rfl⟩; have := d9 w (lf2
   ⟨c3[r.val]'hr, zgm hr, hw⟩); have : (q.val + 1) * c2 = q.val * c2 + c2 := by(rg); om)
  cases ho : c4[q.val][r.val]? with
  | none => ex by(so [ho] at c7; ex Oir (d1 z c7))
  | some x => ex by(so [ho] at c7; rc la1 c7 with h1 | h2; ex Oir (d1 z h1); ex by(rw [lo1 h2]; hv d0 := lmgq ho; ex Oil
    ⟨d2 x (lf2 ⟨c4[q.val], zgm q.isLt, d0⟩), d0⟩))
 hv d5 : ∀ (k : Nat), k ≤ c4.length → (((lfr c4.length).take k).map c5).flatten.length = k * c3.length := fun k
  hk => by(rw [llfl, lmm]; rw [show (((List.finRange c4.length).take k).map (List.length ∘ c5)) = List.replicate k
  c3.length from leg by(sp [Nat.min_eq_left hk]) fun _ _ _ => by(sp [c8]), r3])
 hv d8 : ∀ q r (hr : r < c3.length), ((c5 q)[r]'by(sp [c5, y9, shiftBlocks]; ex hr)).filter (fun z => decide (c1 ≤ z)) =
  c3[r].map (· + (c1 + q.val * c2)) := fun q r hr => by
  rw [d4 q r hr]; hv c9 : ∀ y ∈ c3[r].map (· + (c1 + q.val * c2)), c1 ≤ y := fun y hy => by(rc lM1 hy with ⟨_, _, rfl⟩;
   om); hv c6 := List.filter_eq_self.mpr fun y hy => det (c9 y hy)
  cases ho : c4[q.val][r]? with
  | none => ex c6
  | some x => ex by(hv hxl := d2 x (lf2 ⟨c4[q.val], zgm q.isLt, lmgq ho⟩); so [lfia, c6, lFic, dte, show ¬ c1 ≤ x by om,
    ↓reduceIte, List.filter_nil, lan])
 hv d7 : ∀ q z, c1 + q.val * c2 ≤ z → z < c1 + (q.val + 1) * c2 → ∀ q' : Fin c4.length, q' ≠ q → z ∉ (c5
  q').flatten := fun q z h1 h2 q' hne hm => by(rc d3 q' z hm with ⟨_, _⟩ | ⟨_, _⟩; { om }; ex by(rc Nat.lt_or_gt_of_ne
  (fvnn hne) with hlt | hgt; ex by(have := zmr c2 (by om : q'.val + 1 ≤ q.val); om); ex by(have := zmr c2
  (by om : q.val + 1 ≤ q'.val); om))); ex ⟨c8, d4, d6, d3, d5, d8, d7⟩
private theorem c0 {c1 c3 : Nat} {c4 c2 : List (List Nat)} (e2 : indb c4) (e7 : ∀ x ∈ c4.flatten, x < c1) (e4 :
 NoBaBracketBa c2) (h5 : ∀ y ∈ c2.flatten, y < c3) : NoBaBracketBa (shuffleBlocks c1 c3 c4 c2) := by
 let d3 := shuffleBlocks c1 c3 c4 c2; let c6 : Fin c4.length → List (List Nat) := fun q => y9 c4[q.val] (shf (c1 + q.val
  * c3) c2); ob ⟨d0, h3, e9, _, h9, g2, g1⟩ := t5 e7 h5; it c7 d2 a b k1 c5; hv hbp : 1 ≤ c2.length := by(rw [e9] at d2;
  bn h0; have : c2.length = 0 := zO; rw [this, Nat.mul_zero] at d2; om); let q : Fin c4.length := ⟨c7 / c2.length,
  Nat.div_lt_of_lt_mul by(rw [e9, nmc] at d2; ex d2)⟩; let r : Nat := c7 % c2.length; hv hr : r <
  c2.length := Nat.mod_lt c7 zO; hv hiq : c7 = q.val * c2.length + r := by(have := Nat.div_add_mod c7 c2.length; dsimp
  [q, r]; rw [nmc]; om); hv e1 : d3 = (((lfr c4.length).take q.val).map c6).flatten ++ c6 q ++ (((lfr c4.length).drop
  (q.val + 1)).map c6).flatten := by(rw [show d3 = ((List.finRange c4.length).map c6).flatten
  from by dsimp [d3, shuffleBlocks]; rw [List.flatMap_def]]; (conv_lhs => rw [r9 c4.length q]); sp [List.map_append,
  lfa, laa]); hv d1 := h9 q.val (Nat.le_of_lt q.isLt); hv j3 : d3[c7] = (c6 q)[r]'by(rw [d0 q];
  ex hr) := by((conv_lhs => simp only [e1]); rw [List.getElem_append_left by(rw [lla, d1, d0 q]; om),
  List.getElem_append_right by(rw [d1]; om)]; congr 1; rw [d1]; om); hv e8 : d3.take c7 = (((lfr c4.length).take
  q.val).map c6).flatten ++ (c6 q).take r := by(rw [e1, List.take_append, List.take_append, d1, ltll by(rw [d1]; om),
  show c7 - q.val * c2.length = r by om, lla, d1, d0 q, show c7 - (q.val * c2.length + c2.length) = 0 by om]; simp);
  hv f1 : d3.drop (c7 + 1) = (c6 q).drop (r + 1) ++ (((lfr c4.length).drop (q.val + 1)).map c6).flatten := by(rw [e1,
  List.drop_append, List.drop_append, d1, List.drop_eq_nil_of_le by(rw [d1]; om), lna, show c7 + 1 - q.val * c2.length =
  r + 1 by om, lla, d1, d0 q, show c7 + 1 - (q.val * c2.length + c2.length) = 0 by om]; simp); rw [j3, h3 q r hr] at c5;
  hv e3 : ∀ y ∈ c2[r].map (· + (c1 + q.val * c3)), c1 + q.val * c3 ≤ y ∧ y < c1 + (q.val + 1) * c3 := fun y hy => by(rc
  lM1 hy with ⟨w, hw, rfl⟩; have := h5 w (lf2 ⟨c2[r], zgm hr, hw⟩); have : (q.val + 1) * c3 = q.val * c3 + c3 := by(rg);
  om)
 hv d8 : c1 + q.val * c3 ≤ a ∧ a < c1 + (q.val + 1) * c3 := by
   cases ho : c4[q.val][r]? with
   | none => ex by(rw [ho] at c5; ex e3 a (c5.subset zP))
   | some x =>
     rw [ho] at c5; rc ls1 c5 with ⟨u1, _, hu, c9, c8⟩; cases u1 with
     | nil => ex by(have := c8.length_le; rw [lna] at hu; rw [← hu] at this; simp at this)
     | cons z _ => ex by(rw [lca] at hu; ex e3 a (c9.subset ((lci hu.symm).1 ▸ lm0)))
 hv j0 : ∀ z, c1 + q.val * c3 ≤ z → z < c1 + (q.val + 1) * c3 → z ∉ ((((lfr c4.length).take q.val).map
  c6).flatten).flatten := fun z h1 h2 h => by(rc lf1 h with ⟨e6, hb, d9⟩; rc lf1 hb with ⟨c, hc, e5⟩; rc lM1 hc with
  ⟨q', hq', rfl⟩; rc lg1 hq' with ⟨i, hi, d5⟩; rw [llt, llfr] at hi; rw [lgt] at d5; ex g1 q z h1 h2 q' (fun
  e => by(have := cAg Fin.val d5; sp [e] at this; om)) (lf2 ⟨e6, e5, d9⟩)); hv f2 : ∀ z, c1 + q.val * c3 ≤ z → z < c1 +
  (q.val + 1) * c3 → z ∉ ((((lfr c4.length).drop (q.val + 1)).map c6).flatten).flatten := fun z h1 h2 h => by(rc lf1 h
  with ⟨e6, hb, d9⟩; rc lf1 hb with ⟨c, hc, e5⟩; rc lM1 hc with ⟨q', hq', rfl⟩; rc lg1 hq' with ⟨i, hi, d5⟩; rw [lld,
  llfr] at hi; rw [lgd] at d5; ex g1 q z h1 h2 q' (fun e => by(have := cAg Fin.val d5; sp [e] at this; om)) (lf2 ⟨e6,
  e5, d9⟩)); hv h7 := j0 a d8.1 d8.2; hv h6 := f2 a d8.1 d8.2; bc hbs : b < c1
 · hv d6 : ∀ (r' : Nat) (hr' : r' < c2.length), r' ≠ r → b ∉ (c6 q)[r']'by(rw [d0 q]; ex hr') := fun r' hr' hne hb => by
     rw [h3 q r' hr'] at hb; cases ho' : c4[q.val][r']? with
     | none => ex by(rw [ho'] at hb; rc lM1 hb with ⟨_, _, rfl⟩; om)
     | some y =>
      rw [ho'] at hb; rc la1 hb with h1 | h2; ex by(rc lM1 h1 with ⟨_, _, rfl⟩; om)
      · hv j6 := lo1 h2; cases ho : c4[q.val][r]? with
        | none => ex by(rw [ho] at c5; rc lM1 (c5.subset (by simp : b ∈ [a, b])) with ⟨_, _, he⟩; om)
        | some x => ex by(rw [ho] at c5; hv h8 : y = x := by(rw [← j6]; rc la1 (c5.subset (by simp : b ∈ [a, b])) with
          h1' | h2'; { rc lM1 h1' with ⟨_, _, he⟩; om }; { ex lo1 h2' }); have := (lnj (e2 _ (zgm q.isLt))).mp
          ((List.getElem?_eq_some_iff.mp ho').2.trans (h8.trans (List.getElem?_eq_some_iff.mp ho).2.symm)); ex hne zO)
   hv j7 : b ∉ ((c6 q).take r).flatten := fun h => by(rc lf1 h with ⟨_, hb, d7⟩; rc lg1 hb with ⟨r', hr', rfl⟩; rw [llt,
    d0 q] at hr'; rw [lgt] at d7; ex d6 r' zO zO d7); hv j9 : b ∉ ((c6 q).drop (r + 1)).flatten := fun h => by(rc lf1 h
    with ⟨_, hb, d7⟩; rc lg1 hb with ⟨r', hr', rfl⟩; rw [lld, d0 q] at hr'; rw [lgd] at d7; ex d6 (r + 1 + r') zO zO
    d7); rw [e8, f1, lfa, lfa]; cn
   · it hs; rc ls1 hs with ⟨u1, _, hu, c9, c8⟩; cases u1 with
     | nil => ex by(rw [lna] at hu; ex j7 (c8.subset (hu ▸ by simp)))
     | cons _ _ => ex by(rw [lca] at hu; ex h7 (c9.subset ((lci hu.symm).1 ▸ lm0)))
   · it hs; rc ls1 hs with ⟨u1, _, hu, c9, c8⟩; cases u1 with
     | nil => ex by(rw [lna] at hu; ex h6 (c8.subset (hu ▸ by simp)))
     | cons _ _ => ex by(rw [lca] at hu; ex j9 (c9.subset ((lci hu.symm).1 ▸ lm0)))
 · hv d4 := (u6 (c1 + q.val * c3) c2).2.2.2.2.2.1 e4
   hv e0 : ([a, b] : List Nat).Sublist ((shf (c1 + q.val * c3) c2)[r]'by(sp [shiftBlocks]; ex hr)) := by
     cases ho : c4[q.val][r]? with
     | none => ex by(rw [ho] at c5; simpa [shiftBlocks] using c5)
     | some x =>
      rw [ho] at c5; hv hxl := e7 x (lf2 ⟨c4[q.val], zgm q.isLt, lmgq ho⟩)
      rc ls1 c5 with ⟨u1, u2, hu, c9, c8⟩; cases u2 with
      | nil => ex by(rw [lan] at hu; simpa [shiftBlocks, hu] using c9)
      | cons y _ => ex by(hv hyx : y = x := by(simpa using c8.subset lm0); have : y = a ∨ y = b := by(simpa using (hu ▸
        zmar u1 lm0 : y ∈ [a, b])); rc this with rfl | rfl <;> om)
   ob ⟨j2, j1⟩ := d4 r by(sp [shiftBlocks, hr]) a b k1 e0; hv j4 : ((c6 q).take r).flatten.filter (fun z => decide (c1 ≤
    z)) = ((shf (c1 + q.val * c3) c2).take r).flatten := by(rw [← mff]; congr 1; apply leg by(rw [llm, llt, llt, d0 q];
    sp [shiftBlocks]); intro i hi _; rw [llm, llt, d0 q] at hi; rw [lgm, lgt, lgt]; simpa [c6, shiftBlocks] using g2 q i
    zO); hv j5 : ((c6 q).drop (r + 1)).flatten.filter (fun z => decide (c1 ≤ z)) = ((shf (c1 + q.val * c3) c2).drop (r +
    1)).flatten := by(rw [← mff]; congr 1; apply leg by(rw [llm, lld, lld, d0 q]; sp [shiftBlocks]); intro i hi _; rw
    [llm, lld, d0 q] at hi; rw [lgm, lgd, lgd]; simpa [c6, shiftBlocks] using g2 q (r + 1 + i) zO); hv h4 : c1 + q.val *
    c3 ≤ b ∧ b < c1 + (q.val + 1) * c3 := by(so [shiftBlocks, lgm] at e0; ex e3 b (e0.subset zP)); hv j8 := f2 b h4.1
    h4.2; rw [e8, f1, lfa, lfa]; cn
   · it hs; rc ls1 hs with ⟨u1, _, hu, c9, c8⟩; cases u1 with
     | nil => ex by(rw [lna] at hu; hv hf := (hu ▸ c8).filter (fun z => decide (c1 ≤ z)); rw [j4] at hf; sp [show c1 ≤
       a by om, show c1 ≤ b by om] at hf; ex j2 hf)
     | cons _ _ => ex by(rw [lca] at hu; ex h7 (c9.subset ((lci hu.symm).1 ▸ lm0)))
   · it hs; rc ls1 hs with ⟨_, u2, hu, c9, c8⟩; cases u2 with
     | nil => ex by(rw [lan] at hu; hv hf := (hu ▸ c9).filter (fun z => decide (c1 ≤ z)); rw [j5] at hf; sp [show c1 ≤
       a by om, show c1 ≤ b by om] at hf; ex j1 hf)
     | cons z _ => ex by(have : z = b ∨ z = a := by(simpa using (hu ▸ zmar _ lm0 : z ∈ [b, a])); rc this with rfl | rfl;
       { ex j8 (c8.subset lm0) }; { ex h6 (c8.subset lm0) })
private theorem m4 {s c2 c3 μ : Nat} (hs : 4 ≤ s) {c1 c4 : List (List Nat)} (d3 : indb c1) (d6 : iaf s c1.flatten) (e4 :
 ∀ x ∈ c1.flatten, x < c2) (d4 : ∀ β ∈ c1, β.length ≤ c4.length) (d5 : ∀ x < c2, c1.flatten.count x = μ) (f2 : indb c4)
 (e3 : iaf s c4.flatten) (g1 : NoBaBracketBa c4) (j8 : ∀ y ∈ c4.flatten, y < c3) (e2 : ∀ y < c3, c4.flatten.count y =
 μ) :
  let c6 := shuffleBlocks c2 c3 c1 c4
  c6.length = c1.length * c4.length ∧ indb c6 ∧ iaf s c6.flatten ∧ NoBaBracketBa c6 ∧ (∀ z ∈ c6.flatten, z < c2 +
   c1.length * c3) ∧ (∀ z < c2 + c1.length * c3, c6.flatten.count z = μ) ∧ (∀ w, (∀ b ∈ c4, b.length = w) → (∀ β ∈ c1,
   β.length = c4.length) → ∀ b ∈ c6, b.length = w + 1) ∧ (∀ w, (∀ b ∈ c4, b.length ≤ w) → ∀ b ∈ c6, b.length ≤ w +
   1) := by
 let c6 := shuffleBlocks c2 c3 c1 c4;
 let c5 : Fin c1.length → List (List Nat) := fun q => y9 c1[q.val] (shf (c2 + q.val * c3) c4);
 ob ⟨j6, _, n9, j5, _, p0, j3⟩ := t5 e4 j8; hv d0 : c6 = (lfr c1.length).flatMap c5 := rfl
 hv d9 : ∀ q : Fin c1.length, (c5 q).flatten.filter (fun z => decide (z < c2)) = c1[q.val] := fun q => by
  hv p2 : (c5 q).flatten.filter (fun z => decide (z < c2)) = ((lfr c4.length).map fun
   r => match c1[q.val][r.val]? with | some x => [x] | none => []).flatten := by
   dsimp [c5, y9]; rw [← mff]; congr 1; apply leg by(sp [shiftBlocks]); intro i _ hi2; hv hi : i < c4.length := by(simpa
    using hi2); so [lgm, List.getElem_finRange, Fin.val_cast]; hv j2 : ((shf (c2 + q.val * c3) c4)[i]'by(sp
    [shiftBlocks]; ex hi)).filter (fun z => decide (z < c2)) = [] := by(rw [List.filter_eq_nil_iff]; it z hz;
    so [shiftBlocks, lgm, List.mem_map] at hz; rc hz with ⟨_, _, rfl⟩; simp; om)
   cases ho : c1[q.val][i]? with
   | none => simpa only [ho] using j2
   | some x => ex by(hv h8 := e4 x (lf2 ⟨c1[q.val], zgm q.isLt, lmgq ho⟩); sp [lfia, j2, h8])
  rw [p2]
  hv e6 : ∀ (l : List Nat) (m : Nat), l.length ≤ m → ((lfr m).map fun
   r => match l[r.val]? with | some x => [x] | none => []).flatten = l := fun l m hlm => by
   induction m generalizing l with | zero => rw [List.eq_nil_of_length_eq_zero (l := l) zO]; rfl | succ m ih =>
    cases l with
    | nil => ex by(rw [lfrs]; so [lmc, lmm, lfc]; ex ih [] (Nat.zero_le _))
    | cons x xs => ex by(rw [lfrs]; so [lmc, lmm, lfc, Fin.val_zero, List.getElem?_cons_zero, List.singleton_append,
      Function.comp_def, Fin.val_succ, List.getElem?_cons_succ]; ex cAg (x :: ·) (ih xs by(simpa using hlm)))
  ex e6 c1[q.val] c4.length (d4 _ (zgm q.isLt))
 hv j4 : c6.flatten.filter (fun z => decide (z < c2)) = c1.flatten := by(rw [d0, fmf, lfiF]; rw [show (List.finRange
  c1.length).flatMap (fun q => (c5 q).flatten.filter fun z => decide (z < c2)) = (List.finRange c1.length).flatMap fun
  q => c1[q.val] from by congr 1; funext q; ex d9 q, List.flatMap_def, mgfr]); hv e0 : ∀ q : Fin c1.length, (c5
  q).flatten.filter (fun z => decide (c2 ≤ z)) = (shf (c2 + q.val * c3) c4).flatten := fun q => by(rw [← mff]; congr 1;
  apply leg by(rw [llm, j6 q]; sp [shiftBlocks]); intro i hi _; rw [llm, j6 q] at hi; so [shiftBlocks, lgm]; ex p0 q i
  hi)
 hv e8 : indb c6 := fun b hb => by
  rc lF1 hb with ⟨q, _, e1⟩; rc lM1 e1 with ⟨r, _, rfl⟩; hv j1 := (u6 (c2 + q.val * c3) c4).2.2.2.1 f2 _ (zgm r.isLt)
  cases ho : c1[q.val][r.val]? with | none => ex j1 | some x =>
   hv h8 := e4 x (lf2 ⟨c1[q.val], zgm q.isLt, lmgq ho⟩); rf List.nodup_append.mpr ⟨j1, List.nodup_singleton x, fun y hy
    z hz => ?_⟩; rc lo1 hz with rfl; so [shiftBlocks, lgm, List.mem_map] at hy; rc hy with ⟨_, _, rfl⟩; om
 hv c8 : ∀ (z : Nat) (qz : Fin c1.length), ¬ z < c2 → z ∈ (c5 qz).flatten → ∀ q : Fin c1.length, z ∈ (c5 q).flatten → q
  = qz := fun z qz hz hqz q hq => by(hv r1 := (j5 qz z hqz).resolve_left fun h => hz h.1; bn e9; ex j3 qz z r1.1 r1.2 q
  e9 hq)
 hv d7 : iaf s c6.flatten := fun a b hab hsub => by
  hv d8 : ∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → u < c2 → ¬ v < c2 → False := fun u v huv hu hv => by
   hv j0 : v ∈ c6.flatten := hsub.subset by(rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> sp [altWord]); rw [d0, fmf] at j0;
    rc lF1 j0 with ⟨q₀, _, hvq₀⟩; hv h9 := c8 v q₀ hv hvq₀; hv huc : (c5 q₀).flatten.count u ≤ 1 := by(rw [show (c5
    q₀).flatten.count u = ((c5 q₀).flatten.filter fun z => decide (z < c2)).count u from by rw [lcfi]; sp [hu], d9 q₀];
    ex ln1 (d3 _ (zgm q₀.isLt)) u); hv n6 : c6.flatten = ((lfr c1.length).take q₀.val |>.flatMap fun q => (c5
    q).flatten) ++ (c5 q₀).flatten ++ ((lfr c1.length).drop (q₀.val + 1) |>.flatMap fun q => (c5 q).flatten) := by(rw
    [d0, fmf]; (conv_lhs => rw [r9 c1.length q₀]); sp [lFma, lFmc, laa]); hv n2 : v ∉ ((lfr c1.length).take
    q₀.val |>.flatMap fun q => (c5 q).flatten) := fun h => by(rc lF1 h with ⟨q, hq, hvq⟩; hv e7 := h9 q hvq; sb e7;
    rc lg1 hq with ⟨i, hi, he⟩; rw [llt, llfr] at hi; rw [lgt] at he; have := cAg Fin.val he; simp at this; om);
    hv hvq : v ∉ ((lfr c1.length).drop (q₀.val + 1) |>.flatMap fun q => (c5 q).flatten) := fun h => by(rc lF1 h with ⟨q,
    hq, hvq⟩; hv e7 := h9 q hvq; sb e7; rc lg1 hq with ⟨i, hi, he⟩; rw [lld, llfr] at hi; rw [lgd] at he; have := cAg
    Fin.val he; simp at this; om); hv h6 : (aw a b 6).Sublist c6.flatten := by(rw [show s + 2 = 6 + (s - 4) by om]
    at hsub; ex (asa a b 6 (s - 4)).trans hsub); rw [n6] at h6; rc ls1 h6 with ⟨h4, w3, c7, p5, h3⟩; rc ls1 p5 with ⟨w1,
    w2, c9, h1, h2⟩; hv d2 : v ∉ w1 := fun hm => n2 (h1.subset hm); hv d1 : v ∉ w3 := fun hm => hvq (h3.subset hm);
    hv g2 : aw a b 6 = [a, b, a, b, a, b] := rfl
   hv hw13 : w1.count u + w3.count u ≤ 1 := by
    rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · hv hl1 : w1.length ≤ 1 := by cases w1 with
      | nil => simp
      | cons _ xs => cases xs with
      | nil => simp
      | cons _ _ =>
       exfalso; rw [c9, lca, lca, g2] at c7; rc lci c7 with ⟨_, h'⟩; rc lci h' with ⟨rfl, _⟩; ex d2 (lm1 _ lm0)
      hv p3 : w3 = [] := lz0 (by
       cases w3 with | nil => rfl | cons x xs => {
       exfalso; hv hl : (h4 ++ x :: xs).getLast? = some v := by(rw [← c7]; rfl); rw [List.getLast?_append_of_ne_nil h4
         (List.cons_ne_nil x xs)] at hl; ex d1 (List.mem_of_getLast? hl) }); sb p3; have := List.count_le_length
       (a := u) (l := w1); simp; om
    · hv p4 : w1 = [] := by cases w1 with
      | nil => rfl
      | cons _ _ => exfalso; rw [c9, lca, g2] at c7; ex d2 ((lci c7).1 ▸ lm0)
      hv hl3 : w3.length ≤ 1 := by cases w3 with | nil => simp | cons x xs => cases xs with | nil => simp | cons y ys =>
       exfalso; hv hr := cAg List.reverse c7; rw [lra, show (altWord v u 6).reverse = [u, v, u, v, u, v] from rfl] at hr
       cases he : (x :: y :: ys).reverse with
       | nil => simp at he
       | cons _ zs => cases zs with
       | nil => have := cAg lln he; simp at this
       | cons _ _ =>
        rw [he, lca, lca] at hr; rc lci hr with ⟨_, h'⟩; rc lci h' with ⟨n1, _⟩; ex d1 (lr1 (n1 ▸ he ▸ lm1 _ lm0))
      sb p4; have := List.count_le_length (a := u) (l := w3); simp; om
   hv hc3 : w1.count u + w2.count u + w3.count u = 3 := by(rw [← lcp, ← lcp, ← c9, ← c7, g2]; rc huv with ⟨rfl,
    rfl⟩ | ⟨rfl, rfl⟩ <;> sp [hab, hab.symm]); have := h2.count_le u; om
  bc ha : a < c2 <;> bc hb : b < c2; ex by(hv hf := hsub.filter (fun z => decide (z < c2)); rw [j4,
   List.filter_eq_self.mpr fun z hz => det ((mem_altWord hz).elim (· ▸ ha) (· ▸ hb))] at hf; ex d6 a b hab hf); ex d8 a
   b (Oil ⟨rfl, rfl⟩) ha hb; ex d8 b a (Oir ⟨rfl, rfl⟩) hb ha; ex by(hv j9 : a ∈ c6.flatten := hsub.subset by(sp
   [altWord]); hv j7 : b ∈ c6.flatten := hsub.subset by(sp [altWord]); rw [d0, fmf] at j9 j7 hsub; rc lF1 j9 with ⟨qa,
   _, n8⟩; rc lF1 j7 with ⟨qb, _, n7⟩; hv n3 := unique_slice_altWord_sublist (m := c1.length) (by om : 3 ≤ s + 2)
   (H := fun q => (c5 q).flatten) (u := a) (v := b) (q_u := qa) (q_v := qb) (c8 a qa ha n8) (c8 b qb hb n7) hsub;
   hv hf := n3.2.filter (fun z => decide (c2 ≤ z)); rw [e0 qa, List.filter_eq_self.mpr fun z hz => det ((mem_altWord
   hz).elim (fun _ => by(om)) (fun _ => by(om)))] at hf; ex (u6 (c2 + qa.val * c3) c4).2.2.2.2.1 s e3 a b hab hf)
 rf ⟨n9, e8, d7, c0 d3 e4 g1 j8, ?_, ?_, ?_, ?_⟩; ex by(it z hz; change z ∈ c6.flatten at hz; rw [d0, fmf] at hz; rc lF1
  hz with ⟨q, _, k1⟩; rc j5 q z k1 with ⟨h1, _⟩ | ⟨_, h2⟩; { om };
  { have : (q.val + 1) * c3 ≤ c1.length * c3 := zmr c3 zO; om }); ex by(it z hz; bc h5 : z < c2; ex by(rw [show
  c6.flatten.count z = (c6.flatten.filter fun y => decide (y < c2)).count z from by rw [lcfi]; sp [h5], j4]; ex d5 z
  h5); ex by(hv hNp : 1 ≤ c3 := by(bn h0; have : c3 = 0 := zO; rw [this, Nat.mul_zero] at hz; om); let q : Fin
  c1.length := ⟨(z - c2) / c3, Nat.div_lt_of_lt_mul by(rw [nmc]; om)⟩; let y : Nat := (z - c2) % c3; hv n0 : y <
  c3 := Nat.mod_lt _ zO; hv k2 : z = y + (c2 + q.val * c3) := by(have := Nat.div_add_mod (z - c2) c3; dsimp [q, y]; rw
  [nmc] at this; om); hv h7 : c2 + q.val * c3 ≤ z ∧ z < c2 + (q.val + 1) * c3 := by(have : (q.val + 1) * c3 = q.val * c3
  + c3 := by(rg); om); hv p1 : (c5 q).flatten.count z = μ := by(rw [show (c5 q).flatten.count z = ((c5 q).flatten.filter
  fun w => decide (c2 ≤ w)).count z from by rw [lcfi]; sp [show c2 ≤ z by om], e0 q, k2, (u6 (c2 + q.val * c3)
  c4).2.2.2.2.2.2.1 y]; ex e2 y n0); change c6.flatten.count z = μ; rw [d0, fmf, r5]; hv n4 : (lfr c1.length).toFinset =
  fsu := by(ext x; simp); rw [← List.sum_toFinset _ (lnfr _), n4, fses q (fun q' _ e9 => lcz (j3 q z h7.1 h7.2 q' e9))
  (fun h => absurd (fmu q) h)]; ex p1)); ex by(it w f1 n5 b hb; rc lF1 hb with ⟨q, _, e1⟩; rc lM1 e1 with ⟨r, _, rfl⟩;
  hv e5 : r.val < c4.length := by(simpa [shiftBlocks] using r.isLt); have := n5 _ (zgm q.isLt); rw [lgqg
  (by om : r.val < c1[q.val].length)]; sp [shiftBlocks, f1 _ (zgm e5)]); ex by(it w f1 b hb; rc lF1 hb with ⟨q, _, e1⟩;
  rc lM1 e1 with ⟨r, _, rfl⟩; hv e5 : r.val < c4.length := by(simpa [shiftBlocks] using r.isLt); have := f1 _ (zgm e5);
  cases c1[q.val][r.val]? <;> (sp [shiftBlocks]; om))
private theorem b0 {α : Type*} [DecidableEq α] : ∀ B : List (List α), indb B → B.flatten.length ≤ (cma B.flatten).length
 + (B.length - 1) := by
 hv hm : ∀ (u v : List α), IsAdjFree u → u.length + (cma v).length ≤ (cma (u ++ v)).length + 1 := fun u => by
  induction u with | nil => intros; simp | cons x xs ih => it v ha; cases xs with
   | nil =>
     so [List.singleton_append, List.length_singleton]; cases v with
     | nil => sp [compressAdj]
     | cons y ys => bc h : x = y; { sb h; sp [compressAdj]; om }; { sp [compressAdj, h]; om }
   | cons y ys => ex by(rc List.isChain_cons_cons.mp ha with ⟨c2, hr⟩; have := ih v hr; so [lca, compressAdj, c2,
     ↓reduceIte, llc] at this ⊢; om)
 it B; induction B with | nil => intro _; sp [compressAdj] | cons b bs ih =>
  it c1; hv hb := IsAdjFree.of_nodup (c1 b lm0); cases bs with
  | nil => ex by(so [lfc, List.flatten_nil, lan, List.length_singleton, Nat.sub_self, Nat.add_zero]; rw
    [compressAdj_eq_self_of_isAdjFree hb])
  | cons c cs => ex by(have := ih fun d hd => c1 d (lm1 b hd); have := hm b (c :: cs).flatten hb; so [lfc, lla, llc]
    at *; om)
private theorem o4 {L : List Nat} {N : Nat} (c4 : ∀ x ∈ L, x < N) (hm : ∀ x < N, x ∈ L) : (fao L).length = N := by(ob
 ⟨c3, c1⟩ := s7 L; hv c2 : (fao L).toFinset = Finset.range N := by(ext x; so [List.mem_toFinset, Finset.mem_range, c1];
 ex ⟨c4 x, hm x⟩); rw [← List.toFinset_card_of_nodup c3, c2, Finset.card_range])
private theorem r0 {N c : Nat} {L : List Nat} (ha : ∀ x ∈ L, x < N) (hc : ∀ x < N, L.count x = c) : L.length = N *
 c := by
 hv hs : ∀ l : List Nat, (∀ x ∈ l, x < N) → l.length = ∑ x ∈ Finset.range N, l.count x := fun l => by
  induction l with
  | nil => ex by(intros; simp)
  | cons a as ih => ex by(it hl; hv c1 : (∑ x ∈ Finset.range N, (a :: as).count x) = (∑ x ∈ Finset.range N, as.count x)
    + ∑ x ∈ Finset.range N, if a = x then 1 else 0 := by(rw [← fsa]; ex fsc rfl fun x _ => by(bc h : a = x <;> sp [h]));
    rw [llc, c1, ← ih fun y hy => hl y (lm1 a hy), fses a (fun _ _ h => by(sp [h.symm])) (fun h => absurd
    (Finset.mem_range.mpr (hl a lm0)) h)]; simp)
 rw [hs L ha, fsc rfl fun x hx => hc x (Finset.mem_range.mp hx)]; simp
private theorem g4 (m : Nat) : (baseS2 m).length = 2 ∧ indb (baseS2 m) ∧ iaf 2 (baseS2 m).flatten ∧ (∀ b ∈ baseS2 m,
 b.length = m) ∧ (∀ x ∈ (baseS2 m).flatten, x < m) ∧ (∀ x < m, (baseS2 m).flatten.count x = 2) := by
 hv c3 : (baseS2 m).flatten = lrg m ++ (lrg m).reverse := by(sp [baseS2]); rf ⟨rfl, fun b hb => by(so [baseS2,
  List.mem_cons, List.not_mem_nil, or_false] at hb; rc hb with rfl | rfl; { ex lnr };
  { ex List.nodup_reverse.mpr lnr }), ?_, fun b hb => by(so [baseS2, List.mem_cons, List.not_mem_nil, or_false] at hb;
  rc hb with rfl | rfl <;> simp), fun x hx => by(rw [c3, lma, lmr, List.mem_range] at hx; rc hx with h | h <;> ex h),
  fun x hx => by(rw [c3, lcp, List.count_reverse]; have := ln1 (List.nodup_range (n := m)) x;
  have := List.count_pos_iff.mpr (List.mem_range.mpr hx); om)⟩; it a b hab hs; rw [c3] at hs
 hv c8 : ∀ {x y : Nat}, ([x, y] : List Nat).Sublist (lrg m) → x < y := fun {x y} h => by
  hv hp : ∀ k, ([x, y] : List Nat).Sublist (lrg k) → x < y := fun k => by
   induction k with | zero => it h; simp at h | succ k ih =>
    it h; rw [List.range_succ] at h; rc ls1 h with ⟨u1, u2, hu, c7, c6⟩; cases u2 with
    | nil => ex by(rw [lan] at hu; ex ih (hu ▸ c7))
    | cons z zs =>
     hv c9 : zs = [] := lz0 by(have := c6.length_le; so [llc, List.length_nil] at this; om); sb c9; hv d0 : z =
      k := by(simpa using c6.subset lm0); rw [d0] at hu
     cases u1 with
     | nil => simp at hu
     | cons w ws => cases ws with
     | nil => simp at hu; have : x ∈ [w] := List.mem_singleton.mpr hu.1; have := List.mem_range.mp (c7.subset this); om
     | cons _ _ => have := cAg lln hu; simp at this
  ex hp m h
 hv d1 : ∀ {x y : Nat}, ([x, y] : List Nat).Sublist (lrg m).reverse → y < x := fun h => by(hv hr := h.reverse; rw
  [List.reverse_reverse] at hr; ex c8 by(simpa using hr)); rc ls1 hs with ⟨w1, w2, hw, c5, c4⟩; hv hsum : w1.length +
  w2.length = 4 := by(have := cAg lln hw; rw [lla, altWord_length] at this; ex this.symm); hv c2 : ∀ (l : List Nat) x y,
  l.Nodup → ¬ (aw x y 3).Sublist l := fun l x y hnd h => by(hv h1 := h.count_le x; hv h2 := ln1 hnd x; so [altWord,
  List.count_cons_self, List.count_cons, List.count_nil] at h1; om); hv hl1 : w1.length ≤ 2 := by(bn hg; apply c2 (lrg
  m) a b lnr; rf List.Sublist.trans ?_ c5; rc (by om : w1.length = 3 ∨ w1.length = 4) with h3 | h4; ex by(hv c1 : aw a b
  (2 + 2) = aw a b 3 ++ [b] := rfl; rw [(List.append_inj (hw.symm.trans c1) by(sp [altWord, h3])).1]); ex by(have : w2 =
  [] := lz0 zO; sb this; rw [lan] at hw; rw [← hw]; ex asa a b 3 1)); hv hl2 : w2.length ≤ 2 := by(bn hg; apply c2 (lrg
  m).reverse b a (List.nodup_reverse.mpr lnr); rf List.Sublist.trans ?_ c4; rc (by om : w2.length = 3 ∨ w2.length = 4)
  with h3 | h4; ex by(hv c1 : aw a b (2 + 2) = [a] ++ aw b a 3 := rfl; rw [(List.append_inj (hw.symm.trans c1) zS).2]);
  ex by(have : w1 = [] := lz0 zO; sb this; rw [lna] at hw; rw [← hw]; ex lcs a (aw b a 3))); hv c1 : aw a b (2 + 2) =
  [a, b] ++ [a, b] := rfl; have ⟨e1, e2⟩ := List.append_inj (hw.symm.trans c1) zS; have := c8 (e1 ▸ c5); have := d1 (e2
  ▸ c4); om
private theorem b8 {z Q : Nat} (hz : 1 ≤ z) : let M := z * Q
  (chunkedS2 z M).length = 2 * Q ∧ indb (chunkedS2 z M) ∧ (chunkedS2 z M).flatten = (baseS2 M).flatten ∧ (∀ b ∈
   chunkedS2 z M, b.length ≤ z) := by
 let M := z * Q; hv h1 := y3 hz (lrg M); hv h2 := y3 hz (lrg M).reverse; hv c4 : (x5 z M).length = Q := by(unfold x5;
  sp [M, Nat.mul_div_cancel_left Q (by om : 0 < z), Nat.mul_mod_right z Q]); hv c6 : (chunkList z (lrg M)).length =
  Q := by(simpa [c4] using cAg lln h1.2.1); hv c5 : (chunkList z (lrg M).reverse).length = Q := by(simpa [c4] using cAg
  lln h2.2.1); hv c3 : ∀ {L : List (List Nat)} {b : List Nat}, b ∈ L → b.Sublist L.flatten := fun hb => by(rc
  List.mem_iff_append.mp hb with ⟨_, _, hl⟩; rw [hl, lfa, lfc]; ex (zsal _ _).trans (zsar _ _)); rf ⟨by(dsimp
  [chunkedS2]; rw [lla, c6, c5]; rg), fun b hb => by(unfold chunkedS2 at hb; rc la1 hb with c2 | c1;
  { ex List.nodup_range.sublist (h1.1 ▸ c3 c2) }; { ex (List.nodup_reverse.mpr lnr).sublist (h2.1 ▸ c3 c1) }), by(dsimp
  [chunkedS2, baseS2]; rw [lfa, h1.1, h2.1]; sp [M]), fun b hb => by(unfold chunkedS2 at hb; rc la1 hb with c2 | c1;
  { ex (h1.2.2.1 b c2).2 }; { ex (h2.2.2.1 b c1).2 })⟩
private theorem r6 (μ : Nat) :
  let S := lrp μ [0]
  S.length = μ ∧ indb S ∧ (∀ s, iaf s S.flatten) ∧ NoBaBracketBa S ∧ (∀ b ∈ S, b.length = 1) ∧ (∀ x ∈ S.flatten, x < 1)
   ∧ (∀ x < 1, S.flatten.count x = μ) := by
 hv hfl : (lrp μ [0]).flatten = lrp μ 0 := by induction μ with | zero => rfl | succ n ih => sp [List.replicate_succ, ih]
 rf ⟨List.length_replicate, fun b hb => by(rw [(lmrp hb).2]; ex List.nodup_singleton 0), fun s a b hab hs => by(rw [hfl]
  at hs; ex hab (((lmrp (hs.subset by(sp [altWord]))).2).trans ((lmrp (hs.subset by(sp [altWord]))).2).symm)), fun i hi
  _ _ _ hs => by(rw [List.getElem_replicate] at hs; have := hs.length_le; simp at this), fun b hb => by(rw [(lmrp
  hb).2]; rfl), fun x hx => by(rw [hfl] at hx; rw [(lmrp hx).2]; om), fun x hx => by(have : x = 0 := zO; sb this; rw
  [hfl, List.count_replicate]; simp)⟩
/-- Nivasch (2010) §7 full structural invariant for `nivEven t k m`: blocked, `IsAltFree (2t+2)`, counts & ratio. -/
theorem nivEven_props : ∀ (t k m : Nat), 1 ≤ m →
   let S := nivEven t k m
   let B := (nivEvenBN t k m).1
   let N := (nivEvenBN t k m).2
   S.length = B ∧ 1 ≤ B ∧ 1 ≤ N ∧ IsNodupBlocked S ∧ IsAltFree (2 * t + 2) S.flatten ∧ (1 ≤ t → NoBaBracketBa S) ∧ (∀ b
    ∈ S, b.length = m) ∧ (∀ x ∈ S.flatten, x < N) ∧ (∀ x < N, S.flatten.count x = 2 ^ Nat.choose k t) ∧ 2 ^ Nat.choose k
    t * N = m * B ∧ (t = 1 → 2 ^ k ∣ B)
 | 0, k, m, hm => by(so [nivEven, nivEvenBN]; ob ⟨hl, hnd, ha, hw, hap, hc⟩ := g4 m; ex ⟨hl, by(om), hm, hnd, ha, fun
   h => by(om), hw, hap, fun x hx => by(simpa [Nat.choose_zero_right] using hc x hx), by(sp [Nat.choose_zero_right];
   rg), fun h => by(om)⟩)
 | t + 1, 0, m, hm => by
  so [nivEven, nivEvenBN]
  rf ⟨rfl, le_refl 1, hm, fun b hb => by(rw [lo1 hb]; ex lnr), fun a b _ hs => by
        so [List.flatten_singleton] at hs; hv h3 := by(rw [show 2 * (t + 1) + 2 + 2 = 3 + (2 * t + 3) by om] at hs;
         ex (asa a b 3 (2 * t + 3)).trans hs); have := h3.count_le a; so [altWord, List.count_cons, beq_self_eq_true,
         bie] at this
        have := ln1 (List.nodup_range (n := m)) a; split_ifs at * <;> om,
      fun _ i hi _ _ _ _ => by(so [List.length_singleton] at hi; have : i = 0 := zO; sb this; simp),
      fun b hb => by(rw [lo1 hb]; simp), fun x hx => by(simpa using hx),
      fun x hx => by(so [List.flatten_singleton, Nat.choose_zero_succ, Nat.pow_zero]; have := ln1 (List.nodup_range
       (n := m)) x; have := List.count_pos_iff.mpr (List.mem_range.mpr hx); om),
      by sp [Nat.choose_zero_succ], fun _ => by(simp)⟩
 | _ + 1, _ + 1, 0, hm => by(om)
 | t + 1, k + 1, 1, _ => by(let μ := 2 ^ nch (k + 1) (t + 1); ob ⟨hl, hnd, ha, hnb, hw, hap, hc⟩ := r6 μ; so [nivEven,
   nivEvenBN]; ex ⟨hl, zop _ 2 zO, le_refl 1, hnd, ha _, fun _ => hnb, hw, hap, hc, by(simp), fun ht => by(have : t =
   0 := zO; sb this; sp [nc1])⟩)
 | t + 1, k + 1, m + 2, _ => by
  ob ⟨h0l, h0Bp, h0Np, h0nd, h0a, h0nb, h0w, h0ap, h0c, h0r, _⟩ := nivEven_props (t + 1) (k + 1) (m + 1) zO; let
   S0 := nivEven (t + 1) (k + 1) (m + 1); let f := (nbn (t + 1) (k + 1) (m + 1)).1; let N0 := (nbn (t + 1) (k + 1) (m +
   1)).2; ob ⟨hml, hmBp, hmNp, hmnd, hma, _, hmw, hmap, hmc, hmr, _⟩ := nivEven_props t k f h0Bp; let Smid := nivEven t
   k f; let Bmid := (nbn t k f).1; let g := (nbn t k f).2; ob ⟨htl, htBp, htNp, htnd, hta, htnb, htw, htap, htc, htr,
   htd⟩ := nivEven_props (t + 1) k g hmNp; let Stop := nivEven (t + 1) k g; let Btop := (nbn (t + 1) k g).1; let
   Ntop := (nbn (t + 1) k g).2; let Ssub := composeBlocks Stop Smid; hv hol : (fao Smid.flatten).length = g := o4 hmap
   fun x hx => List.count_pos_iff.mp by(rw [hmc x hx]; ex npp zO); hv hmcm : ∀ x ∈ Smid.flatten, Smid.flatten.count x =
   2 ^ nch k t := fun x hx => hmc x (hmap x hx); hv hpmu : 2 ^ nch k (t + 1) * 2 ^ nch k t = 2 ^ nch (k + 1) (t +
   1) := by(rw [← npa]; congr 1; have := ncs k t; so [nsa] at this; om); hv c5 : Ssub.length = Btop * Bmid := by(dsimp
   [Ssub, composeBlocks]; rw [llF]; hv hmap : (Stop.map fun β => (sbl β Smid).length) = lrp Btop Bmid := by(apply leg
   by(rw [llm, List.length_replicate, htl]); intro i hi _; hv hi' : i < Stop.length := by(simpa using hi); so [lgm,
   List.getElem_replicate]; ex (v8 (htnd _ (zgm hi')) by(rw [htw _ (zgm hi'), hol])).1.trans hml); rw [hmap, r3]);
   hv c4 : indb Ssub := fun b hb => by(rc lF1 hb with ⟨β, hβ, hbβ⟩; ex (v8 (htnd β hβ) by(rw [htw β hβ, hol])).2.1 hmnd
   b hbβ); hv c8 : ∀ b ∈ Ssub, b.length = f := fun b hb => by(rc lF1 hb with ⟨β, hβ, hbβ⟩; rc lg1 hbβ with ⟨j, hj, rfl⟩;
   hv hp := v8 (htnd β hβ) by(rw [htw β hβ, hol]); rw [hp.2.2.2.1 by(rw [htw β hβ, hol]) j (hp.1 ▸ hj)]; ex hmw Smid[j]
   (zgm (hp.1 ▸ hj))); hv c6 : ∀ x ∈ Ssub.flatten, x < Ntop := fun x hx => by(rc lf1 hx with ⟨b, hb, c9⟩; rc lF1 hb with
   ⟨β, hβ, hbβ⟩; ex htap x (lf2 ⟨β, hβ, ((v8 (htnd β hβ) by(rw [htw β hβ, hol])).2.2.2.2.1 x).mp (lf2 ⟨b, hbβ, c9⟩)⟩))
  hv d4 : ∀ x < Ntop, Ssub.flatten.count x = 2 ^ nch (k + 1) (t + 1) := fun x hx => by
   hv d9 : ∀ L : List (List Nat), (∀ β ∈ L, β.Nodup ∧ β.length = g) → (L.flatMap fun β => sbl β Smid).flatten.count x =
    L.flatten.count x * 2 ^ nch k t := fun L hL => by
    induction L with | nil => simp | cons β βs ih =>
     ob ⟨hnd, d8⟩ := hL β lm0; hv hp := v8 hnd by(rw [d8, hol]); so [lFmc, lfa, lfc, lcp]; rw [ih fun c hc => hL c (lm1
      β hc)]; bc h : x ∈ β; ex by(hv h1 : β.count x = 1 := by(have := ln1 hnd x; have := List.count_pos_iff.mpr h; om);
      rw [hp.2.2.2.2.2.1 _ hmcm x h, h1]; rg); ex by(rw [lcz fun hm => h ((hp.2.2.2.2.1 x).mp hm), lcz h]; rg)
   dsimp only [Ssub, composeBlocks]; rw [d9 Stop fun β hβ => ⟨htnd β hβ, htw β hβ⟩, htc x hx, hpmu]
  hv d5 : iaf (2 * (t + 1) + 2) Ssub.flatten := by(rw [show Ssub = (List.finRange Stop.length).flatMap fun
   q => substBlock Stop[q.val] Smid
   from by dsimp [Ssub, composeBlocks]; (conv_lhs => rw [← mgfr Stop]); rw [List.flatMap_map]]; rf q5 (fun _ β => sbl β
   Smid) hta (htnb zO) (fun q hq x hx => ((v8 (htnd _ (zgm hq)) by(rw [htw _ (zgm hq), hol])).2.2.2.2.1 x).mp hx) ?_;
   intro q hq a b c7 d2 pref suff d6 d3 _ _ _ _; hv hp := v8 (htnd _ (zgm hq)) by(rw [htw _ (zgm hq), hol]); simpa [show
   2 * (t + 1) + 2 + 2 = 2 * t + 4 + 2 by om] using (splice_no_altWord c7 d6 d3).1 (2 * t + 4) zO zO (fun _ _ _
   _ => hp.2.2.2.2.2.2.1 (2 * t + 2) hma a b c7) (hp.2.2.2.2.2.2.2 a b c7 d2)); hv c1 := m4 (s := 2 * (t + 1) + 2) zO c4
   d5 c6 (fun β hβ => by(rw [c8 β hβ, h0l])) d4 h0nd h0a (h0nb zO) h0ap h0c; hv d7 : nivEven (t + 1) (k + 1) (m + 2) =
   shuffleBlocks Ntop N0 Ssub S0 := by(so [nivEven, S0, f, N0, Smid, g, Stop, Ntop, Ssub]); hv c3 : (nbn (t + 1) (k + 1)
   (m + 2)).1 = Btop * Bmid * f := by(so [nivEvenBN, f, Bmid, g, Btop]); hv c2 : (nbn (t + 1) (k + 1) (m + 2)).2 = Ntop
   + Btop * Bmid * N0 := by(so [nivEvenBN, f, N0, Bmid, g, Btop, Ntop]); rw [d7]; rf ⟨by(rw [c1.1, c5, h0l, c3]), by(rw
   [c3]; ex nmp (nmp htBp hmBp) h0Bp), by(rw [c2]; om), c1.2.1, c1.2.2.1, fun _ => c1.2.2.2.1, c1.2.2.2.2.2.2.1 (m + 1)
   h0w (fun β hβ => by(rw [c8 β hβ, h0l])), by(rw [c2, ← c5]; ex c1.2.2.2.2.1), by(rw [c2, ← c5]; ex c1.2.2.2.2.2.1),
   ?_, ?_⟩; ex by(rw [c3, c2, nma]; hv d1 : 2 ^ nch (k + 1) (t + 1) * Ntop = Btop * Bmid * f := by(rw [show 2 ^
   Nat.choose (k + 1) (t + 1) * Ntop = 2 ^ Nat.choose k t * (2 ^ Nat.choose k (t + 1) * Ntop) by rw [← hpmu]; rg, htr,
   show 2 ^ Nat.choose k t * (g * Btop) = Btop * (2 ^ Nat.choose k t * g) by rg, hmr]; rg); hv d0 : 2 ^ nch (k + 1) (t +
   1) * (Btop * Bmid * N0) = (m + 1) * (Btop * Bmid * f) := by(rw [show 2 ^ Nat.choose (k + 1) (t + 1) * (Btop * Bmid *
   N0) = Btop * Bmid * (2 ^ Nat.choose (k + 1) (t + 1) * N0) by rg, h0r]; rg); rw [d1, d0]; rg); ex by(it ht; have : t =
   0 := zO; sb this; rw [c3]; ob ⟨c, hc⟩ := htd rfl; change Btop = 2 ^ k * c at hc; hv e0 : Bmid = 2 := by(so [Bmid,
   nivEvenBN]); rw [hc, e0]; ex ⟨c * f, by(rw [nps]; rg)⟩)
private theorem o3 (k e : Nat) (h : e ≤ 2 ^ (k + 4)) : 2 ^ e ≤ ackP (k + 2) 2 := by(hv he : 2 ^ (2 ^ (k + 4)) = ackP 0
 (2 ^ (k + 4) - 1) := by(rw [ak0, show 2 ^ (k + 4) - 1 + 1 = 2 ^ (k + 4) by have := zop (k + 4) 2 zO; om]); rw [ass,
 ac1]; ex zlt (zlt (zpr zO h) he.le) (zlt (aml zO _) (zlm _ (npp zO))))
private theorem k8 : (∀ (k m : Nat), 1 ≤ m → 4 * (nbn 1 k m).1 ≤ ackP k (m + 2)) ∧ (∀ (t k m : Nat), 1 ≤ m → 4 * (nbn t
 k m).1 ≤ ackP (k + 1) (2 * m + 1)) := by
 hv h1 : ∀ (k m : Nat), 1 ≤ m → 4 * (nbn 1 k m).1 ≤ ackP k (m + 2) := fun k => by
  induction k with
  | zero => ex by(intro m _; so [nivEvenBN, ak0]; simpa using zpr (by om : 0 < 2) (show 2 ≤ m + 2 + 1 by om))
  | succ k ihk =>
   it m hm; induction m with | zero => om | succ m ihm => cases m with
   | zero => ex by(rw [nivEvenBN, nc1, show 4 * 2 ^ (k + 1) = ackP (k + 1)
     1 by rw [ac1, show k + 1 + 2 = (k + 1) + 2 by om, npa]; rg]; ex amr (k + 1) zO)
   | succ m' => ex by(let f := (nbn 1 (k + 1) (m' + 1)).1; hv c3 := (nivEven_props 1 (k + 1) (m' + 1) zO).2.1; hv hfl :
     4 * f ≤ ackP (k + 1) (m' + 3) := ihm zO; let w := ackP (k + 1) (m' + 3); rw [show (nivEvenBN 1 (k + 1) (m' + 2)).1
     = (nivEvenBN 1 k f).1 * 2 * f by so [nivEvenBN, f], ass, show 4 * ((nivEvenBN 1 k f).1 * 2 * f) = (2 * f) * (4 *
     (nivEvenBN 1 k f).1) by rg]; ex zlt (zmm zO (ihk f c3)) (zml w (amr k zO)))
 rf ⟨h1, fun t => ?_⟩
 induction t with
 | zero => ex by(it k m hm; so [nivEvenBN]; ex zlt (by sp [ak0] : 4 * 2 ≤ ackP 0 2) (zlt (aml zO 2) (amr (k + 1) zO)))
 | succ t iht =>
  it k; induction k with
  | zero => ex by(it m hm; so [nivEvenBN]; ex zlt (by sp [ac1] : 4 * 1 ≤ ackP 1 1) (amr 1 zO))
  | succ k ihk =>
   it m hm; induction m with | zero => om | succ m ihm => cases m with
   | zero =>
    rw [nivEvenBN]
    hv d0 : nch (k + 1) (t + 1) ≤ 2 ^ (k + 1) := by
     hv hs : ∀ n r, nch n r ≤ 2 ^ n := fun n => by induction n with
     | zero => it r; cases r <;> simp
     | succ n ih => it r; cases r with
     | zero => sp [Nat.one_le_pow]
     | succ r => rw [ncs, nps]; so [nsa]; have := ih r; have := ih (r + 1); om
     ex hs (k + 1) (t + 1)
    ex zlt (show 4 * 2 ^ nch (k + 1) (t + 1) ≤ 2 ^ (2 ^ (k + 1) +
     2) by rw [npa]; so [Nat.reducePow]; have := zpr (by om : 0 < 2) d0; om) (zlt (o3 k _ (by
     have : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by(rw [show k + 4 = (k + 1) + 3 by om, npa]; rg); have := zop (k + 1) 2 zO;
      om)) (amr (k + 2) zO))
   | succ m' => ex by(let f := (nbn (t + 1) (k + 1) (m' + 1)).1; let c1 := (nbn t k f).1; let g := (nbn t k f).2; let
     c2 := (nbn (t + 1) k g).1; hv c3 := (nivEven_props (t + 1) (k + 1) (m' + 1) zO).2.1; hv c8 := (nivEven_props t k f
     c3).2.2.1; hv hgl : g ≤ f * c1 := by(hv hrel : 2 ^ nch k t * g = f * c1 := (nivEven_props t k f
     c3).2.2.2.2.2.2.2.2.2.1; have := zlm g (zop (nch k t) 2 zO); om); let w1 := ackP (k + 2) (2 * m' + 3); let
     w2 := ackP (k + 2) (2 * m' + 4); hv c9 : 4 * f ≤ w1 := ihm zO; hv c5 : 4 * c1 ≤ ackP (k + 1) (w1 - 1) := zlt (iht k
     f c3) (amr (k + 1) zO); hv c7 : w2 = w1 * ackP (k + 1) (w1 - 1) := ass (k + 1) (2 * m' + 3); hv c6 : 4 * (f * c1) ≤
     w2 := by(rw [c7]; ex zlt by(rw [← nms]; ex zml (4 * f) (by om : c1 ≤ 4 * c1)) (zmm c9 c5)); hv c4 : 4 * c2 ≤ ackP
     (k + 1) (w2 - 1) := zlt (ihk g c8) (amr (k + 1) zO); rw [show (nivEvenBN (t + 1) (k + 1) (m' + 2)).1 = c2 * c1 *
     f by so [nivEvenBN, f, c1, g, c2], show 2 * (m' + 2) + 1 = (2 * m' + 4) + 1 by om, ass, show 4 * (c2 * c1 * f) =
     (c1 * f) * (4 * c2) by rg]; ex zmm by(rw [nmc f c1] at c6; ex zlt (zlm _ (by om : 0 < 4)) c6) c4)
private def y8 (Stop S4 Sm : List (List Nat)) (q : Nat) (β : List Nat) : List (List Nat) :=
 sbl (β.filter fun x => decide (q = y2 x Stop)) S4 ++
 sbl (β.filter fun x => decide (q ≠ y2 x Stop ∧ q ≠ y6 x Stop)) Sm ++
 sbl (β.filter fun x => decide (q ≠ y2 x Stop ∧ q = y6 x Stop)) S4
private theorem r4 {N4 : Nat} {c1 S4 Sm : List (List Nat)} (c4 : indb c1) (c6 : ∀ b ∈ c1, b.length ≤ N4) (c2 : (fao
 S4.flatten).length = N4) (c3 : (fao Sm.flatten).length = N4) (q : Nat) (hq : q < c1.length) : ∀ x ∈ (y8 c1 S4 Sm q
 c1[q]).flatten, x ∈ c1[q] := fun x hx => by(hv c5 : ∀ {S_mid : List (List Nat)}, (fao S_mid.flatten).length = N4 → ∀
 (p : Nat → Bool), ∀ a, a ∈ (sbl (c1[q].filter p) S_mid).flatten ↔ a ∈ c1[q].filter p := fun ho p => (v8 ((c4 c1[q] (zgm
 hq)).filter p) by(rw [ho]; ex zlt (List.length_filter_le _ _) (c6 c1[q] (zgm hq)))).2.2.2.2.1; so [y8, lfa, lma] at hx;
 rc hx with (h1 | h2) | h3; ex (liF1 ((c5 c2 _ x).mp h1)).1; ex (liF1 ((c5 c3 _ x).mp h2)).1; ex (liF1 ((c5 c2 _ x).mp
 h3)).1)
private theorem b3 {i z B4 N4 d0 c8 : Nat} {c1 S4 Sm e1 : List (List Nat)} (g1 : e1.length = z) (g2 : S4.length = B4)
 (c9 : indb S4) (d9 : ∀ b ∈ S4, b.length = z) (f1 : Sm.length = 2 * (B4 / 2 ^ (i + 2))) (d7 : indb Sm) (e9 : ∀ b ∈ Sm,
 b.length ≤ z) (e7 : c1.length = d0) (c4 : indb c1) (d5 : ∀ b ∈ c1, b.length ≤ N4) (d6 : ∀ x ∈ c1.flatten, x < c8) (e8 :
 ∀ x < c8, c1.flatten.count x = pm5 (i + 1)) (c7 : (fao S4.flatten).length = N4) (d2 : (fao Sm.flatten).length = N4)
 (e0 : ∀ x ∈ S4.flatten, S4.flatten.count x = 2 ^ (i + 2)) (f2 : ∀ x ∈ Sm.flatten, Sm.flatten.count x = 2) (hmg2 : 2 ≤
 pm5 (i + 1)) (hmst : 2 * (pm5 (i + 1) - 2) + 2 * 2 ^ (i + 2) = pm5 (i + 2)) :
   let c5 := composeBlocks3 c1 S4 Sm S4
   c5.length = d0 * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) ∧ indb c5 ∧ (∀ b ∈ c5, b.length ≤ e1.length) ∧ (∀ x ∈ c5.flatten,
    x < c8) ∧ (∀ x < c8, c5.flatten.count x = pm5 (i + 2)) := by
 hv d8 : composeBlocks3 c1 S4 Sm S4 = (lfr c1.length).flatMap fun q => y8 c1 S4 Sm q.val c1[q.val] := rfl; hv c3 : ∀
  {S_mid : List (List Nat)}, (fao S_mid.flatten).length = N4 → ∀ (q : Nat) (hq : q < c1.length) (p : Nat → Bool), (sbl
  (c1[q].filter p) S_mid).length = S_mid.length ∧ (indb S_mid → indb (sbl (c1[q].filter p) S_mid)) ∧ (∀ b ∈ sbl
  (c1[q].filter p) S_mid, ∃ c ∈ S_mid, b.length ≤ c.length) ∧ (∀ a, a ∈ (sbl (c1[q].filter p) S_mid).flatten ↔ a ∈
  c1[q].filter p) ∧ (∀ μ, (∀ x ∈ S_mid.flatten, S_mid.flatten.count x = μ) → ∀ a ∈ c1[q].filter p, (sbl (c1[q].filter p)
  S_mid).flatten.count a = μ) := fun ho q hq p => let hp := v8 ((c4 c1[q] (zgm hq)).filter p) by(rw [ho]; ex zlt
  (List.length_filter_le _ _) (d5 c1[q] (zgm hq))); ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩; rf ⟨?_, ?_,
  ?_, ?_, ?_⟩
 · rw [d8, llF]
   rw [show ((List.finRange c1.length).map fun q => (y8 c1 S4 Sm q.val c1[q.val]).length) = List.replicate d0 (2 * B4 +
    2 * (B4 / 2 ^ (i + 2))) from
      leg by(sp [e7]) fun q hq _ => by
        hv hq' : q < c1.length := by(simpa using hq); so [lgm, List.getElem_finRange, Fin.val_cast,
         List.getElem_replicate, y8, lla]
        rw [(c3 c7 q hq' _).1, (c3 d2 q hq' _).1, (c3 c7 q hq' _).1, g2, f1]; rg, r3]
 ex by(it b hb; rw [d8] at hb; rc lF1 hb with ⟨q, _, d4⟩; so [y8, lma] at d4; rc d4 with (h1 | h2) | h3;
  { ex (c3 c7 q.val q.isLt _).2.1 c9 b h1 }; { ex (c3 d2 q.val q.isLt _).2.1 d7 b h2 };
  { ex (c3 c7 q.val q.isLt _).2.1 c9 b h3 }); ex by(it b hb; rw [g1]; rw [d8] at hb; rc lF1 hb with ⟨q, _, d4⟩; so [y8,
  lma] at d4; rc d4 with (h1 | h2) | h3; ex by(ob ⟨c, hc, d3⟩ := (c3 c7 q.val q.isLt _).2.2.1 b h1; ex zlt d3 (d9 c
  hc).le); ex by(ob ⟨c, hc, d3⟩ := (c3 d2 q.val q.isLt _).2.2.1 b h2; ex zlt d3 (e9 c hc)); ex by(ob ⟨c, hc, d3⟩ := (c3
  c7 q.val q.isLt _).2.2.1 b h3; ex zlt d3 (d9 c hc).le)); ex by(it x hx; rw [d8, fmf] at hx; rc lF1 hx with ⟨q, _, c2⟩;
  ex d6 x (lf2 ⟨c1[q.val], zgm q.isLt, r4 c4 d5 c7 d2 q.val q.isLt x c2⟩))
 · it x hx; hv j2 : c1.flatten.count x = pm5 (i + 1) := e8 x hx; hv h0 : x ∈ c1.flatten := List.count_pos_iff.mp zO;
    hv e6 := t6.1 h0; hv e5 := u8.1 h0; hv j1 := t6.2.1 e6; hv h7 := u8.2.1 e5
   hv h4 : c1.flatten.count x = ∑ q : Fin c1.length, (if x ∈ c1[q.val] then 1 else 0) := by
    hv h1 : ∀ L : List (List Nat), L.flatten.count x = (L.map (List.count x)).sum := fun L => by induction L with
    | nil => simp
    | cons _ _ ih => sp [lcp, ih]
    hv e2 : (lfr c1.length).toFinset = fsu := by(ext q; simp); rw [h1 c1, show c1.map (List.count x) = (List.finRange
     c1.length).map fun q => c1[q.val].count x from by (conv_lhs => rw [← mgfr c1, lmm]); rfl, ← List.sum_toFinset _
     (lnfr _), e2]; rf fsc rfl fun q _ => ?_; bc c2 : x ∈ c1[q.val]; ex by(so [c2, ↓reduceIte]; have := ln1 (c4 _ (zgm
     q.isLt)) x; have := List.count_pos_iff.mpr c2; om); ex by(so [c2, ↓reduceIte]; ex lcz c2)
   hv hltfl : y2 x c1 < y6 x c1 := by(bn hg; have := t6.2.2 e5 h7; hv heq : y2 x c1 = y6 x c1 := zO; hv hle1 :
    c1.flatten.count x ≤ 1 := by(rw [h4, fses (⟨y2 x c1, e6⟩ : Fin c1.length)]; ex by(si <;> om); ex by(intro q _ hne;
    have : x ∉ c1[q.val] := fun hm => by(have := t6.2.2 q.isLt hm; have := u8.2.2 q.isLt hm; ex hne (Fin.ext by(dsimp;
    om))); sp [this]); ex by(it h; ex absurd (fmu _) h)); om); hv j3 : ∀ q : Fin c1.length, (y8 c1 S4 Sm q.val
    c1[q.val]).flatten.count x = if x ∉ c1[q.val] then 0 else if q.val = y2 x c1 then 2 ^ (i + 2) else if q.val = y6 x
    c1 then 2 ^ (i + 2) else 2 := fun q => by(hv pf := c3 c7 q.val q.isLt (fun y => decide (q.val = y2 y c1));
    hv pm := c3 d2 q.val q.isLt (fun y => decide (q.val ≠ y2 y c1 ∧ q.val ≠ y6 y c1)); hv pl := c3 c7 q.val q.isLt (fun
    y => decide (q.val ≠ y2 y c1 ∧ q.val = y6 y c1)); so [y8, lfa, lcp]; bc c2 : x ∈ c1[q.val]; ex by(so [show (x ∉
    c1[q.val]) ↔ False from iff_false_intro (not_not.mpr c2), ↓reduceIte]; bc c6 : q.val = y2 x c1; ex by(so [show
    (q.val = y2 x c1) ↔ True from iff_true_intro c6, ↓reduceIte]; rw [pf.2.2.2.2 _ e0 x (liF2 ⟨c2, det c6⟩), lcz fun
    m => by(have := (pm.2.2.2.1 x).mp m; sp [c6] at this), lcz fun m => by(have := (pl.2.2.2.1 x).mp m; sp [c6]
    at this)]; om); ex by(so [show (q.val = y2 x c1) ↔ False from iff_false_intro c6, ↓reduceIte]; bc d1 : q.val = y6 x
    c1; ex by(so [show (q.val = y6 x c1) ↔ True from iff_true_intro d1, ↓reduceIte]; rw [lcz fun
    m => by(have := (pf.2.2.2.1 x).mp m; sp [c6] at this), lcz fun m => by(have := (pm.2.2.2.1 x).mp m; sp [d1]
    at this), pl.2.2.2.2 _ e0 x (liF2 ⟨c2, det ⟨c6, d1⟩⟩)]; om); ex by(so [show (q.val = y6 x c1) ↔ False from
    iff_false_intro d1, ↓reduceIte]; rw [lcz fun m => by(have := (pf.2.2.2.1 x).mp m; sp [c6] at this), pm.2.2.2.2 _ f2
    x (liF2 ⟨c2, det ⟨c6, d1⟩⟩), lcz fun m => by(have := (pl.2.2.2.1 x).mp m; sp [d1] at this)]))); ex by(so [show (x ∉
    c1[q.val]) ↔ True from iff_true_intro c2, ↓reduceIte]; rw [lcz fun m => c2 (liF1 ((pf.2.2.2.1 x).mp m)).1, lcz fun
    m => c2 (liF1 ((pm.2.2.2.1 x).mp m)).1, lcz fun m => c2 (liF1 ((pl.2.2.2.1 x).mp m)).1])); hv e3 : (composeBlocks3
    c1 S4 Sm S4).flatten.count x = ∑ q : Fin c1.length, (y8 c1 S4 Sm q.val c1[q.val]).flatten.count x := by(rw [d8, fmf,
    r5]; hv e2 : (lfr c1.length).toFinset = fsu := by(ext q; simp); rw [← e2, List.sum_toFinset _ (lnfr _)]); let qf :
    Fin c1.length := ⟨y2 x c1, e6⟩; let ql : Fin c1.length := ⟨y6 x c1, e5⟩; hv e4 : qf ≠ ql := fun h => by(have := cAg
    Fin.val h; dsimp [qf, ql] at this; om); hv h8 : ∀ q : Fin c1.length, (y8 c1 S4 Sm q.val c1[q.val]).flatten.count x +
    (if q = qf ∨ q = ql then 2 else 0) = 2 * (if x ∈ c1[q.val] then 1 else 0) + (if q = qf ∨ q = ql then 2 ^ (i + 2)
    else 0) := fun q => by(rw [j3 q]; bc h1 : q = qf; { sb h1; sp [qf, j1]; om }; ex by(bc h2 : q = ql;
    { sb h2; sp [ql, h7, show ql.val ≠ y2 x c1 by dsimp [ql]; om]; om }; ex by(hv j0 : q.val ≠ y2 x c1 := fun h => h1
    (Fin.ext h); hv h9 : q.val ≠ y6 x c1 := fun h => h2 (Fin.ext h); bc c2 : x ∈ c1[q.val] <;> sp [h1, h2, j0, h9,
    c2]))); hv h5 := Finset.sum_congr (s₁ := fsu) (s₂ := fsu) rfl fun q _ => h8 q; rw [fsa, fsa, ← e3, nat_sum_mul_left,
    ← h4] at h5; hv h6 : ∀ c : Nat, (∑ q : Fin c1.length, if q = qf ∨ q = ql then c else 0) = 2 * c := fun c => by(rw
    [show (∑ q : Fin c1.length, if q = qf ∨ q = ql then c else 0) = ∑ _q ∈ ({qf, ql} : Finset (Fin c1.length)), c
    from by rw [← Finset.sum_filter]; ex fsc by(ext q; simp) fun _ _ => rfl, Finset.sum_pair e4]; rg); rw [h6 2, h6 (2 ^
    (i + 2)), j2] at h5; have : 2 * pm5 (i + 1) = 2 * (pm5 (i + 1) - 2) + 4 := by(om); om
private theorem a9 {N4 : Nat} {c1 S4 Sm : List (List Nat)} (e9 : iaf 4 S4.flatten) (h6 : iaf 2 Sm.flatten) (d6 : indb
 c1) (h5 : iaf 5 c1.flatten) (e8 : NoBaBracketBa c1) (e7 : ∀ b ∈ c1, b.length ≤ N4) (h0 : (fao S4.flatten).length = N4)
 (h9 : (fao Sm.flatten).length = N4) : iaf 5 (composeBlocks3 c1 S4 Sm S4).flatten := by
 rf q5 (y8 c1 S4 Sm) h5 e8 (r4 d6 e7 h0 h9) ?_; it q hq a b d1 j5 c3 c2 d8 d7 j9 j7 j8 j6; hv g2 : ∀ {S_mid : List (List
  Nat)}, (fao S_mid.flatten).length = N4 → ∀ (p : Nat → Bool), (∀ x, x ∈ (sbl (c1[q].filter p) S_mid).flatten ↔ x ∈
  c1[q].filter p) ∧ (∀ r, iaf r S_mid.flatten → iaf r (sbl (c1[q].filter p) S_mid).flatten) ∧ (∀ x y, x ≠ y → ([x, y] :
  List Nat).Sublist (c1[q].filter p) → ∃ u v : List Nat, (sbl (c1[q].filter p) S_mid).flatten = u ++ x :: v ∧ y ∉
  u) := fun ho p => let hp := v8 ((d6 c1[q] (zgm hq)).filter p) by(rw [ho]; ex zlt (List.length_filter_le _ _) (e7 c1[q]
  (zgm hq))); ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩; let pf := g2 h0 (fun x => decide (q = y2 x c1)); let
  pm := g2 h9 (fun x => decide (q ≠ y2 x c1 ∧ q ≠ y6 x c1)); let pl := g2 h0 (fun x => decide (q ≠ y2 x c1 ∧ q = y6 x
  c1)); let Mf := (sbl (c1[q].filter fun x => decide (q = y2 x c1)) S4).flatten; let Mm := (sbl (c1[q].filter fun
  x => decide (q ≠ y2 x c1 ∧ q ≠ y6 x c1)) Sm).flatten; let Ml := (sbl (c1[q].filter fun x => decide (q ≠ y2 x c1 ∧ q =
  y6 x c1)) S4).flatten; rw [show (y8 c1 S4 Sm q c1[q]).flatten = Mf ++ Mm ++ Ml by sp [y8, Mf, Mm, Ml]]
 hv f2 : ∀ (L1 L2 : List Nat), ((a ∉ L2 ∧ b ∉ L1) ∨ (b ∉ L2 ∧ a ∉ L1)) → ¬ (aw a b 3).Sublist (L1 ++ L2) ∧ ¬ (aw b a
  3).Sublist (L1 ++ L2) := fun L1 L2 hd => by
  hv hc : ∀ u v, (u = a ∧ v = b ∨ u = b ∧ v = a) → ¬ (aw u v 3).Sublist (L1 ++ L2) := fun u v huv hs => by
   rc ls1 hs with ⟨w1, w2, hw, e0, d9⟩; hv h3 : w1.length + w2.length = 3 := by(rw [← lla, ← hw]; rfl); bc hl :
    w1.length ≤ 1
   · hv e2 : u ∈ L2 ∧ v ∈ L2 := by
      cases w1 with
      | nil => ex by(rw [lna] at hw; ex ⟨d9.subset (hw ▸ by sp [altWord]), d9.subset (hw ▸ by sp [altWord])⟩)
      | cons _ xs => ex by(have : xs = [] := by(simp at hl; ex hl); sb this; rw [List.singleton_append] at hw;
        ex ⟨d9.subset ((lci hw).2.symm ▸ by sp [altWord]), d9.subset ((lci hw).2.symm ▸ by sp [altWord])⟩)
     rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rc hd with ⟨h, _⟩ | ⟨h, _⟩ <;> ex h (by first | ex e2.1 | ex e2.2)
   · hv e3 : u ∈ L1 ∧ v ∈ L1 := by
      cases w2 with
      | nil => ex by(rw [lan] at hw; ex ⟨e0.subset (hw ▸ by sp [altWord]), e0.subset (hw ▸ by sp [altWord])⟩)
      | cons _ xs => ex by(have : xs = [] := lz0 by(so [llc] at h3 hl ⊢; om); sb this; hv e4 : w1 = [u,
        v] := (List.append_inj (hw.symm.trans (rfl : aw u v 3 = [u, v] ++ [u])) by(so [llc, List.length_nil] at h3 ⊢;
        om)).1; ex ⟨e0.subset (e4 ▸ by simp), e0.subset (e4 ▸ by simp)⟩)
     rc huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rc hd with ⟨_, h⟩ | ⟨_, h⟩ <;> ex h (by first | ex e3.1 | ex e3.2)
  ex ⟨hc a b (Oil ⟨rfl, rfl⟩), hc b a (Oir ⟨rfl, rfl⟩)⟩
 hv h4 : ∀ (p : Nat → Bool), p a = true → p b = true → ([a, b] : List Nat).Sublist (c1[q].filter p) := fun p h1
  h2 => by(simpa [h1, h2] using j5.filter p); hv j1 : ∀ x, x = a ∨ x = b → q = y6 x c1 → x ∉ c2 := fun x hx hql => by(hv
  j3 : x ∉ (c1.drop (q + 1)).flatten := fun hm => by(rc lf1 hm with ⟨_, hc, e1⟩; rc lg1 hc with ⟨r, hr, rfl⟩; rw [lld]
  at hr; rw [lgd] at e1; have := u8.2.2 (by om : q + 1 + r < c1.length) e1; om); rc hx with rfl | rfl; ex j8 j3; ex j6
  j3); hv j2 : ∀ x, x = a ∨ x = b → q = y2 x c1 → x ∉ c3 := fun x hx hqf => by(hv j0 : x ∉ (c1.take q).flatten := fun
  hm => by(rc lf1 hm with ⟨_, hc, e1⟩; rc lg1 hc with ⟨r, hr, rfl⟩; rw [llt] at hr; rw [lgt] at e1; have := t6.2.2
  (by om : r < c1.length) e1; om); rc hx with rfl | rfl; ex j9 j0; ex j7 j0)
 hv d5 : ∀ A B C : List Nat, a ∉ B → b ∉ B → ∀ u v n, (u = a ∧ v = b ∨ u = b ∧ v = a) → (aw u v n).Sublist (A ++ B ++ C)
  → (aw u v n).Sublist (A ++ C) := fun A B C haB hbB u v n huv hs => by
  rw [laa] at hs; rc ls1 hs with ⟨w1, w2, hw, e0, d9⟩; rc ls1 d9 with ⟨u1, u2, hu, f1, j4⟩
  hv g1 : u1 = [] := by cases u1 with | nil => rfl | cons z _ =>
   exfalso; hv hz : z ∈ aw u v n := hw ▸ zmar w1 (hu ▸ zmal u2 lm0); rc mem_altWord hz with rfl | rfl <;> rc huv with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; ex haB (f1.subset lm0); ex hbB (f1.subset lm0); ex hbB (f1.subset lm0); ex haB (f1.subset
    lm0)
  sb g1; rw [lna] at hu; ex hw ▸ e0.append (hu ▸ j4)
 hv c4 : ∀ x, q = y2 x c1 → x ∉ Mm ++ Ml := fun x hx h => by(rc la1 h with h1 | h2;
  { have := (pm.1 x).mp h1; sp [hx] at this }; { have := (pl.1 x).mp h2; sp [hx] at this }); hv c6 : ∀ x, q ≠ y2 x c1 →
  x ∉ Mf := fun x hx h => by(have := (pf.1 x).mp h; sp [hx] at this); hv c5 : ∀ x, q ≠ y2 x c1 → q = y6 x c1 → x ∉ Mf ++
  Mm := fun x h1 h2 h => by(rc la1 h with ha | hb; { ex c6 x h1 ha }; { have := (pm.1 x).mp hb; sp [h2] at this });
  hv c7 : ∀ x, q ≠ y6 x c1 → x ∉ Ml := fun x hx h => by(have := (pl.1 x).mp h; sp [hx] at this); bc d0 : q = y2 a c1 <;>
  bc c9 : q = y2 b c1; ex by(hv c8 := (splice_no_altWord (M := Mf) d1 d8 d7).2.1 (pf.2.2 a b d1 (h4 _ (det d0) (det
  c9))) (pf.2.1 4 e9 a b d1) (Oil ⟨j2 a (Oil rfl) d0, j2 b (Oir rfl) c9⟩); hv e5 : c3 ++ (Mf ++ Mm ++ Ml) ++ c2 = (c3 ++
  Mf) ++ (Mm ++ Ml) ++ c2 := by(sp [laa]); ex ⟨fun hs => c8.1 (d5 (c3 ++ Mf) (Mm ++ Ml) c2 (c4 a d0) (c4 b c9) a b 7
  (Oil ⟨rfl, rfl⟩) (e5 ▸ hs)), fun hs => c8.2 (d5 (c3 ++ Mf) (Mm ++ Ml) c2 (c4 a d0) (c4 b c9) b a 7 (Oir ⟨rfl, rfl⟩)
  (e5 ▸ hs))⟩); ex by(hv d2 := f2 Mf (Mm ++ Ml) (Oil ⟨c4 a d0, c6 b c9⟩); rw [laa Mf]; ex (splice_no_altWord d1 d8
  d7).2.2 d2.1 d2.2); ex by(hv d2 := f2 Mf (Mm ++ Ml) (Oir ⟨c4 b c9, c6 a d0⟩); rw [laa Mf]; ex (splice_no_altWord d1 d8
  d7).2.2 d2.1 d2.2); ex by(bc d4 : q = y6 a c1 <;> bc d3 : q = y6 b c1; ex by(hv c8 := (splice_no_altWord (M := Ml) d1
  d8 d7).2.1 (pl.2.2 a b d1 (h4 _ (det ⟨d0, d4⟩) (det ⟨c9, d3⟩))) (pl.2.1 4 e9 a b d1) (Oir ⟨j1 a (Oil rfl) d4, j1 b
  (Oir rfl) d3⟩); hv e5 : c3 ++ (Mf ++ Mm ++ Ml) ++ c2 = c3 ++ (Mf ++ Mm) ++ (Ml ++ c2) := by(sp [laa]); hv e6 : c3 ++
  (Ml ++ c2) = c3 ++ Ml ++ c2 := (laa _ _ _).symm; ex ⟨fun hs => c8.1 (e6 ▸ d5 c3 (Mf ++ Mm) (Ml ++ c2) (c5 a d0 d4) (c5
  b c9 d3) a b 7 (Oil ⟨rfl, rfl⟩) (e5 ▸ hs)), fun hs => c8.2 (e6 ▸ d5 c3 (Mf ++ Mm) (Ml ++ c2) (c5 a d0 d4) (c5 b c9 d3)
  b a 7 (Oir ⟨rfl, rfl⟩) (e5 ▸ hs))⟩); ex by(hv d2 := f2 (Mf ++ Mm) Ml (Oir ⟨c7 b d3, c5 a d0 d4⟩);
  ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2); ex by(hv d2 := f2 (Mf ++ Mm) Ml (Oil ⟨c7 a d4, c5 b c9 d3⟩);
  ex (splice_no_altWord d1 d8 d7).2.2 d2.1 d2.2); ex by(hv c8 := (splice_no_altWord (M := Mm) d1 d8 d7).1 4 zO zD (fun _
  _ _ _ => pm.2.1 2 h6 a b d1) (pm.2.2 a b d1 (h4 _ (det ⟨d0, d4⟩) (det ⟨c9, d3⟩))); hv h8 : c3 ++ (Mf ++ Mm ++ Ml) ++
  c2 = c3 ++ Mf ++ (Mm ++ Ml ++ c2) := by(sp [laa]); hv h7 : c3 ++ (Mm ++ Ml ++ c2) = (c3 ++ Mm) ++ Ml ++ c2 := by(sp
  [laa]); ex ⟨fun hs => c8.1 (d5 (c3 ++ Mm) Ml c2 (c7 a d4) (c7 b d3) a b 6 (Oil ⟨rfl, rfl⟩) (h7 ▸ d5 c3 Mf (Mm ++ Ml ++
  c2) (c6 a d0) (c6 b c9) a b 6 (Oil ⟨rfl, rfl⟩) (h8 ▸ (asa a b 6 1).trans hs))), fun hs => c8.2 (d5 (c3 ++ Mm) Ml c2
  (c7 a d4) (c7 b d3) b a 6 (Oir ⟨rfl, rfl⟩) (h7 ▸ d5 c3 Mf (Mm ++ Ml ++ c2) (c6 a d0) (c6 b c9) b a 6 (Oir ⟨rfl, rfl⟩)
  (h8 ▸ (asa b a 6 1).trans hs)))⟩))
private theorem b1 {i j z B4 N4 Btop : Nat} (hzp : 1 ≤ z) (hB4p : 1 ≤ B4) (hS4r : 2 ^ nch (i + 2) 1 * N4 = z * B4)
 (hSba : 6 * z ≤ ackP (i + 3) (2 * (j + 1) + 2)) (hSta : 6 * Btop ≤ ackP (i + 2) (2 * N4 + 2)) (hB4b : 4 * B4 ≤ ackP (i
 + 2) (z + 2)) : 6 * (Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) * z) ≤ ackP (i + 3) (2 * (j + 2) + 2) := by(let
 w1 := ackP (i + 3) (2 * j + 4); let w2 := ackP (i + 3) (2 * j + 5); hv hza : 6 * z ≤ w1 := by(dsimp only [w1]; rwa
 [show 2 * (j + 1) + 2 = 2 * j + 4 by om] at hSba); hv hB4a : 4 * B4 ≤ ackP (i + 2) (w1 - 1) := zlt hB4b (amr (i + 2)
 zO); hv hfac : 2 * B4 + 2 * (B4 / 2 ^ (i + 2)) ≤ 3 * B4 := by(hv h4 : 4 ≤ 2 ^ (i + 2) := by(simpa using zpr
 (by om : 0 < 2) (show 2 ≤ i + 2 by om)); hv h1 := zlt (zml (B4 / 2 ^ (i + 2)) h4) (ndms B4 (2 ^ (i + 2))); om);
 hv hw2 : w2 = w1 * ackP (i + 2) (w1 - 1) := ass (i + 2) (2 * j + 4); hv hw2g : 4 ≤ w2 := by(rw [hw2]; ex zlt
 (by dc : 4 ≤ 2 * 2) (zmm (ag2 _ _) (ag2 _ _))); hv hN4 : N4 ≤ z * B4 := by(rw [nc1] at hS4r; have := zlm N4 (zop (i +
 2) 2 zO); om); hv h6N4 : 6 * N4 ≤ w2 := by(rw [hw2]; ex zlt (zlt (zml 6 hN4) by(rw [← nms]; ex zml (6 * z)
 (by om : B4 ≤ 4 * B4))) (zmm hza hB4a)); hv h3Bz : 3 * B4 * z ≤ w2 := by(rw [hw2]; ex zlt (show 3 * B4 * z ≤ (6 * z) *
 (4 * B4) by no []) (zmm hza hB4a)); hv hBta : 6 * Btop ≤ ackP (i + 2) (w2 - 1) := zlt hSta (amr (i + 2) zO); rw [show 2
 * (j + 2) + 2 = (2 * j + 5) + 1 by om, ass, show 6 * (Btop * (2 * B4 + 2 * (B4 / 2 ^ (i + 2))) * z) = ((2 * B4 + 2 *
 (B4 / 2 ^ (i + 2))) * z) * (6 * Btop) by rg]; ex zlt (zmr _ (zmr z hfac)) (zmm h3Bz hBta))
/-- Pettie (2015) §6 Lemmas 6.1 & 6.2 full structural invariant for `pettieS5 i j` (`i, j ≥ 1`). -/
theorem pettieS5_props : ∀ (i j : Nat), 1 ≤ i → 1 ≤ j →
    let S := pettieS5 i j
    let B := (pettieS5BN i j).1
    let N := (pettieS5BN i j).2
    S.length = B ∧ 1 ≤ B ∧ 1 ≤ N ∧ IsNodupBlocked S ∧ IsAltFree 5 S.flatten ∧ NoBaBracketBa S ∧ (∀ b ∈ S, b.length ≤ j)
     ∧ (∀ x ∈ S.flatten, x < N) ∧ (∀ x < N, S.flatten.count x = pettieMu5 i) ∧ j * B ≤ pettieXi i * N ∧ 6 * B ≤ ackP (i
     + 1) (2 * j + 2)
 | 0, _, hi, _ => by(om)
 | 1, j, _, hj => by(so [pettieS5, pettieS5BN]; ob ⟨hl, hBp, hNp, hnd, ha4, hnb, hw, hap, hc, hr, _⟩ := nivEven_props 1
   1 j hj; rf ⟨hl, hBp, hNp, hnd, fun a b hab hs => ha4 a b hab ((asa a b 6 1).trans hs), hnb (le_refl 1), fun b
   hb => (hw b hb).le, hap, fun x hx => by(simpa [show pettieMu5 1 = 2 by dc, nc1] using hc x hx), by(rw [show pettieXi
   1 = 6 by dc]; so [nc1, Nat.pow_one] at hr; om), ?_⟩; rw [show 2 * j + 2 = (2 * j + 1) + 1 by om, ass 1 (2 * j + 1)];
   hv hge : j + 2 ≤ ackP 2 (2 * j + 1) - 1 := by(have : 2 ^ (2 * j + 2) = 4 * 2 ^ (2 * j) := by(rw [npa]; rg);
   have := x4 (2 * j); have := aml (show 0 ≤ 2 by om) (2 * j + 1); rw [ak0] at this; om); ex zlt (show 6 * (nbn 1 1 j).1
   ≤ 2 * (4 * (nbn 1 1 j).1) by om) (zlt (zml 2 (k8.1 1 j hj)) (zmm (ag2 2 (2 * j + 1)) (amr 1 hge))))
 | _ + 2, 0, _, hj => by(om)
 | i + 2, 1, _, _ => by
  let μ := pm5 (i + 2); have hμe : μ = (2 * i + 1) * 2 ^ (i + 2) + 4 := by(dsimp [μ, pettieMu5]; rw [show 2 * (i + 2) -
   3 = 2 * i + 1 by om]); ob ⟨hl, hnd, ha, hnb, hw, hap, hc⟩ := r6 μ; so [pettieS5, pettieS5BN]; rf ⟨hl, by(om), le_refl
   1, hnd, ha 5, hnb, fun b hb => (hw b hb).le, hap, hc, ?_, ?_⟩
  · so [Nat.one_mul, Nat.mul_one]; change μ ≤ 3 ^ (i + 2) * 2 ^ nch (i + 3) 2; hv hch : i + 3 ≤ nch (i + 3)
     2 := by(have := x7 (i + 3); rw [show i + 3 - 1 = i + 2 by om] at this; nl)
    hv h3 : 2 * i + 5 ≤ 3 ^ (i + 2) := by
     hv j4 : ∀ k, 2 * k + 5 ≤ 3 ^ (k + 2) := fun k => by induction k with
     | zero => dc
     | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by om, nps]; om
     ex j4 i
    hv n8 := zop (i + 2) 2 zO; rw [hμe]; ex zlt (show (2 * i + 1) * 2 ^ (i + 2) + 4 ≤ (2 * i + 5) * 2 ^ (i +
     2) by rw [show (2 * i + 5) * 2 ^ (i + 2) = (2 * i + 1) * 2 ^ (i + 2) + 4 * 2 ^ (i + 2) by rg]; om) (zmm h3 (zpr zO
     zO))
  · hv j2 : 2 * i + 5 ≤ 2 ^ (i + 3) := by
     have : ∀ k, k + 3 ≤ 2 ^ (k + 2) := fun k => by induction k with
     | zero => dc
     | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by om, nps]; om
     have := this i; have : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := by(rw [nps]; rg); om
    have hμl : 6 * μ ≤ 2 ^ (2 * i + 8) := by(hv n8 := zop (i + 2) 2 zO; rw [show 2 ^ (2 * i + 8) = 8 * (2 ^ (i + 3) * 2
     ^ (i + 2)) by rw [show 2 * i + 8 = (i + 3) + (i + 2) + 3 by om, npa, npa]; rg]; ex zlt (show 6 * μ ≤ 8 * ((2 * i +
     5) * 2 ^ (i +
     2)) by rw [hμe, show (2 * i + 5) * 2 ^ (i + 2) = (2 * i + 1) * 2 ^ (i + 2) + 4 * 2 ^ (i + 2) by rg]; om) (zml 8
     (zmr _ j2))); hv p2 : 2 * i + 8 ≤ 2 ^ (i + 5) := by(have := x4 (i + 2); have : 2 ^ (i + 5) = 8 * 2 ^ (i +
     2) := by(rw [show i + 5 = (i + 2) + 3 by om, npa]; rg); have : 4 ≤ 2 ^ (i + 2) := by(simpa using zpr
     (by om : 0 < 2) (show 2 ≤ i + 2 by om)); om); ex zlt hμl (zlt (o3 (i + 1) (2 * i + 8) p2) (amr (i + 3) zO))
 | i + 2, j + 2, _, _ => by(ob ⟨e8, c4, hSbNp, e6, n1, e7, k2, e9, n0, e5, d3⟩ := pettieS5_props (i + 2) (j + 1) zO zO;
   let h6 := pettieS5 (i + 2) (j + 1); let z := (pettieS5BN (i + 2) (j + 1)).1; let c2 := (pettieS5BN (i + 2) (j +
   1)).2; ob ⟨n3, h0, g2, f1, n5, _, n2, c9, g1, c6, n4⟩ := nivEven_props 1 (i + 2) z c4; let S4 := nivEven 1 (i + 2) z;
   let B4 := (nbn 1 (i + 2) z).1; let N4 := (nbn 1 (i + 2) z).2; hv p1 : N4 = z * (B4 / 2 ^ (i + 2)) := by(ob ⟨q,
   hq⟩ := n4 rfl; change B4 = 2 ^ (i + 2) * q at hq; hv hp : 0 < 2 ^ (i + 2) := npp zO; rw [show B4 / 2 ^ (i + 2) = q
   from by rw [hq, Nat.mul_div_cancel_left q hp]]; rw [nc1] at c6; change 2 ^ (i + 2) * N4 = z * B4 at c6;
   ex Nat.eq_of_mul_eq_mul_left hp by(rw [c6, hq]; rg)); ob ⟨e3, c8, c3, e2⟩ := b8 (Q := B4 / 2 ^ (i + 2)) c4; rw [← p1]
   at e3 c8 c3 e2; let Sm := chunkedS2 z N4; ob ⟨j5, d9, hStNp, c7, j7, d7, d6, d8, j6, d5, d1⟩ := pettieS5_props (i +
   1) N4 zO g2; let h5 := pettieS5 (i + 1) N4; let c5 := (pettieS5BN (i + 1) N4).1; let c1 := (pettieS5BN (i + 1) N4).2;
   let d4 := composeBlocks3 h5 S4 Sm S4; hv n7 : (fao S4.flatten).length = N4 := o4 c9 fun x hx => List.count_pos_iff.mp
   by(rw [g1 x hx]; ex npp zO); hv n6 : (fao Sm.flatten).length = N4 := o4 (fun x hx => by(rw [c3] at hx; ex (g4
   N4).2.2.2.2.1 x hx)) (fun x hx => by(rw [c3]; ex List.count_pos_iff.mp by(rw [(g4 N4).2.2.2.2.2 x hx]; om))); hv f2 :
   ∀ x ∈ S4.flatten, S4.flatten.count x = 2 ^ (i + 2) := fun x hx => by(simpa [nc1] using g1 x (c9 x hx)); hv e4 : ∀ x ∈
   Sm.flatten, Sm.flatten.count x = 2 := fun x hx => by(rw [c3] at hx ⊢; ex (g4 N4).2.2.2.2.2 x ((g4 N4).2.2.2.2.1 x
   hx)); hv j1 : 2 ≤ pm5 (i + 1) := by(unfold pettieMu5; si <;> om); hv j0 : 2 * (pm5 (i + 1) - 2) + 2 * 2 ^ (i + 2) =
   pm5 (i + 2) := by(unfold pettieMu5; so [show ¬ i + 2 ≤ 1 by om, ↓reduceIte]; bc p0 : i = 0; { sb p0; dc }; ex by(so
   [show ¬ i + 1 ≤ 1 by om, ↓reduceIte]; hv hp : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by(rw [nps]; rg); rw [show 2 * (i + 1)
   - 3 = 2 * i - 1 by om, show 2 * (i + 2) - 3 = 2 * i + 1 by om, show (2 * i - 1) * 2 ^ (i + 1) + 4 - 2 = (2 * i - 1) *
   2 ^ (i + 1) + 2 by om, hp, ← show (2 * i - 1) + 2 = 2 * i + 1 by om]; rg)); ob ⟨d2, e0, j8, e1, j9⟩ := b3 e8 n3 f1 n2
   e3 c8 e2 j5 c7 d6 d8 j6 n7 n6 f2 e4 j1 j0; hv k1 : iaf 5 d4.flatten := a9 n5 by(rw [c3]; ex (g4 N4).2.2.1) c7 j7 d7
   d6 n7 n6; hv d0 := m4 (s := 5) zO e0 k1 e1 j8 j9 e6 n1 e7 e9 n0; let h := c5 * (2 * B4 + 2 * (B4 / 2 ^ (i + 2)));
   hv n9 : pettieS5 (i + 2) (j + 2) = shuffleBlocks c1 c2 d4 h6 := by(so [pettieS5, h6, z, c2, S4, N4, Sm, h5, c1, d4]);
   hv h8 : (pettieS5BN (i + 2) (j + 2)).1 = h * z := by(so [pettieS5BN, z, B4, N4, c5, h]); hv h7 : (pettieS5BN (i + 2)
   (j + 2)).2 = c1 + h * c2 := by(so [pettieS5BN, z, c2, B4, N4, c5, c1, h]); rw [n9]; rf ⟨by(rw [d0.1, d2, e8, h8]),
   by(rw [h8]; ex nmp (nmp d9 zO) c4), by(rw [h7]; om), d0.2.1, d0.2.2.1, d0.2.2.2.1, d0.2.2.2.2.2.2.2 (j + 1) k2, by(rw
   [h7]; dsimp only [h]; rw [← d2]; ex d0.2.2.2.2.1), by(rw [h7]; dsimp only [h]; rw [← d2]; ex d0.2.2.2.2.2.1), ?_,
   by(rw [h8]; ex b1 c4 h0 c6 d3 d1 (k8.1 (i + 2) z c4))⟩; rw [h8, h7]; hv h9 : pxi (i + 2) = 3 * 2 ^ (i + 2) * pxi (i +
   1) := by(unfold pettieXi; rw [nps 3 (i + 1), ncs (i + 2) 1, nc1, npa, show Nat.succ 1 = 2 from rfl]; rg); hv j3 : 2 *
   B4 + 2 * (B4 / 2 ^ (i + 2)) ≤ 3 * B4 := by(hv h4 : 4 ≤ 2 ^ (i + 2) := by(simpa using zpr (by om : 0 < 2) (show 2 ≤ i
   + 2 by om)); have := zlt (zml (B4 / 2 ^ (i + 2)) h4) (ndms B4 (2 ^ (i + 2))); om); hv h1 : h * z ≤ pxi (i + 2) *
   c1 := by(rw [nc1] at c6; change 2 ^ (i + 2) * N4 = z * B4 at c6; hv ha := zmr z (zml c5 j3); rw [show c5 * (3 * B4) *
   z = 3 * 2 ^ (i + 2) * (N4 * c5) by rw [show c5 * (3 * B4) * z = 3 * c5 * (z * B4) by rg, ← c6]; rg] at ha; rw [show
   pettieXi (i + 2) * c1 = 3 * 2 ^ (i + 2) * (pettieXi (i + 1) * c1) by rw [h9]; rg]; ex zlt ha (zml _ d5)); hv h2 : (j
   + 1) * (h * z) ≤ pxi (i + 2) * (h * c2) := by(rw [show (j + 1) * (h * z) = h * ((j + 1) * z) by rg, show pettieXi (i
   + 2) * (h * c2) = h * (pettieXi (i + 2) * c2) by rg]; ex zml h e5); rw [show (j + 2) * (h * z) = h * z + (j + 1) * (h
   * z) by rg, show pettieXi (i + 2) * (c1 + h * c2) = pettieXi (i + 2) * c1 + pettieXi (i + 2) * (h * c2) by rg];
   ex Nat.add_le_add h1 h2)
private theorem u5 {s shift c_mul k₀ : Nat} (hs : 1 ≤ s) (c1 f : Nat → Nat) (c9 : ∀ {a b}, a ≤ b → f a ≤ f b) (c5 : ∀ k
 ≥ k₀, 1 ≤ c1 k) (d0 : ∀ M : Nat, ∃ k ≥ k₀, M < c1 k) (d2 : ∀ k ≥ k₀, 2 * c1 k ≤ ackP (k + shift) 2) (d1 : ∀ k ≥ k₀, f k
 * c1 k ≤ c_mul * dsl s (c1 k)) : ∀ n ≥ c1 k₀, f (iak (2 * n) - (shift + 2)) * n ≤ 2 * c_mul * dsl s n := by
 it n hn; classical
 hv c3 : ∃ k, k₀ ≤ k ∧ n < c1 k := d0 n; let kh := Nat.find c3; hv c4 : k₀ ≤ kh ∧ n < c1 kh := Nat.find_spec c3;
  hv hgt : k₀ < kh := by(bn hle; have : kh = k₀ := zO; rw [this] at c4; om); let k := kh - 1; hv c2 : k₀ ≤ k := by(om);
  hv c8 : c1 k ≤ n := by(bn hg; ex Nat.find_min c3 (by om : k < kh) ⟨c2, by(om)⟩); hv d4 : 2 * n ≤ ackP (k + 1 + shift)
  2 := by(have := d2 kh c4.1; rw [show k + 1 + shift = kh + shift by om]; om); hv hia : iak (2 * n) ≤ k + shift +
  2 := by(have := (ials (2 * n) (k + 1 + shift)).mpr d4; om); let q := n / c1 k; hv c6 : 1 ≤ q := Nat.div_pos c8 (c5 k
  c2); hv d3 : n ≤ 2 * (q * c1 k) := by(hv hr := Nat.div_add_mod n (c1 k); have := Nat.mod_lt n (c5 k c2); hv c7 := zlm
  (c1 k) c6; dsimp only [q] at c7 ⊢; rw [nmc] at hr; om); hv ha := zmm (c9 (by om : iak (2 * n) - (shift + 2) ≤ k)) d3;
  rw [show f k * (2 * (q * c1 k)) = 2 * q * (f k * c1 k) by rg] at ha; hv hb := zlt ha (zml _ (d1 k c2)); rw [show 2 * q
  * (c_mul * dsLambda s (c1 k)) = 2 * c_mul * (q * dsLambda s (c1 k)) by rg] at hb; ex zlt hb (zml _ (dsLambda_mul_le hs
  (c1 k) (ndms n (c1 k))))
private theorem a3 {s N : Nat} {B : List (List Nat)} (c1 : indb B) (ha : iaf s B.flatten) (c2 : ∀ x ∈ B.flatten, x <
 N) : B.flatten.length ≤ dsl s N + (B.length - 1) := by(hv h1 := b0 B c1; hv h2 := x2 (cads ha) (S := Finset.range N)
 fun x hx => Finset.mem_range.mpr (c2 x ((casl B.flatten).subset (List.mem_toFinset.mp hx))); rw [Finset.card_range]
 at h2; om)
private theorem t7 : ∀ (t k m : Nat), 1 ≤ m → m ≤ (nbn t k m).2
 | 0, _, _, _ => by sp [nivEvenBN] | _ + 1, 0, _, _ => by sp [nivEvenBN]
 | _ + 1, _ + 1, 0, hm => by om | _ + 1, _ + 1, 1, _ => by sp [nivEvenBN]
 | t + 1, k + 1, m + 2, _ => by(let f := (nbn (t + 1) (k + 1) (m + 1)).1; let N0 := (nbn (t + 1) (k + 1) (m + 1)).2; let
   Bmid := (nbn t k f).1; let g := (nbn t k f).2; let Btop := (nbn (t + 1) k g).1; let Ntop := (nbn (t + 1) k g).2;
   hv h0 := nivEven_props (t + 1) (k + 1) (m + 1) zO; hv hm := nivEven_props t k f h0.2.1; hv ht := nivEven_props (t +
   1) k g hm.2.2.1; hv h0g : m + 1 ≤ N0 := t7 (t + 1) (k + 1) (m + 1) zO; hv hNe : (nbn (t + 1) (k + 1) (m + 2)).2 =
   Ntop + Btop * Bmid * N0 := by(so [nivEvenBN, f, N0, Bmid, g, Btop, Ntop]); hv hmul : N0 ≤ Btop * Bmid * N0 := zlm N0
   (nmp ht.2.1 hm.2.1); hv hNp : 1 ≤ Ntop := ht.2.2.1; om)
/-- Nivasch (2010) §7 (`doi:10.1145/1706591.1706597`): even-order lower bound `n * 2^{C(α(2n)-4, t)} ≤ 4 * λ_{2t+2}(n)`.
-/
theorem nivasch10_even_order_lower (t : Nat) (ht : 1 ≤ t) : ∃ N₀ : Nat, ∀ n ≥ N₀, n * 2 ^ Nat.choose (invAck (2 * n) -
 4) t ≤ 4 * dsLambda (2 * t + 2) n := by
 let Nseq : Nat → Nat := fun k => (nbn t k 2).2; let f : Nat → Nat := fun k => 2 ^ nch k t
 hv hNu : ∀ M : Nat, ∃ k ≥ 1, M < Nseq k := fun M => by
  rf ⟨t + M + 1, by(om), ?_⟩; ob ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by(om)⟩; let k := t' + 1 + M
  hv hch : M + 1 ≤ nch (k + 1) (t' + 1) := by
   hv ha : ∀ r : Nat, r + 1 ≤ nch (t' + 1 + r) (t' + 1) := fun r => by induction r with
   | zero => simp
   | succ r ih =>
    rw [show t' + 1 + (r + 1) = (t' + 1 + r) + 1 by om, ncs]; so [nsa]; have := Nat.choose_pos (show t' ≤ t' + 1 +
     r by om); om
   hv h1 := ha (M + 1); rw [show t' + 1 + (M + 1) = k + 1 by om] at h1; om
  let f1 := (nbn (t' + 1) (k + 1) 1).1; let g1 := (nbn t' k f1).2; let Ntop := (nbn (t' + 1) k g1).2; hv hf1 : f1 = 2 ^
   nch (k + 1) (t' + 1) := by(so [f1, nivEvenBN]); hv hfp : 1 ≤ f1 := by(rw [hf1]; ex zop _ 2 zO); have := t7 t' k f1
   hfp; have := t7 (t' + 1) k g1 zO
  hv hNe : Nseq (k + 1) = Ntop + (nbn (t' + 1) k g1).1 * (nbn t' k f1).1 * (nbn (t' + 1) (k + 1)
   1).2 := by dsimp only [Nseq, f1, g1, Ntop]; conv_lhs => rw [nivEvenBN]
  have := x4 (nch (k + 1) (t' + 1)); rw [show t' + 1 + M + 1 = k + 1 by om, hNe]; om
 hv hNa : ∀ k ≥ 1, 2 * Nseq k ≤ ackP (k + 2) 2 := fun k _ => by(hv hrel := (nivEven_props t k 2 zO).2.2.2.2.2.2.2.2.2.1;
  hv h4B := k8.2 t k 2 zO; hv h2N : 2 * Nseq k ≤ 4 * (nbn t k 2).1 := by(have := zlm (Nseq k) (zop (nch k t) 2 zO);
  dsimp only [Nseq] at this ⊢; om); hv h5 : ackP (k + 1) 5 ≤ ackP (k + 2) 2 := by(rw [ass (k + 1) 1, ac1 (k + 2)];
  have : 16 ≤ 2 ^ (k + 2 + 2) := by(simpa using zpr (by om : 0 < 2) (show 4 ≤ k + 2 + 2 by om)); ex zlt (amr (k + 1) zO)
  (zlm _ zO)); ex zlt h2N (zlt h4B h5))
 hv hNl : ∀ k ≥ 1, f k * Nseq k ≤ 2 * dsl (2 * t + 2) (Nseq k) := fun k _ => by
  ob ⟨hl, _, _, hnd, ha, _, hw, hap, _, hr, _⟩ := nivEven_props t k 2 zO
  hv hfl : (nivEven t k 2).flatten.length = 2 * (nbn t k 2).1 := by
   rw [← hl]; generalize nivEven t k 2 = L at hw; induction L with
   | nil => simp
   | cons b bs ih => sp [hw b lm0, ih fun x hx => hw x (lm1 _ hx)]; om
  hv hbl := a3 hnd ha hap; rw [hfl, hl] at hbl; change 2 ^ nch k t * (nbn t k 2).2 ≤ 2 * dsl (2 * t + 2) (nbn t k 2).2;
   rw [hr]; om
 rf ⟨Nseq 1, fun n hn => ?_⟩; simpa [f, nmc] using u5 (s := 2 * t + 2) (shift := 2) (c_mul := 2) (k₀ := 1) zO Nseq f
  (fun h => zpr zO (nclc t h)) (fun k _ => (nivEven_props t k 2 zO).2.2.1) hNu hNa hNl n hn
/-- Tight order-4 asymptotic `λ_4(n) = Θ(n · 2^{α(n)})` (Agarwal–Sharir–Shor '89, Nivasch '10, Pettie '15). -/
theorem lambda4_theta : ∃ N₀ : Nat, ∀ n ≥ N₀, n * 2 ^ invAck (2 * n) ≤ 64 * dsLambda 4 n ∧ dsLambda 4 n ≤ 2336 * n * 2 ^
 invAck (2 * n) := by(ob ⟨N₁, c1⟩ := nivasch10_even_order_lower 1 (le_refl 1); rf ⟨max N₁ (ackP 3 2 + 1), fun n
 hn => ⟨?_, agarwal_sharir_shor_lambda4_upper n⟩⟩; hv hn2 : ackP 3 2 < 2 * n := by(have := le_trans (le_max_right _ _)
 hn; om); hv hia4 : 4 ≤ iak (2 * n) := by(bn hlt; have := (ials (2 * n) 2).mp zO; have := aml (show 2 ≤ 3 by om) 2; om);
 hv h := c1 n (le_trans (le_max_left _ _) hn); rw [nc1] at h; hv hp : 2 ^ iak (2 * n) = 16 * 2 ^ (iak (2 * n) -
 4) := by(nth_rw 1 [show invAck (2 * n) = (invAck (2 * n) - 4) + 4 by om]; rw [npa]; rg); rw [hp]; have := zml 16 h;
 lo [this])
private theorem b7 : ∀ (i j : Nat), 1 ≤ i → 1 ≤ j → (pettieS5BN i j).1 ≤ (pettieS5BN i (j + 1)).1
 | 0, _, hi, _ => by(om)
 | 1, j, _, hj => by cases j with | zero => om | succ j' =>
  hv hBe : (pettieS5BN 1 (j' + 2)).1 = (nbn 1 0 (nbn 1 1 (j' + 1)).1).1 * 2 * (nbn 1 1 (j' + 1)).1 := by(so [pettieS5BN,
   nivEvenBN]); have := (nivEven_props 1 0 (nbn 1 1 (j' + 1)).1 (nivEven_props 1 1 (j' + 1) zO).2.1).2.1; rw [hBe,
   pettieS5BN]; ex zlm _ zO
 | i + 2, j, _, hj => by cases j with | zero => om | succ j' =>
  let z := (pettieS5BN (i + 2) (j' + 1)).1; let B4 := (nbn 1 (i + 2) z).1; let N4 := (nbn 1 (i + 2) z).2; let
   Btop := (pettieS5BN (i + 1) N4).1; hv h4 := nivEven_props 1 (i + 2) z (pettieS5_props (i + 2) (j' + 1) zO zO).2.1;
   hv ht := pettieS5_props (i + 1) N4 zO h4.2.2.1; rw [show (pettieS5BN (i + 2) (j' + 2)).1 = Btop * (2 * B4 + 2 * (B4 /
   2 ^ (i + 2))) * z by so [pettieS5BN, z, B4, N4, Btop]]; ex zlm z (nmp ht.2.1 by(have := h4.2.1; om))
/-- Pettie (2015) Thm 1.2 & §6 (`doi:10.1145/2794075`): order-5 lower bound `n α(2n) 2^{α(2n)} ≤ 128 λ_5(n)`. -/
theorem pettie15_lambda5_lower : ∃ N₀ : Nat, ∀ n ≥ N₀, n * invAck (2 * n) * 2 ^ invAck (2 * n) ≤ 128 * dsLambda 5
 n := by
 let Nseq : Nat → Nat := fun i => (pettieS5BN i (pxi i)).2; let f : Nat → Nat := fun i => i * 2 ^ i; hv hxip : ∀ i :
  Nat, 1 ≤ pxi i := fun _ => nmp (npp zO) (npp zO); hv hBN : ∀ i ≥ 3, (pettieS5BN i (pxi i)).1 ≤ Nseq i := fun i
  hi => Nat.le_of_mul_le_mul_left (pettieS5_props i (pxi i) zO (hxip i)).2.2.2.2.2.2.2.2.2.1 (hxip i)
 hv hBm : ∀ i ≥ 2, pm5 i ≤ (pettieS5BN i (pxi i)).1 := fun i hi => by
  hv hm : ∀ j, 1 ≤ j → (pettieS5BN i 1).1 ≤ (pettieS5BN i j).1 := fun j hj => by
   induction j with
   | zero => om
   | succ j ih => cases j with
   | zero => ex le_refl _
   | succ j' => ex zlt (ih zO) (b7 i (j' + 1) zO zO)
  hv hb : (pettieS5BN i 1).1 = pm5 i := by(ob ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by(om)⟩; so [pettieS5BN]); rw [←
   hb]; ex hm (pxi i) (hxip i)
 hv hNu : ∀ M : Nat, ∃ i ≥ 3, M < Nseq i := fun M => ⟨M + 3, by(om), by
    hv h1 : 2 ^ (M + 3) ≤ pm5 (M + 3) := by(unfold pettieMu5; so [show ¬ M + 3 ≤ 1 by om, ↓reduceIte]; have := zlm (2 ^
     (M + 3)) (by om : 0 < 2 * (M + 3) - 3); om)
    have := hBm (M + 3) zO; have := hBN (M + 3) zO; have := x4 (M + 3); om⟩
 hv hNa : ∀ i ≥ 3, 2 * Nseq i ≤ ackP (i + 3) 2 := fun i hi => by
  ob ⟨hl, _, _, _, _, _, hw, hap, hc, _, hack⟩ := pettieS5_props i (pxi i) zO (hxip i); hv hfle := r0 hap hc
  hv hfl : (pettieS5 i (pxi i)).flatten.length ≤ pxi i * (pettieS5BN i (pxi i)).1 := by
   rw [← hl]; generalize pettieS5 i (pettieXi i) = L at hw; induction L with | nil => simp | cons b bs ih =>
    so [lfc, lla, llc]; have := hw b lm0; have := ih fun x hx => hw x (lm1 _ hx); rw [nma, Nat.mul_one]; om
  hv hm2 : 2 ≤ pm5 i := by(unfold pettieMu5; so [show ¬ i ≤ 1 by om, ↓reduceIte]; om); hv h2N : 2 * Nseq i ≤ pxi i *
   (pettieS5BN i (pxi i)).1 := by(have : 2 * Nseq i ≤ Nseq i * pm5 i := by(rw [nmc]; ex zml _ hm2); dsimp only [Nseq]
   at this ⊢; om)
  hv hxac : 2 * pxi i + 3 ≤ ackP (i + 2) 2 := by
   hv hch : nch (i + 1) 2 ≤ i * i := by(have := x7 (i + 1); rw [show i + 1 - 1 = i by om] at this; nl); hv h3 : 3 ^ i ≤
    2 ^ (2 * i) := zlt (zpl (by om : 3 ≤ 4) i) by(rw [show (4 : Nat) = 2 ^ 2 by dc, ← Nat.pow_mul]); hv hxp : pxi i ≤ 2
    ^ (i * i + 2 * i) := by(unfold pettieXi; rw [Nat.add_comm (i * i), npa]; ex zmm h3 (zpr zO hch))
   hv hexp : i * i + 2 * i + 2 ≤ 2 ^ (i + 4) := by
    hv ha : ∀ n : Nat, n * n + 2 * n + 2 ≤ 2 ^ (n + 4) := fun n => by
     induction n with | zero => dc | succ n ih => cases n with | zero => dc | succ m =>
      hv hs : (m + 1 + 1) * (m + 1 + 1) + 2 * (m + 1 + 1) + 2 ≤ 2 * ((m + 1) * (m + 1) + 2 * (m + 1) + 2) := by(nl);
       hv hp : 2 ^ (m + 1 + 1 + 4) = 2 * 2 ^ (m + 1 + 4) := by(rw [show m + 1 + 1 + 4 = (m + 1 + 4) + 1 by om, nps];
       rg); rw [hp]; om
    ex ha i
   hv h2j3 : 2 * pxi i + 3 ≤ 2 ^ (i * i + 2 * i + 2) := by(rw [npa]; so [Nat.reducePow]; have : 4 ≤ 2 ^ (i * i + 2 *
    i) := by(simpa using zpr (by om : 0 < 2) (by nl : 2 ≤ i * i + 2 * i)); om); ex zlt h2j3 (o3 i _ hexp)
  hv hBa : (pettieS5BN i (pxi i)).1 ≤ ackP (i + 1) (ackP (i + 2) 2 - 1) := zlt zO (zlt hack (amr (i + 1) zO)); hv hs3 :
   ackP (i + 2) 3 ≤ ackP (i + 3) 2 := by(rw [ass (i + 2) 1, ac1 (i + 3)]; have : 32 ≤ 2 ^ (i + 3 + 2) := by(simpa using
   zpr (by om : 0 < 2) (show 5 ≤ i + 3 + 2 by om)); ex zlt (amr (i + 2) zO) (zlm _ zO)); ex zlt h2N (zlt (zlt (zmm
   (by om : pxi i ≤ ackP (i + 2) 2) hBa) (ass (i + 1) 2).symm.le) hs3)
 hv hNl : ∀ i ≥ 3, f i * Nseq i ≤ 1 * dsl 5 (Nseq i) := fun i hi => by(ob ⟨hl, _, _, hnd, ha, _, _, hap, hc, _,
  _⟩ := pettieS5_props i (pxi i) zO (hxip i); hv hbl := a3 hnd ha hap; rw [r0 hap hc, hl] at hbl; hv hmg : i * 2 ^ i + 1
  ≤ pm5 i := by(unfold pettieMu5; so [show ¬ i ≤ 1 by om, ↓reduceIte]; have := zmr (2 ^ i) (by om : i ≤ 2 * i - 3); om);
  hv hmu := zml (Nseq i) hmg; rw [nma, Nat.mul_one] at hmu; have := hBN i hi; dsimp only [Nseq, f] at *; rw
  [Nat.one_mul, nmc]; om); rf ⟨max (Nseq 3) (ackP 8 2 + 1), fun n hn => ?_⟩; hv hn2 : ackP 8 2 < 2 *
  n := by(have := le_trans (le_max_right _ _) hn; om); hv hia : 10 ≤ iak (2 * n) := by(bn hlt; have := (ials (2 * n)
  8).mp zO; om); hv hsc := u5 (s := 5) (shift := 3) (c_mul := 1) (k₀ := 3) zO Nseq f (fun h => zmm h (zpr zO h)) (fun i
  hi => (pettieS5_props i (pxi i) zO (hxip i)).2.2.1) hNu hNa hNl n (le_trans (le_max_left _ _) hn); dsimp [f] at hsc;
  hv hp : 2 ^ iak (2 * n) = 32 * 2 ^ (iak (2 * n) - 5) := by(nth_rw 1 [show invAck (2 * n) = (invAck (2 * n) - 5) +
  5 by om]; rw [npa]; rg); rw [hp]; hv h1 := zmr (32 * 2 ^ (iak (2 * n) - 5)) (zml n
  (by om : iak (2 * n) ≤ 2 * (iak (2 * n) - 5))); rw [show n * (2 * (invAck (2 * n) - 5)) * (32 * 2 ^ (invAck (2 * n) -
  5)) = 64 * ((invAck (2 * n) - 5) * 2 ^ (invAck (2 * n) - 5) * n) by rg] at h1; rw [show 128 * dsLambda 5 n = 64 * (2 *
  dsLambda 5 n) by rg]; ex zlt h1 (zml 64 hsc)
/-- Pettie (2015) Thm 1.2 (`doi:10.1145/2794075`): exact order-5 asymptotic `λ_5(n) = Θ(n α(n) 2^{α(n)})`. -/
theorem pettie15_thm1_2_lambda5_theta : ∃ (C_lo C_up N₀ : Nat), 0 < C_lo ∧ 0 < C_up ∧ ∀ n ≥ N₀, n * invAck (2 * n) * 2 ^
 invAck (2 * n) ≤ C_lo * dsLambda 5 n ∧ dsLambda 5 n ≤ C_up * n * invAck (2 * n) * 2 ^ invAck (2 * n) := by(ob ⟨N₁,
 hlb⟩ := pettie15_lambda5_lower; ob ⟨Cu, hCu, hup⟩ := pettie15_thm7_9_lambda5_upper; ex ⟨128, Cu, max N₁ 1, by(om), hCu,
 fun n hn => ⟨hlb n (le_trans (le_max_left _ _) hn), hup n⟩⟩)
/-- Unified higher-order Davenport–Schinzel hierarchy (Agarwal–Sharir–Shor '89, Nivasch '10, Pettie '11/'15, `s ≥ 4`).
-/
theorem agarwal_sharir_shor_nivasch_pettie_general_bounds (s : Nat) (hs : 4 ≤ s) :
  let t := (s - 2) / 2
  ∃ C N₀ : Nat, 1 ≤ C ∧ ∀ n ≥ N₀, n * 2 ^ Nat.choose (invAck (2 * n) - 4) t ≤ 4 * dsLambda s n ∧ dsLambda s n ≤ C * n *
   (invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) * 2 ^ Nat.choose (invAck (2 * n) + t + 4) t := by
 dsimp only; set t := (s - 2) / 2; hv ht : 1 ≤ t := by(om); ob ⟨N₀, c3⟩ := nivasch10_even_order_lower t ht; bc hev : s %
  2 = 0; ex by(hv c1 : s = 2 * t + 2 := zO; ob ⟨C, hC, c2⟩ := agarwal_sharir_shor_pettie_upper.1 t ht; rf ⟨C, N₀, hC,
  fun n hn => ⟨by(rw [c1]; ex c3 n hn), ?_⟩⟩; hv hp : 1 ≤ (iak (2 * n)) ^ ((t + 1) * (t + 2) / 2) := zop _ _ (iap _); rw
  [c1]; ex zlt (c2 n) by(rw [show C * n * 2 ^ Nat.choose (invAck (2 * n) + t + 4) t = C * n * 1 * 2 ^ Nat.choose (invAck
  (2 * n) + t + 4) t by rg]; ex zmr _ (zml _ hp))); ex by(hv c1 : s = 2 * t + 3 := zO; ob ⟨C, hC,
  c2⟩ := agarwal_sharir_shor_pettie_upper.2 t ht; ex ⟨C, N₀, hC, fun n hn => ⟨zlt (c3 n hn) (zml 4 (dsLambda_mono_order
  zO n)), by(rw [c1]; ex c2 n)⟩⟩)
end PNP.DavenportSchinzelHigherOrderPettieCore
