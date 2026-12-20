/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15PreservationTheorem

/-!
# AOTPS Saturation Complexity Core (Clemente et al. 2015, Theorem 3)

Self-contained zero-Mathlib core for the exponential tower arithmetic and general order-`n`
saturation state-space and transition-relation upper bounds from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 3.2.

## Contents

1. **Exponential Tower `nexp` and Elementary Cardinality Lemmas:**
   - Iterated base-2 exponential `nexp`, monotonicity, linear-to-tower absorption,
     polynomial-exponent recurrence solver, list/product length bounds, and exact
     `satAutB` / `satAut0` transition-table cardinality bounds.
2. **General Order-`n` AOTPS Complexity (`Theorem 3`, `n`-EXPTIME Upper Bound):**
   - Exact layer-by-layer recurrence on `satRawPrefix`, order-0 non-blowup under
     `OrderPositive`, `(n-1)`-fold exponential bound on `satStateAllList`, and
     `n`-fold exponential bound on `satAutB.trans`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Exponential Tower `nexp` and Elementary Cardinality Lemmas -/

/-- Transparency-safe length preservation for `List.map`. -/
theorem list_map_length {alpha beta : Type} (f : alpha -> beta) :
    forall xs : List alpha, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_map_length f xs)

/-- Iterated base-2 exponential tower: `nexp 0 x = x` and `nexp (k + 1) x = 2 ^ nexp k x`. -/
def nexp : Nat -> Nat -> Nat
  | 0, x => x
  | k + 1, x => 2 ^ nexp k x

/-- `nexp k x` is monotone in its base argument `x`. -/
theorem nexp_mono_right : forall (k : Nat) {x y : Nat}, x <= y -> nexp k x <= nexp k y
  | 0, _, _, h => h
  | k + 1, _, _, h => Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (nexp_mono_right k h)

/-- Every natural number `x` satisfies `x <= 2 ^ x`. -/
theorem le_two_pow : forall x : Nat, x <= 2 ^ x
  | 0 => Nat.zero_le 1
  | x + 1 => by
      have ih := le_two_pow x
      have hpos : 1 <= 2 ^ x := Nat.pow_pos (Nat.zero_lt_succ 1)
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih hpos

/-- Every natural number `m` satisfies `2 * m + 2 <= 2 ^ (m + 2)`. -/
theorem two_mul_add_two_le_two_pow : forall m : Nat, 2 * m + 2 <= 2 ^ (m + 2)
  | 0 => by decide
  | m + 1 => by
      have ih := two_mul_add_two_le_two_pow m
      have h2le : 2 <= 2 ^ (m + 2) := Nat.le_trans (Nat.le_add_left 2 (2 * m)) ih
      have hlhs : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
      have hrhs : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) := by
        have hidx : m + 1 + 2 = (m + 2) + 1 := by rw [Nat.add_right_comm]
        rw [hidx, Nat.pow_succ, Nat.mul_two]
      rw [hlhs, hrhs]
      exact Nat.add_le_add ih h2le

/-- `nexp k x` is monotone in its height `k`. -/
theorem nexp_le_nexp_succ (k x : Nat) : nexp k x <= nexp (k + 1) x :=
  le_two_pow (nexp k x)

/-- Power monotonicity in the base for `Nat`. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a <= b) : forall k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

/-- Every positive base `b >= 1` satisfies `1 <= b ^ k`. -/
theorem nat_one_le_pow {b : Nat} (hb : 1 <= b) (k : Nat) : 1 <= b ^ k :=
  Nat.pow_pos hb

/-- Absorbing a recurrence `f (g + 1) <= f g + B + R * (2 ^ f g) ^ d` into the `nexp` tower. -/
theorem tower_recurrence_bound (f : Nat -> Nat) (B R d : Nat)
    (h0 : f 0 <= B)
    (hstep : forall g : Nat, f (g + 1) <= f g + B + R * (2 ^ f g) ^ d) :
    forall g : Nat,
      (d + 2) * f g + ((d + 2) * (1 + B + R) + 2) <=
        nexp g ((d + 2) * B + ((d + 2) * (1 + B + R) + 2)) := by
  let M := (d + 2) * (1 + B + R)
  let A := M + 2
  intro g; induction g with
  | zero =>
      dsimp only [nexp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (d + 2) h0) A
  | succ g ih =>
      dsimp only [nexp]
      have hpow : (2 ^ f g) ^ d = 2 ^ (d * f g) := by
        rw [<- Nat.pow_mul, Nat.mul_comm]
      have hs1 : (d + 2) * f (g + 1) + A <=
          (d + 2) * f g + (d + 2) * B + (d + 2) * R * 2 ^ (d * f g) + A := by
        have hm := Nat.mul_le_mul_left (d + 2) (hstep g)
        rw [Nat.mul_add, Nat.mul_add, hpow, <- Nat.mul_assoc] at hm
        exact Nat.add_le_add_right hm A
      let E := (d + 1) * f g
      have hE_ge_f : f g <= E := by
        dsimp only [E]
        have h1 : 1 * f g <= (d + 1) * f g :=
          Nat.mul_le_mul_right (f g) (Nat.succ_le_succ (Nat.zero_le d))
        rw [Nat.one_mul] at h1; exact h1
      have hE_ge_df : d * f g <= E := Nat.mul_le_mul_right (f g) (Nat.le_succ d)
      have h2E_pos : 1 <= 2 ^ E := Nat.pow_pos (Nat.zero_lt_succ 1)
      have ht1 : (d + 2) * f g <= (d + 2) * 2 ^ E :=
        Nat.mul_le_mul_left (d + 2)
          (Nat.le_trans (le_two_pow (f g)) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hE_ge_f))
      have ht2 : (d + 2) * B <= (d + 2) * B * 2 ^ E := by
        have h := Nat.mul_le_mul_left ((d + 2) * B) h2E_pos
        rw [Nat.mul_one] at h; exact h
      have ht3 : (d + 2) * R * 2 ^ (d * f g) <= (d + 2) * R * 2 ^ E :=
        Nat.mul_le_mul_left ((d + 2) * R) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hE_ge_df)
      have ht4 : A <= A * 2 ^ E := by
        have h := Nat.mul_le_mul_left A h2E_pos
        rw [Nat.mul_one] at h; exact h
      have hM : M = (d + 2) + (d + 2) * B + (d + 2) * R := by
        dsimp only [M]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hcombine : (d + 2) * 2 ^ E + (d + 2) * B * 2 ^ E + (d + 2) * R * 2 ^ E + A * 2 ^ E =
          (M + A) * 2 ^ E := by
        conv => rhs; rw [hM, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have hsum : (d + 2) * f g + (d + 2) * B + (d + 2) * R * 2 ^ (d * f g) + A <= (M + A) * 2 ^ E := by
        rw [<- hcombine]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4
      have hMA : M + A <= 2 ^ A := by
        have h2m : M + A = 2 * M + 2 := by
          dsimp only [A]; rw [Nat.two_mul, Nat.add_assoc]
        rw [h2m]; exact two_mul_add_two_le_two_pow M
      have hmul : (M + A) * 2 ^ E <= 2 ^ (E + A) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ E) (2 ^ A)]
        exact Nat.mul_le_mul_right (2 ^ E) hMA
      have hEA : E + A <= (d + 2) * f g + A :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (f g) (Nat.le_succ (d + 1))) A
      exact Nat.le_trans hs1 (Nat.le_trans hsum (Nat.le_trans hmul
        (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_trans hEA ih))))

/-- Absorbing a polynomial-exponent recurrence `f (g + 1) <= f g + B + R * (f g) ^ d` into a
    doubly-exponential bound `(B + R + 2) ^ ((d + 2) ^ g)`. -/
theorem poly_recurrence_bound (f : Nat -> Nat) (B R d : Nat)
    (h0 : f 0 <= B)
    (hstep : forall g : Nat, f (g + 1) <= f g + B + R * (f g) ^ d) :
    forall g : Nat, f g <= (B + R + 2) ^ ((d + 2) ^ g) := by
  let K := B + R + 2
  let D := d + 2
  have hKpos : 1 <= K := Nat.succ_le_succ (Nat.zero_le _)
  have hDpos : 1 <= D := Nat.succ_le_succ (Nat.zero_le _)
  intro g; induction g with
  | zero =>
      simp only [Nat.pow_zero, Nat.pow_one]
      exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right B R) (Nat.le_add_right (B + R) 2))
  | succ g ih =>
      let E := D ^ g
      have hEpos : 1 <= E := nat_one_le_pow hDpos g
      have hKE_pos : 1 <= K ^ ((d + 1) * E) := nat_one_le_pow hKpos _
      have ht1 : f g <= 1 * K ^ ((d + 1) * E) := by
        rw [Nat.one_mul]
        have h1 : E <= (d + 1) * E := by
          have h := Nat.mul_le_mul_right E (Nat.succ_le_succ (Nat.zero_le d))
          rw [Nat.one_mul] at h; exact h
        exact Nat.le_trans ih (Nat.pow_le_pow_right hKpos h1)
      have ht2 : B <= B * K ^ ((d + 1) * E) := by
        have h := Nat.mul_le_mul_left B hKE_pos
        rw [Nat.mul_one] at h; exact h
      have ht3 : R * (f g) ^ d <= R * K ^ ((d + 1) * E) := by
        have hpow : (f g) ^ d <= K ^ (d * E) := by
          have hp := nat_pow_le_pow_left ih d
          rw [<- Nat.pow_mul, Nat.mul_comm E d] at hp; exact hp
        exact Nat.mul_le_mul_left R (Nat.le_trans hpow
          (Nat.pow_le_pow_right hKpos (Nat.mul_le_mul_right E (Nat.le_succ d))))
      have hsum : f g + B + R * (f g) ^ d <= (1 + B + R) * K ^ ((d + 1) * E) := by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
      have h1BR : 1 + B + R <= K := by
        dsimp only [K]
        rw [Nat.add_assoc, Nat.add_comm 1 (B + R)]
        exact Nat.add_le_add_left (Nat.le_succ 1) (B + R)
      have hmul : (1 + B + R) * K ^ ((d + 1) * E) <= K ^ ((d + 1) * E + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm _ K]
        exact Nat.mul_le_mul_right _ h1BR
      have hexp : (d + 1) * E + 1 <= D ^ (g + 1) := by
        have hstepE : D ^ (g + 1) = (d + 1) * E + E := by
          dsimp only [E, D]
          rw [Nat.pow_succ, Nat.mul_comm _ (d + 2)]
          have hsplit : d + 2 = (d + 1) + 1 := rfl
          rw [hsplit, Nat.add_mul, Nat.one_mul]
        rw [hstepE]
        exact Nat.add_le_add_left hEpos ((d + 1) * E)
      exact Nat.le_trans (hstep g) (Nat.le_trans hsum (Nat.le_trans hmul
        (Nat.pow_le_pow_right hKpos hexp)))

/-- Length of `listDedup xs` is at most `xs.length`. -/
theorem listDedup_length_le {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha, (listDedup xs).length <= xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [listDedup]
      cases (listDedup xs).contains x with
      | true => exact Nat.le_trans (listDedup_length_le xs) (Nat.le_succ _)
      | false => exact Nat.succ_le_succ (listDedup_length_le xs)

/-- Length of `xs.filterMap f` is at most `xs.length`. -/
theorem filterMap_length_le {alpha beta : Type} (f : alpha -> Option beta) :
    forall xs : List alpha, (xs.filterMap f).length <= xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [List.filterMap]
      cases f x with
      | none => exact Nat.le_trans (filterMap_length_le f xs) (Nat.le_succ _)
      | some _ => exact Nat.succ_le_succ (filterMap_length_le f xs)

/-- Sum of a mapped list is bounded by `xs.length * c` when every mapped entry is at most `c`. -/
theorem sum_map_le_mul {alpha : Type} (f : alpha -> Nat) (c : Nat) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> f x <= c) ->
      (xs.map f).sum <= xs.length * c
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (xs.length * c) c]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (sum_map_le_mul f c xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Product of a list of natural numbers is bounded by `c ^ xs.length` when every entry is at most `c`. -/
theorem prod_le_pow {c : Nat} :
    forall xs : List Nat, (forall n, Membership.mem xs n -> n <= c) -> xs.prod <= c ^ xs.length
  | [], _ => Nat.le_refl 1
  | n :: xs, h => by
      simp only [List.prod_cons, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (c ^ xs.length) c]
      exact Nat.mul_le_mul (h n (List.mem_cons_self ..))
        (prod_le_pow xs (fun m hm => h m (List.mem_cons_of_mem n hm)))

/-- Length of `indexedRulesAux offset xs` equals `xs.length`. -/
theorem indexedRulesAux_length {alpha : Type} :
    forall (offset : Nat) (xs : List alpha), (indexedRulesAux offset xs).length = xs.length
  | _, [] => rfl
  | offset, _ :: xs => congrArg Nat.succ (indexedRulesAux_length (offset + 1) xs)

/-- Length of `indexedRules sys` equals `sys.rules.length`. -/
theorem indexedRules_length {Sigma P : Type} (sys : AOTPS Sigma P) :
    (indexedRules sys).length = sys.rules.length :=
  indexedRulesAux_length 0 sys.rules

/-- Length of `listProd xss` is at most `c ^ xss.length` when every factor has length at most `c`. -/
theorem listProd_length_le {alpha : Type} {c : Nat} (xss : List (List alpha))
    (h : forall xs, Membership.mem xss xs -> xs.length <= c) :
    (listProd xss).length <= c ^ xss.length := by
  rw [listProd_length]
  have hlen : (xss.map List.length).length = xss.length := list_map_length List.length xss
  rw [<- hlen]
  refine prod_le_pow (xss.map List.length) (fun n hn => ?_)
  match List.mem_map.mp hn with
  | Exists.intro xs (And.intro hxs heq) => rw [<- heq]; exact h xs hxs

/-- Upper bound on the length of `(satAutLoop ...)` given `Nodup` and inclusion in `satTransUniverse`. -/
private theorem satAutLoop_nodup_sub {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (fuel : Nat) (added : List (ATATrans Sigma (SatState sys A))) (hadded),
      added.Nodup -> SetSub added (satTransUniverse sys A) ->
      (satAutLoop sys A embed hordMatch fuel added hadded).Nodup /\
      SetSub (satAutLoop sys A embed hordMatch fuel added hadded) (satTransUniverse sys A)
  | 0, _, _, hnd, hsub => And.intro hnd hsub
  | fuel + 1, added, hadded, hnd, hsub => by
      dsimp only [satAutLoop]
      let cur := satAutFromAdded sys A added hadded
      let fresh := listDedup ((satStepTrans sys A embed cur).filter (fun t => !(cur.trans.contains t)))
      cases he : fresh.isEmpty with
      | true => simp only [ite_true]; exact And.intro hnd hsub
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hdisj : forall a, Membership.mem added a -> Not (Membership.mem fresh a) := by
            intro a ha hfa; dsimp only [fresh] at hfa; rw [mem_listDedup_iff, List.mem_filter] at hfa
            have hct : cur.trans.contains a = true := List.contains_iff_mem.mpr (List.mem_append_right _ ha)
            have hf := hfa.2; rw [hct] at hf; cases hf
          have hnd2 : (added ++ fresh).Nodup := List.nodup_append.mpr
            (And.intro hnd (And.intro (nodup_listDedup _) (fun a ha b hb heq => by subst heq; exact hdisj a ha hb)))
          have hsub2 : SetSub (added ++ fresh) (satTransUniverse sys A) := fun a ha => by
            cases List.mem_append.mp ha with
            | inl h1 => exact hsub a h1
            | inr h2 =>
                dsimp only [fresh] at h2; rw [mem_listDedup_iff, List.mem_filter] at h2
                exact satStepTrans_sub_universe sys A embed hordMatch cur a h2.1
          exact satAutLoop_nodup_sub sys A embed hordMatch fuel (added ++ fresh) _ hnd2 hsub2

/-- Exact transition count bound for `satAutB`: added transitions never exceed `satFuelBound sys A`. -/
theorem satAutB_trans_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    (satAutB sys A embed hordMatch).trans.length <=
      (satAut0 sys A).trans.length + satFuelBound sys A := by
  dsimp only [satAutB, satAutFromAdded]
  rw [List.length_append]
  have hns := satAutLoop_nodup_sub sys A embed hordMatch (satFuelBound sys A) []
    (fun _ h => by cases h) List.nodup_nil (setSub_nil _)
  have hle := (nodup_sub_length_le _ (satTransUniverse sys A) hns.1 hns.2).1
  rw [satTransUniverse_length] at hle
  exact Nat.add_le_add_left hle _

/-- Linear bound on the initial transition table `(satAut0 sys A).trans.length`. -/
theorem satAut0_trans_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satAut0 sys A).trans.length <=
      A.trans.length + (sys.orderBound + 1) * (FinAlpha.univ : List Sigma).length +
        (lhsPatSubterms sys).length := by
  dsimp only [satAut0]
  rw [List.length_append, List.length_append]
  have h1 : (satOrigTrans sys A).length = A.trans.length := list_map_length _ A.trans
  have h2 : (satUnivTrans sys A).length <= (sys.orderBound + 1) * (FinAlpha.univ : List Sigma).length := by
    unfold satUnivTrans; rw [flatMap_length]
    have hsum := sum_map_le_mul (fun m =>
      (if hm : m <= sys.orderBound then
        ((FinAlpha.univ : List Sigma).filter (fun b => sys.sym.ord b == m)).map (fun b =>
          ({ state := univOrdSat sys A m hm
             sym := b
             children := List.replicate (sys.sym.rank b) [] } : ATATrans Sigma (SatState sys A)))
      else []).length) (FinAlpha.univ : List Sigma).length (List.range (sys.orderBound + 1)) (fun m _ => by
        split
        . rw [list_map_length]; exact List.length_filter_le _ _
        . exact Nat.zero_le _)
    rw [List.length_range] at hsum; exact hsum
  have h3 : (satPatTrans sys A).length <= (lhsPatSubterms sys).length := filterMap_length_le _ _
  rw [h1]
  exact Nat.add_le_add (Nat.add_le_add_left h2 _) h3

/-! ## Section 2: General Order-`n` AOTPS Complexity (`Theorem 3`) -/

/-- Maximum symbol arity across the finite alphabet `Sigma`. -/
def maxSymbolRank {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P) : Nat :=
  listMax ((FinAlpha.univ : List Sigma).map sys.sym.rank)

/-- Every symbol `a : Sigma` has `sys.sym.rank a <= maxSymbolRank sys`. -/
theorem sym_rank_le_maxSymbolRank {Sigma P : Type} [FinAlpha Sigma]
    (sys : AOTPS Sigma P) (a : Sigma) : sys.sym.rank a <= maxSymbolRank sys :=
  mem_le_listMax (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))

/-- Every deep rule in `sys` has at most `maxSymbolRank sys - 1` outer arguments. -/
theorem deep_outerArgs_length_le {Sigma P : Type} [FinAlpha Sigma]
    (sys : AOTPS Sigma P) {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {a lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hlhs : rl.lhs = .deep a leftArgs lookRoot lookArgs rightArgs) :
    rl.lhs.outerArgs.length <= maxSymbolRank sys - 1 := by
  have hwf := (sys.rules_wf rl hrl).1
  rw [hlhs, RuleLHS.toTerm] at hwf
  cases hwf with
  | app hlen _ =>
      rw [hlhs, RuleLHS.outerArgs]
      simp only [List.length_append, List.length_singleton] at hlen
      rw [List.length_append]
      have hrank : sys.sym.rank a <= maxSymbolRank sys := sym_rank_le_maxSymbolRank sys a
      have hplus : (leftArgs.length + rightArgs.length) + 1 <= maxSymbolRank sys := by
        rw [Nat.add_right_comm, hlen]; exact hrank
      exact Nat.le_sub_of_add_le hplus

/-- Per-layer base state count `|Q| + 1 + |lhsPatSubterms sys|` (excluding deep states). -/
def layerBaseCount {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) (_A : AltTreeAutomaton sys.sym Q) : Nat :=
  (FinAlpha.univ : List Q).length + 1 + (lhsPatSubterms sys).length

/-- Paper order convention `1 <= ord <= n`: every symbol and automaton state has positive order. -/
def OrderPositive {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Prop :=
  (forall a : Sigma, 1 <= sys.sym.ord a) /\ (forall q : Q, 1 <= A.stateOrd q)

/-- Length bound on `deepOuterArgCands` products for any deep rule and prior state pool `prev`. -/
theorem deep_rule_listProd_length_le {Sigma P Q : Type} [FinAlpha Sigma]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) {rl : AOTPSRule sys.sym P}
    (hrl : Membership.mem sys.rules rl)
    {a lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hlhs : rl.lhs = .deep a leftArgs lookRoot lookArgs rightArgs) :
    (listProd (deepOuterArgCands sys A prev rl)).length <=
      (2 ^ prev.length) ^ (maxSymbolRank sys - 1) := by
  have hfac : forall xs : List (List (RawSatState Sigma P Q)),
      Membership.mem (deepOuterArgCands sys A prev rl) xs -> xs.length <= 2 ^ prev.length := by
    intro xs hxs
    unfold deepOuterArgCands at hxs
    match List.mem_map.mp hxs with
    | Exists.intro u (And.intro _ heq) =>
        rw [<- heq]
        cases relGroundB u rl.rhs with
        | true => simp only [ite_true]; exact Nat.pow_pos (Nat.zero_lt_succ 1)
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases u with
            | app _ _ => exact Nat.pow_pos (Nat.zero_lt_succ 1)
            | var x =>
                rw [satAllSubsets_length]
                exact Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (List.length_filter_le _ _)
  have hlp := listProd_length_le (c := 2 ^ prev.length) (deepOuterArgCands sys A prev rl) hfac
  have hlen : (deepOuterArgCands sys A prev rl).length = rl.lhs.outerArgs.length :=
    list_map_length _ rl.lhs.outerArgs
  rw [hlen] at hlp
  exact Nat.le_trans hlp (Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1))
    (deep_outerArgs_length_le sys hrl hlhs))

/-- Per-layer cardinality bound on `satRawLayer sys A gap prev`. -/
theorem satRawLayer_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) :
    (satRawLayer sys A gap prev).length <=
      layerBaseCount sys A + sys.rules.length * (2 ^ prev.length) ^ (maxSymbolRank sys - 1) := by
  unfold satRawLayer
  refine Nat.le_trans (listDedup_length_le _) ?_
  rw [List.length_append, List.length_append, List.length_append]
  have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == satMaxOrd sys A - gap then some (RawSatState.orig (Sigma := Sigma) (P := P) q)
      else none)).length <=
      (FinAlpha.univ : List Q).length := filterMap_length_le _ _
  have h2 : (if satMaxOrd sys A - gap <= sys.orderBound then
      [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) (satMaxOrd sys A - gap)] else []).length <= 1 := by
    split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  have h3 : ((lhsPatSubterms sys).filterMap (fun v =>
      if termOrder sys.sym v == satMaxOrd sys A - gap then
        some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v)
      else none)).length <=
      (lhsPatSubterms sys).length := filterMap_length_le _ _
  have h4 : ((indexedRules sys).flatMap (fun pair =>
      match pair.2.lhs with
      | .shallow _ _ => []
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == satMaxOrd sys A - gap then
            (listProd (deepOuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
          else [])).length <=
      sys.rules.length * (2 ^ prev.length) ^ (maxSymbolRank sys - 1) := by
    rw [flatMap_length, <- indexedRules_length sys]
    refine sum_map_le_mul _ _ (indexedRules sys) (fun pair hpair => ?_)
    cases pair with | mk idx rl =>
    have hmemRl : Membership.mem sys.rules rl := by
      match (mem_indexedRules_iff sys idx rl).mp hpair with
      | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
    cases hlhs : rl.lhs with
    | shallow _ _ => exact Nat.zero_le _
    | deep a leftArgs lookRoot lookArgs rightArgs =>
        dsimp only; split
        . rw [list_map_length]
          exact deep_rule_listProd_length_le sys A prev hmemRl hlhs
        . exact Nat.zero_le _
  unfold layerBaseCount
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

/-- Base layer `gap = 0`: `satRawPrefix sys A 0` has linear size `<= layerBaseCount + |R|`. -/
theorem satRawPrefix_zero_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satRawPrefix sys A 0).length <= layerBaseCount sys A + sys.rules.length := by
  have h := satRawLayer_length_le sys A 0 []
  simp only [List.length_nil, Nat.pow_zero, Nat.one_pow, Nat.mul_one] at h
  exact h

/-- Inductive layer recurrence for `satRawPrefix sys A (g + 1)`. -/
theorem satRawPrefix_succ_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (g : Nat) :
    (satRawPrefix sys A (g + 1)).length <=
      (satRawPrefix sys A g).length + layerBaseCount sys A +
        sys.rules.length * (2 ^ (satRawPrefix sys A g).length) ^ (maxSymbolRank sys - 1) := by
  dsimp only [satRawPrefix]
  rw [List.length_append, Nat.add_assoc]
  exact Nat.add_le_add_left (satRawLayer_length_le sys A (g + 1) (satRawPrefix sys A g)) _

/-- Under `OrderPositive sys A`, the order-`0` layer adds at most `1` state (`univOrd 0`). -/
theorem satRawLayer_zero_ord_length_le {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (hpos : OrderPositive sys A) (prev : List (RawSatState Sigma P Q)) :
    (satRawLayer sys A (satMaxOrd sys A) prev).length <= 1 := by
  unfold satRawLayer
  refine Nat.le_trans (listDedup_length_le _) ?_
  rw [Nat.sub_self]
  have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == 0 then some (RawSatState.orig (Sigma := Sigma) (P := P) q) else none)) = [] := by
    have hgen : forall xs : List Q,
        xs.filterMap (fun q =>
          if A.stateOrd q == 0 then some (RawSatState.orig (Sigma := Sigma) (P := P) q) else none) = [] := by
      intro xs; induction xs with
      | nil => rfl
      | cons q qs ih =>
          have hne : (A.stateOrd q == 0) = false :=
            beq_false_of_ne (fun h => by have h1 := hpos.2 q; rw [h] at h1; exact Nat.not_lt_zero 0 h1)
          simp only [List.filterMap_cons, hne, Bool.false_eq_true, ite_false]; exact ih
    exact hgen FinAlpha.univ
  have h3 : ((lhsPatSubterms sys).filterMap (fun v =>
      if termOrder sys.sym v == 0 then some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v) else none)) =
      [] := by
    have hgen : forall xs : List (Term Sigma OVar),
        (forall v, Membership.mem xs v -> (!v.isVar) = true) ->
        xs.filterMap (fun v =>
          if termOrder sys.sym v == 0 then some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v)
          else none) = [] := by
      intro xs hnv; induction xs with
      | nil => rfl
      | cons v vs ih =>
          have hv : (!v.isVar) = true := hnv v (List.mem_cons_self ..)
          cases v with
          | var _ => simp [Term.isVar] at hv
          | app c cs =>
              have hne : (termOrder sys.sym (Term.app c cs) == 0) = false :=
                beq_false_of_ne (fun h => by
                  have h1 := hpos.1 c; dsimp only [termOrder] at h; rw [h] at h1; exact Nat.not_lt_zero 0 h1)
              simp only [List.filterMap_cons, hne, Bool.false_eq_true, ite_false]
              exact ih (fun u hu => hnv u (List.mem_cons_of_mem _ hu))
    exact hgen (lhsPatSubterms sys) (fun v hv => (lhsPatSubterms_wf sys hv).2.2.1)
  have h4 : ((indexedRules sys).flatMap (fun pair =>
      match pair.2.lhs with
      | .shallow _ _ => ([] : List (RawSatState Sigma P Q))
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == 0 then
            (listProd (deepOuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
          else [])).length <= 0 := by
    rw [flatMap_length]
    have hsum := sum_map_le_mul (fun pair : Prod Nat (AOTPSRule sys.sym P) =>
      (match pair.2.lhs with
      | .shallow _ _ => ([] : List (RawSatState Sigma P Q))
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == 0 then
            (listProd (deepOuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
          else []).length) 0 (indexedRules sys) (fun pr _ => by
        cases pr.2.lhs with
        | shallow _ _ => exact Nat.le_refl 0
        | deep _ _ lookRoot _ _ =>
            have hne : (sys.sym.ord lookRoot == 0) = false :=
              beq_false_of_ne (fun h => by have h1 := hpos.1 lookRoot; rw [h] at h1; exact Nat.not_lt_zero 0 h1)
            simp only [hne, Bool.false_eq_true, ite_false, List.length_nil]; exact Nat.le_refl 0)
    rw [Nat.mul_zero] at hsum; exact hsum
  rw [List.length_append, List.length_append, List.length_append]
  have h1l : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == 0 then some (RawSatState.orig (Sigma := Sigma) (P := P) q) else none)).length = 0 := by
    rw [h1]; rfl
  have h3l : ((lhsPatSubterms sys).filterMap (fun v =>
      if termOrder sys.sym v == 0 then
        some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v)
      else none)).length = 0 := by
    rw [h3]; rfl
  have h2l : (if 0 <= sys.orderBound then
      [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) 0] else []).length <= 1 := by
    split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  rw [h1l, h3l, Nat.zero_add, Nat.add_zero]
  exact Nat.le_trans (Nat.add_le_add h2l h4) (Nat.le_refl 1)

/-- Exact `satStateAllList` cardinality equals `(satRawUniv sys A).length`. -/
theorem satStateAllList_length_eq {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satStateAllList sys A).length = (satRawUniv sys A).length :=
  (list_map_length (alpha := SatState sys A) Subtype.val (satStateAllList sys A)).symm.trans
    (congrArg List.length (satStateAllList_map_val sys A))

/-- Base seed parameter `thm3Seed sys A` for Theorem 3's `nexp` tower upper bound. -/
def thm3Seed {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat :=
  let d := maxSymbolRank sys - 1
  let B := layerBaseCount sys A + sys.rules.length
  (d + 2) * B + ((d + 2) * (1 + B + sys.rules.length) + 2)

/-- Adding an offset `b` outside `nexp k a` is bounded by `nexp k (a + b)`. -/
theorem nexp_add_le : forall (k a b : Nat), nexp k a + b <= nexp k (a + b)
  | 0, _, _ => Nat.le_refl _
  | k + 1, a, b => by
      dsimp only [nexp]
      have h1 := nexp_add_le k a b
      have h2 : 2 ^ nexp k a + b <= 2 ^ (nexp k a + b) := by
        have ha : 1 <= 2 ^ nexp k a := Nat.pow_pos (Nat.zero_lt_succ 1)
        cases b with
        | zero => rw [Nat.add_zero, Nat.add_zero]; exact Nat.le_refl _
        | succ b' =>
            have hge : 1 <= 2 ^ b' := Nat.pow_pos (Nat.zero_lt_succ 1)
            have hsplit2 : 2 ^ (nexp k a + (b' + 1)) = 2 ^ nexp k a * 2 ^ b' + 2 ^ nexp k a * 2 ^ b' := by
              rw [Nat.pow_add, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
            rw [hsplit2]
            have hl : 2 ^ nexp k a <= 2 ^ nexp k a * 2 ^ b' := by
              have h := Nat.mul_le_mul_left (2 ^ nexp k a) hge; rw [Nat.mul_one] at h; exact h
            have hr : b' + 1 <= 2 ^ nexp k a * 2 ^ b' := by
              cases b' with
              | zero => rw [Nat.pow_zero, Nat.mul_one]; exact ha
              | succ b'' =>
                  have h2b : b'' + 1 + 1 <= 2 ^ (b'' + 1) := by
                    cases b'' with
                    | zero => decide
                    | succ c =>
                        have hprev := two_mul_add_two_le_two_pow c
                        have hc : c + 2 + 1 <= 2 * c + 2 + 1 := by
                          have hle : c + 2 <= 2 * c + 2 := by
                            rw [Nat.two_mul]
                            exact Nat.add_le_add_right (Nat.le_add_left c c) 2
                          exact Nat.add_le_add_right hle 1
                        have h2c : 2 * c + 2 + 1 <= 2 ^ (c + 2) := by
                          cases c with
                          | zero => decide
                          | succ d' =>
                              have hhd := two_mul_add_two_le_two_pow d'
                              have h1' : 2 * (d' + 1) + 2 + 1 = (2 * d' + 2) + 3 := by
                                rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, Nat.add_assoc]
                              have h3le : 3 <= 2 ^ (d' + 2) :=
                                Nat.le_trans (by decide : 3 <= 4)
                                  (Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
                                    (Nat.add_le_add_right (Nat.zero_le d') 2))
                              have hpoweq : 2 ^ (d' + 1 + 2) = 2 ^ (d' + 2) + 2 ^ (d' + 2) := by
                                have hidx : d' + 1 + 2 = (d' + 2) + 1 := by rw [Nat.add_right_comm]
                                rw [hidx, Nat.pow_succ, Nat.mul_two]
                              rw [h1', hpoweq]; exact Nat.add_le_add hhd h3le
                        exact Nat.le_trans hc h2c
                  have hm1 := Nat.mul_le_mul ha h2b
                  rw [Nat.one_mul] at hm1; exact hm1
            exact Nat.add_le_add hl hr
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h1)

/-- Theorem 3 (state-space tower bound): for any order-`n` AOTPS (`n = satMaxOrd sys A >= 1`)
    satisfying `OrderPositive sys A`, the saturated state space has size at most
    `nexp (n - 1) (thm3Seed sys A) + 1` (an `(n - 1)`-fold exponential). -/
theorem thm3_satState_tower_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (hpos : OrderPositive sys A) (hn : 1 <= satMaxOrd sys A) :
    (satStateAllList sys A).length <= nexp (satMaxOrd sys A - 1) (thm3Seed sys A) + 1 := by
  rw [satStateAllList_length_eq]
  unfold satRawUniv
  have hnSucc : satMaxOrd sys A = (satMaxOrd sys A - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hsplit : (satRawPrefix sys A (satMaxOrd sys A)).length <=
      (satRawPrefix sys A (satMaxOrd sys A - 1)).length + 1 := by
    conv => lhs; rw [hnSucc]
    dsimp only [satRawPrefix]
    rw [List.length_append, <- hnSucc]
    exact Nat.add_le_add_left (satRawLayer_zero_ord_length_le sys A hpos _) _
  let B := layerBaseCount sys A + sys.rules.length
  let d := maxSymbolRank sys - 1
  have hrec := tower_recurrence_bound (fun g => (satRawPrefix sys A g).length) B sys.rules.length d
    (satRawPrefix_zero_length_le sys A)
    (fun g => Nat.le_trans (satRawPrefix_succ_length_le sys A g)
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _))
    (satMaxOrd sys A - 1)
  have hle : (satRawPrefix sys A (satMaxOrd sys A - 1)).length <=
      nexp (satMaxOrd sys A - 1) (thm3Seed sys A) := by
    have hmul : 1 * (satRawPrefix sys A (satMaxOrd sys A - 1)).length <=
        (d + 2) * (satRawPrefix sys A (satMaxOrd sys A - 1)).length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
    rw [Nat.one_mul] at hmul
    exact Nat.le_trans (Nat.le_trans hmul (Nat.le_add_right _ _)) hrec
  exact Nat.le_trans hsplit (Nat.add_le_add_right hle 1)

/-- Elementary `satFuelBound` upper bound in terms of `|SatState|`, `|Sigma|`, and `maxSymbolRank`. -/
theorem satFuelBound_le_pow {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    satFuelBound sys A <=
      (satStateAllList sys A).length * (FinAlpha.univ : List Sigma).length *
        (2 ^ (satStateAllList sys A).length) ^ maxSymbolRank sys := by
  unfold satFuelBound
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  refine sum_map_le_mul _ _ FinAlpha.univ (fun a _ => ?_)
  exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) (sym_rank_le_maxSymbolRank sys a)

/-- Theorem 3 (transition-relation `n`-EXPTIME upper bound): for any order-`n` AOTPS
    (`n = satMaxOrd sys A >= 1`) satisfying `OrderPositive sys A`, the saturated transition
    count `(satAutB sys A embed hordMatch).trans.length` is bounded by an `n`-fold exponential. -/
theorem thm3_satAutB_trans_tower_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hpos : OrderPositive sys A) (hn : 1 <= satMaxOrd sys A) :
    (satAutB sys A embed hordMatch).trans.length <=
      (satAut0 sys A).trans.length +
        nexp (satMaxOrd sys A) (thm3Seed sys A + (FinAlpha.univ : List Sigma).length + maxSymbolRank sys + 4) := by
  refine Nat.le_trans (satAutB_trans_length_le sys A embed hordMatch) (Nat.add_le_add_left ?_ _)
  have hf := satFuelBound_le_pow sys A
  let S := (satStateAllList sys A).length
  let Sig := (FinAlpha.univ : List Sigma).length
  let m := maxSymbolRank sys
  let d := m - 1
  let B := layerBaseCount sys A + sys.rules.length
  let T := nexp (satMaxOrd sys A - 1) (thm3Seed sys A)
  have hstepExp : satFuelBound sys A <= 2 ^ (S + Sig + m * S) := by
    have hpow : (2 ^ S) ^ m = 2 ^ (m * S) := by rw [<- Nat.pow_mul, Nat.mul_comm]
    rw [hpow] at hf
    have h1 : S * Sig * 2 ^ (m * S) <= 2 ^ S * 2 ^ Sig * 2 ^ (m * S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_two_pow S) (le_two_pow Sig))
    rw [<- Nat.pow_add, <- Nat.pow_add] at h1
    exact Nat.le_trans hf h1
  have hbaseRec := tower_recurrence_bound (fun g => (satRawPrefix sys A g).length) B sys.rules.length d
    (satRawPrefix_zero_length_le sys A)
    (fun g => Nat.le_trans (satRawPrefix_succ_length_le sys A g)
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _))
    (satMaxOrd sys A - 1)
  have hSsplit : S <= (satRawPrefix sys A (satMaxOrd sys A - 1)).length + 1 := by
    dsimp only [S]; rw [satStateAllList_length_eq]; unfold satRawUniv
    have hnSucc : satMaxOrd sys A = (satMaxOrd sys A - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv => lhs; rw [hnSucc]
    dsimp only [satRawPrefix]; rw [List.length_append, <- hnSucc]
    exact Nat.add_le_add_left (satRawLayer_zero_ord_length_le sys A hpos _) _
  have hm_le : m + 1 <= d + 2 := by
    dsimp only [d]; cases m with
    | zero => decide
    | succ k => exact Nat.le_refl (k + 2)
  have hExpBound : S + Sig + m * S <=
      nexp (satMaxOrd sys A - 1) (thm3Seed sys A + Sig + m + 4) := by
    have h1 : S + m * S = (m + 1) * S := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h2 : S + Sig + m * S = (m + 1) * S + Sig := by
      rw [Nat.add_right_comm S Sig (m * S), h1]
    rw [h2]
    have h3 : (m + 1) * S <= (d + 2) * (satRawPrefix sys A (satMaxOrd sys A - 1)).length + (m + 1) := by
      have ha := Nat.mul_le_mul_left (m + 1) hSsplit
      rw [Nat.mul_add, Nat.mul_one] at ha
      exact Nat.le_trans ha (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) _)
    have h4 : (d + 2) * (satRawPrefix sys A (satMaxOrd sys A - 1)).length <= T :=
      Nat.le_trans (Nat.le_add_right _ _) hbaseRec
    have hrearr : T + (m + 1) + Sig = T + (Sig + m + 1) := by
      rw [Nat.add_right_comm T (m + 1) Sig, Nat.add_assoc T Sig (m + 1), <- Nat.add_assoc Sig m 1]
    have h5 : T + (m + 1) + Sig <= nexp (satMaxOrd sys A - 1) (thm3Seed sys A + Sig + m + 4) := by
      rw [hrearr]
      refine Nat.le_trans (nexp_add_le (satMaxOrd sys A - 1) (thm3Seed sys A) (Sig + m + 1))
        (nexp_mono_right (satMaxOrd sys A - 1) ?_)
      rw [<- Nat.add_assoc, <- Nat.add_assoc]
      exact Nat.add_le_add_left (by decide : 1 <= 4) _
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h3 (Nat.add_le_add_right h4 (m + 1))) Sig) h5
  have hnSucc : satMaxOrd sys A = (satMaxOrd sys A - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv => rhs; rw [hnSucc]; dsimp only [nexp]
  exact Nat.le_trans hstepExp (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hExpBound)

end PNP.ClementePSW15
