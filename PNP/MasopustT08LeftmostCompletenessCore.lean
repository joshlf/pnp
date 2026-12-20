/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MasopustT08PSCToCSGCore

/-!
# Leftmost Propagating Scattered Context Construction and Completeness (Masopust-Techet 2008)

Formalizes the Masopust and Techet (2008) Theorem 1 construction (`masopustPSCG G`) and
completeness proof (`G.toGrammar.Lang w -> (masopustPSCG G).langLM w`) for any strict
Kuroda normal form grammar `G : KNFGrammar N T`.

## Main Components

1. **Disjoint Marker Alphabet & Rule Construction (Section 1):**
   - `N1Sym`, `M5Stage`, `BarNT`, injective symbol maps `alphaSym`/`alphaG`, `kUsedN1` (`n >= 1`),
     `masopustPSCG G` (`Rules 1(a)-6(c)`), `RuleShape`, and `masopustPSCG_isPropagating`.
2. **Completeness (`G.toGrammar.Lang w -> (masopustPSCG G).langLM w`, Section 2):**
   - Length-1 initiation (`1(a)` via `knf_singleton_mem_iff`), length-`>= 2` initiation (`1(b)` via
     `knf_len2_step_iff`), repeated-symbol cursor navigation (`2(c) + 2(d) + 2(a)`), local
     simulation (`3(a-c)`, `4(a-c)`, `5(a-d)`), final unwrapping (`6(a-c)`), and `masopustPSCG_complete`.
-/

set_option autoImplicit false

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: List Helpers, BarNT Alphabet, and Masopust-Techet Rules -/

/-- Uniquely splits `L ++ [x] ++ R = g1 ++ [y] ++ g2` when `P` holds on `x, y` and fails on `L, R`. -/
theorem split_unique_pred {alpha : Type} (P : alpha -> Prop) {x y : alpha} {L R g1 g2 : List alpha}
    (_hx : P x) (hy : P y) (heq : L ++ [x] ++ R = g1 ++ [y] ++ g2)
    (hnL : forall z, P z -> NotMemL z L) (hnR : forall z, P z -> NotMemL z R) :
    x = y /\ g1 = L /\ g2 = R := by
  have heq' : L ++ ([x] ++ R) = (g1 ++ [y]) ++ g2 := by simpa only [List.append_assoc] using heq
  cases list_split_of_notMem heq' (hnL y hy) with
  | intro rest hr =>
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.append_nil, List.cons.injEq] at hr
      exact And.intro hr.2.1 (And.intro hr.1 hr.2.2.symm)
    | cons _ rest' =>
      simp only [List.cons_append, List.cons.injEq] at hr
      have hRy : R = rest' ++ [y] ++ g2 := by simpa only [List.nil_append, List.append_assoc] using hr.2.2
      exact absurd (by rw [hRy]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
        (hnR y hy)

/-- Matches leftmost occurrences `L1 ++ [x] ++ R1 = L2 ++ [x] ++ R2` with `NotMemL x L1` and `L2`. -/
theorem split_first_unique {alpha : Type} {x : alpha} {L1 R1 L2 R2 : List alpha}
    (heq : L1 ++ [x] ++ R1 = L2 ++ [x] ++ R2) (h1 : NotMemL x L1) (h2 : NotMemL x L2) :
    L1 = L2 /\ R1 = R2 := by
  have heq' : L1 ++ ([x] ++ R1) = (L2 ++ [x]) ++ R2 := by simpa only [List.append_assoc] using heq
  cases list_split_of_notMem heq' h1 with
  | intro r hr =>
    cases r with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.append_nil, List.cons.injEq] at hr
      exact And.intro hr.1.symm hr.2.2
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hr
      exact absurd (by rw [hr.1, <- hr.2.1]; exact List.mem_append_right _ (List.mem_cons_self ..)) h2

/-- Pushes `[x]` into the left prefix when `L ++ R = g1 ++ [x] ++ g2` and `NotMemL x R`. -/
theorem split_left_of_notMem_tail {alpha : Type} {x : alpha} {L R g1 g2 : List alpha}
    (heq : L ++ R = g1 ++ [x] ++ g2) (hnR : NotMemL x R) :
    Exists fun L2 => L = g1 ++ [x] ++ L2 /\ g2 = L2 ++ R := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc] at hrev
  have hrev' : R.reverse ++ L.reverse = (g2.reverse ++ [x]) ++ g1.reverse := by
    simpa only [List.append_assoc, List.singleton_append] using hrev
  cases list_split_of_notMem hrev' (fun hm => hnR (List.mem_reverse.mp hm)) with
  | intro rest hr =>
    refine Exists.intro rest.reverse (And.intro ?_ ?_)
    . have h2 := congrArg List.reverse hr.2
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_reverse,
        List.append_assoc] using h2
    . have h1 := congrArg List.reverse hr.1
      simpa only [List.reverse_append, List.reverse_reverse] using h1

/-- Splits `xs.map f = g1 ++ [y] ++ g2` using injectivity of `f`. -/
theorem split_map_eq {alpha beta : Type} (f : alpha -> beta) :
    forall {xs : List alpha} {g1 g2 : List beta} {y : beta}, xs.map f = g1 ++ [y] ++ g2 ->
      Exists fun xs1 => Exists fun a => Exists fun xs2 =>
        xs = xs1 ++ [a] ++ xs2 /\ g1 = xs1.map f /\ y = f a /\ g2 = xs2.map f
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | a :: xs, [], _, _, h => by
    simp only [List.map_cons, List.nil_append, List.singleton_append, List.cons.injEq] at h
    exact Exists.intro [] (Exists.intro a (Exists.intro xs
      (And.intro rfl (And.intro rfl (And.intro h.1.symm h.2.symm)))))
  | a :: xs, _ :: _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    cases split_map_eq f h.2 with
    | intro xs1 h1 =>
      cases h1 with
      | intro b h2 =>
        cases h2 with
        | intro xs2 h3 =>
          exact Exists.intro (a :: xs1) (Exists.intro b (Exists.intro xs2
            (And.intro (by rw [h3.1]; rfl) (And.intro (by rw [<- h.1, h3.2.1]; rfl) h3.2.2))))

/-- If `MemL x xs`, then `x = nthOr d xs i` for some `i < xs.length`. -/
theorem mem_iff_exists_nthOr {alpha : Type} (d : alpha) {x : alpha} :
    forall {xs : List alpha}, MemL x xs -> Exists fun i => i < xs.length /\ nthOr d xs i = x
  | [], h => by cases h
  | _ :: _, h => by
    cases List.mem_cons.mp h with
    | inl hxy => exact Exists.intro 0 (And.intro (Nat.zero_lt_succ _) (by rw [hxy]; rfl))
    | inr hmy =>
      cases mem_iff_exists_nthOr d hmy with
      | intro i hi => exact Exists.intro (i + 1) (And.intro (Nat.succ_lt_succ hi.1) hi.2)

/-- Decomposes any list of length `>= 2` as `init ++ [a, b]`. -/
theorem list_ge2_split_last2 {alpha : Type} : forall (xs : List alpha), 2 <= xs.length ->
    Exists fun init => Exists fun a => Exists fun b => xs = init ++ [a, b]
  | [], h => by cases h
  | [_], h => by cases h with | step hm => cases hm
  | [a, b], _ => Exists.intro [] (Exists.intro a (Exists.intro b rfl))
  | x :: y :: z :: rest, _ => by
    cases list_ge2_split_last2 (y :: z :: rest) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) with
    | intro init h1 =>
      cases h1 with
      | intro a h2 =>
        cases h2 with
        | intro b h3 => exact Exists.intro (x :: init) (Exists.intro a (Exists.intro b (by rw [h3]; rfl)))

/-- Decomposes any nonempty list at its last element as `init ++ [a]`. -/
theorem list_ne_nil_split_last {alpha : Type} : forall (xs : List alpha), Ne xs [] ->
    Exists fun init => Exists fun a => xs = init ++ [a]
  | [], h => absurd rfl h
  | [a], _ => Exists.intro [] (Exists.intro a rfl)
  | x :: y :: rest, _ => by
    cases list_ne_nil_split_last (y :: rest) (fun h => by cases h) with
    | intro init h1 =>
      cases h1 with
      | intro a h2 => exact Exists.intro (x :: init) (Exists.intro a (by rw [h2]; rfl))

/-- Cancels a shared trailing 2-element suffix `L1 ++ [a1, b1] = L2 ++ [a2, b2]`. -/
private theorem append_pair_eq_inj {alpha : Type} {L1 L2 : List alpha} {a1 b1 a2 b2 : alpha}
    (h : L1 ++ [a1, b1] = L2 ++ [a2, b2]) : L1 = L2 /\ a1 = a2 /\ b1 = b2 := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hr
  injection hr with hb h1; injection h1 with ha hL
  exact And.intro (by simpa only [List.reverse_reverse] using congrArg List.reverse hL) (And.intro ha hb)

/-- Any nonterminal occurring in a word derived from `[nt G.start]` lies in `G.usedNTs`. -/
theorem Grammar.mem_usedNTs_of_derives {N T : Type} [DecidableEq N]
    {G : Grammar N T} {w : List (GSym N T)} (hd : G.Derives [.nt G.start] w) :
    forall A, MemL (GSym.nt A) w -> MemL A G.usedNTs := by
  induction hd with
  | refl => intro A hA; simp only [List.mem_singleton] at hA; injection hA with he; rw [he]; exact G.start_mem_usedNTs
  | tail _ hstep ih =>
    intro A hA; refine step_cases hstep (fun r _ _ hr hu hv => ?_); subst hu hv; simp only [List.mem_append] at hA
    rcases hA with (hp | hrr) | hsuf
    . exact ih A (List.mem_append_left _ (List.mem_append_left _ hp))
    . exact mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro r
        (And.intro hr (List.mem_append_right _ (mem_collectNTs_iff.mpr hrr))))))
    . exact ih A (List.mem_append_right _ hsuf)

/-- Every symbol occurring in a word derived from `[nt G.start]` lies in `G.usedV`. -/
theorem knf_mem_usedV_of_derives {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : KNFGrammar N T} {w : List (GSym N T)} (hd : G.toGrammar.Derives [.nt G.start] w)
    {s : GSym N T} (hs : MemL s w) : MemL s G.toGrammar.usedV := by
  cases s with
  | nt A => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro A
      (And.intro (G.toGrammar.mem_usedNTs_of_derives hd A hs) rfl)))
  | tm a => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro a
      (And.intro (G.toGrammar.mem_usedTerms_of_derives hd a hs) rfl)))

/-- Any `KNFGrammar` derivation of a terminal word of length `>= 2` opens with a `split` rule. -/
theorem knf_derives_ge2_split_head {N T : Type} {G : KNFGrammar N T} {w : List T} (hlen : 2 <= w.length)
    (hd : G.toGrammar.Derives [.nt G.start] (w.map GSym.tm)) :
    Exists fun B => Exists fun C =>
      MemL (.split G.start B C) G.rules /\ G.toGrammar.Derives [.nt B, .nt C] (w.map GSym.tm) := by
  cases RedStar.cases_head hd with
  | inl heq =>
    cases w with
    | nil => cases heq
    | cons _ _ => simp only [List.map_cons, List.cons.injEq] at heq; cases heq.1
  | inr hex =>
    cases hex with
    | intro _ hu =>
      refine step_cases hu.1 (fun r _ _ hr hl hs => mem_map_elim hr (fun kr hkr hke => ?_))
      rw [<- hke] at hl hs
      cases kr with
      | binary _ _ _ _ => exact absurd hl.symm list_app_pair_ne_singleton
      | term A a =>
        have hsp := list_app_singleton_eq hl.symm; injection hsp.2.2 with hSA
        subst hSA; rw [hsp.1, hsp.2.1] at hs
        simp only [KRule.toGRule, List.nil_append, List.append_nil] at hs; subst hs
        cases RedStar.cases_head hu.2 with
        | inl heqw =>
          have hln := congrArg List.length heqw; simp only [List.length_singleton, List.length_map] at hln
          rw [<- hln] at hlen; cases hlen with | step hm => cases hm
        | inr hbad =>
          cases hbad with
          | intro _ hb =>
            refine step_cases hb.1 (fun r2 _ _ hr2 hl2 _ => mem_map_elim hr2 (fun kr2 _ hke2 => ?_))
            rw [<- hke2] at hl2; cases kr2 with
            | binary _ _ _ _ => exact absurd hl2.symm list_app_pair_ne_singleton
            | split _ _ _ | term _ _ => cases (list_app_singleton_eq hl2.symm).2.2
      | split A B C =>
        have hsp := list_app_singleton_eq hl.symm; injection hsp.2.2 with hSA
        subst hSA; rw [hsp.1, hsp.2.1] at hs
        simp only [KRule.toGRule, List.nil_append, List.append_nil] at hs; subst hs
        exact Exists.intro B (Exists.intro C (And.intro hkr hu.2))

/-- A `KNFGrammar` word derived from `[nt G.start]` is always nonempty. -/
theorem knf_derives_nonempty {N T : Type} {G : KNFGrammar N T} {u : List (GSym N T)}
    (hd : G.toGrammar.Derives [.nt G.start] u) : 1 <= u.length := by
  induction hd with
  | refl => exact Nat.le_refl 1
  | tail _ hs ih =>
    refine step_cases hs (fun r _ _ hr hu hv => ?_); subst hu hv; have hnc := knf_isNCG G r hr
    simp only [List.length_append] at ih |-
    exact Nat.le_trans ih (Nat.add_le_add_right (Nat.add_le_add_left hnc.2.2 _) _)

/-- Disjoint union `N_1 = (V - T) \cup {abar : a in T}` for the Masopust-Techet construction. -/
inductive N1Sym (N T : Type) : Type where | nt : N -> N1Sym N T | bar : T -> N1Sym N T deriving DecidableEq, Repr

/-- Stage index `1 | 2 | 3` inside `N_5` verification triples `<A, i, j>`. -/
inductive M5Stage : Type where | p1 | p2 | p3 deriving DecidableEq, Repr

/-- Nonterminal alphabet of `masopustPSCG G` covering `N_1, N_1^, N_2', N_3, N_4', N_5, Sbar, X`. -/
inductive BarNT (N T : Type) : Type where
  | n1 : N1Sym N T -> BarNT N T | hat : N1Sym N T -> BarNT N T | prime : N -> BarNT N T
  | pair3 : GSym N T -> GSym N T -> BarNT N T | pair4p : N -> GSym N T -> BarNT N T
  | m0_1 : GSym N T -> BarNT N T | m0_2 : GSym N T -> GSym N T -> BarNT N T
  | m5 : N -> M5Stage -> Nat -> BarNT N T | m4 : T -> T -> BarNT N T | start : BarNT N T | endX : BarNT N T
  deriving DecidableEq, Repr

/-- Symbol homomorphism `alpha : V -> N_1` sending `A -> A` and `a -> abar`. -/
def alphaSym {N T : Type} : GSym N T -> N1Sym N T | .nt A => .nt A | .tm a => .bar a

/-- Embeds `s : GSym N T` into `GSym (BarNT N T) T` as `.nt (.n1 (alphaSym s))`. -/
def alphaG {N T : Type} (s : GSym N T) : GSym (BarNT N T) T := .nt (.n1 (alphaSym s))

/-- Injectivity of `alphaSym`. -/
theorem alphaSym_inj {N T : Type} {x y : GSym N T} (h : alphaSym x = alphaSym y) : x = y := by
  cases x <;> cases y <;> simp only [alphaSym] at h
  . injection h with he; exact congrArg GSym.nt he
  . cases h
  . cases h
  . injection h with he; exact congrArg GSym.tm he

/-- Injectivity of `alphaG`. -/
theorem alphaG_inj {N T : Type} {x y : GSym N T} (h : alphaG x = alphaG y) : x = y := by
  unfold alphaG at h; injection h with h1; injection h1 with h2; exact alphaSym_inj h2

/-- Splits `xs.map alphaG = g1 ++ [.nt (.n1 y)] ++ g2` into `xs = xs1 ++ [a] ++ xs2`. -/
theorem split_alphaG_eq {N T : Type} {xs : List (GSym N T)} {g1 g2 : List (GSym (BarNT N T) T)}
    {y : N1Sym N T} (h : xs.map alphaG = g1 ++ [.nt (.n1 y)] ++ g2) :
    Exists fun xs1 => Exists fun a => Exists fun xs2 =>
      xs = xs1 ++ [a] ++ xs2 /\ g1 = xs1.map alphaG /\ alphaSym a = y /\ g2 = xs2.map alphaG := by
  cases split_map_eq alphaG h with
  | intro xs1 h1 =>
    cases h1 with
    | intro a h2 =>
      cases h2 with
      | intro xs2 h3 =>
        have ha : alphaSym a = y := by
          unfold alphaG at h3; injection h3.2.2.1 with e1; injection e1 with e2; exact e2.symm
        exact Exists.intro xs1 (Exists.intro a (Exists.intro xs2
          (And.intro h3.1 (And.intro h3.2.1 (And.intro ha h3.2.2.2)))))

/-- Finite enumeration of `N_1 = {A_0, ..., A_{n-1}}` over used symbols of `G`. -/
def kUsedN1 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (N1Sym N T) :=
  G.toGrammar.usedNTs.map N1Sym.nt ++ G.toGrammar.usedTerms.map N1Sym.bar

/-- `kUsedN1 G` is always nonempty (`n >= 1`) because `G.start` lies in `usedNTs`. -/
theorem kUsedN1_pos {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) :
    0 < (kUsedN1 G).length := by
  have hm := G.toGrammar.start_mem_usedNTs; cases h : G.toGrammar.usedNTs with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp only [kUsedN1, h, List.map_cons, List.cons_append, List.length_cons]; exact Nat.zero_lt_succ _

/-- Total `0`-based indexing `A_i` into `kUsedN1 G` with fallback `N1Sym.nt G.start`. -/
def n1At {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) (i : Nat) : N1Sym N T :=
  nthOr (.nt G.start) (kUsedN1 G) i

/-- Every symbol `s` in `G.usedV` maps under `alphaSym` to `n1At G i` for some `i < (kUsedN1 G).length`. -/
theorem exists_n1At_of_mem_usedV {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {s : GSym N T} (hs : MemL s G.toGrammar.usedV) :
    Exists fun i => i < (kUsedN1 G).length /\ n1At G i = alphaSym s := by
  have hmem : MemL (alphaSym s) (kUsedN1 G) := by
    simp only [Grammar.usedV, List.mem_append, List.mem_map] at hs
    cases hs with
    | inl hnt =>
      cases hnt with | intro A hA =>
        rw [<- hA.2]; exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro A (And.intro hA.1 rfl)))
    | inr htm =>
      cases htm with | intro a ha =>
        rw [<- ha.2]; exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro a (And.intro ha.1 rfl)))
  exact mem_iff_exists_nthOr (.nt G.start) hmem

/-- `N_3 U N_4'` finite marker list for Rules `5(c)(iii)` and `5(d)(i)`. -/
def kUsedN34 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (BarNT N T) :=
  (G.toGrammar.usedV.flatMap fun x => G.toGrammar.usedV.map fun y => .pair3 x y) ++
    (G.toGrammar.usedNTs.flatMap fun A => G.toGrammar.usedV.map fun a => .pair4p A a)

/-- Predicate classifying markers in `N_3 U N_4'` (`.pair3 _ _` or `.pair4p _ _`). -/
def IsN34 {N T : Type} : BarNT N T -> Prop
  | .pair3 _ _ => True
  | .pair4p _ _ => True
  | _ => False

/-- Every member of `kUsedN34 G` satisfies `IsN34`. -/
theorem mem_kUsedN34_isN34 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {E : BarNT N T} (h : MemL E (kUsedN34 G)) : IsN34 E := by
  simp only [kUsedN34, MemL, List.mem_append, mem_flatMap_iff, List.mem_map] at h
  cases h with
  | inl hp3 => cases hp3 with | intro _ hx => cases hx.2 with | intro _ hy => rw [<- hy.2]; exact trivial
  | inr hp4 => cases hp4 with | intro _ hA => cases hA.2 with | intro _ ha => rw [<- ha.2]; exact trivial

/-- Masopust-Techet Rule Group 1 (`1(a)` and `1(b)`). -/
def masopustRules1 {N T : Type} [DecidableEq N] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  G.rules.flatMap fun
    | .term A a => if A = G.start then [{ lhs := [.start], rhs := [[.tm a]] }] else []
    | .split A B C =>
        if A = G.start then [{ lhs := [.start], rhs := [[.nt (.m0_2 (.nt B) (.nt C)), .nt .endX]] }] else []
    | .binary _ _ _ _ => []

/-- Masopust-Techet Rule Group 2 (`2(a)`-`2(d)`). -/
def masopustRules2 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  G.toGrammar.usedV.flatMap fun a =>
    (G.toGrammar.usedV.map fun b => { lhs := [.m0_1 a, .n1 (alphaSym b)], rhs := [[alphaG a], [.nt (.m0_1 b)]] }) ++
    (G.toGrammar.usedV.map fun b => { lhs := [.n1 (alphaSym a), .m0_1 b], rhs := [[.nt (.m0_1 a)], [alphaG b]] }) ++
    (G.toGrammar.usedV.flatMap fun b => G.toGrammar.usedV.map fun c =>
      { lhs := [.m0_1 a, .pair3 b c], rhs := [[alphaG a], [.nt (.m0_2 b c)]] }) ++
    (G.toGrammar.usedV.flatMap fun b => G.toGrammar.usedV.map fun c =>
      { lhs := [.n1 (alphaSym a), .m0_2 b c], rhs := [[.nt (.m0_1 a)], [.nt (.pair3 b c)]] })

/-- Masopust-Techet Rule Group 3 (`3(a)`-`3(c)`). -/
def masopustRules3 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  G.rules.flatMap fun
    | .term A a => { lhs := [.m0_1 (.nt A)], rhs := [[.nt (.m0_1 (.tm a))]] } ::
        G.toGrammar.usedV.flatMap fun b =>
          [ { lhs := [.m0_2 (.nt A) b], rhs := [[.nt (.m0_2 (.tm a) b)]] },
            { lhs := [.m0_2 b (.nt A)], rhs := [[.nt (.m0_2 b (.tm a))]] } ]
    | _ => []

/-- Masopust-Techet Rule Group 4 (`4(a)`-`4(c)`). -/
def masopustRules4 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  G.rules.flatMap fun
    | .split A B C => { lhs := [.m0_1 (.nt A)], rhs := [[alphaG (.nt B), .nt (.m0_1 (.nt C))]] } ::
        G.toGrammar.usedV.flatMap fun a =>
          [ { lhs := [.m0_2 (.nt A) a], rhs := [[alphaG (.nt B), .nt (.m0_2 (.nt C) a)]] },
            { lhs := [.m0_2 a (.nt A)], rhs := [[alphaG a, .nt (.m0_2 (.nt B) (.nt C))]] } ]
    | _ => []

/-- Masopust-Techet Rule Group 5 (`5(a)`, `5(b)`, `5(c)`, `5(d)`). -/
def masopustRules5 {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  let n := (kUsedN1 G).length; let vs := G.toGrammar.usedV; let n34 := kUsedN34 G
  G.rules.flatMap fun
    | .binary A B C D =>
      { lhs := [.m0_2 (.nt A) (.nt B)], rhs := [[.nt (.m0_2 (.nt C) (.nt D))]] } ::
      { lhs := [.m0_1 (.nt A), .n1 (.nt B), .endX],
        rhs := [[.nt (.m5 A .p1 0)], [.nt (.prime B)], [.nt (.n1 (n1At G 0))]] } ::
      ((vs.map fun a =>
        { lhs := [.m0_1 (.nt A), .pair3 (.nt B) a, .endX],
          rhs := [[.nt (.m5 A .p1 0)], [.nt (.pair4p B a)], [.nt (.n1 (n1At G 0))]] }) ++
      ((List.range n).map fun i =>
        { lhs := [.m5 A .p1 i, .n1 (n1At G i)], rhs := [[.nt (.m5 A .p2 i)], [.nt (.hat (n1At G i))]] }) ++
      ((List.range n).flatMap fun i =>
        { lhs := [.m5 A .p2 i, .prime B, .hat (n1At G i)],
          rhs := [[.nt (.m5 A .p3 i)], [.nt (.prime B)], [.nt (.n1 (n1At G i))]] } ::
        vs.map fun a =>
          { lhs := [.m5 A .p2 i, .pair4p B a, .hat (n1At G i)],
            rhs := [[.nt (.m5 A .p3 i)], [.nt (.pair4p B a)], [.nt (.n1 (n1At G i))]] }) ++
      ((List.range (n - 1)).flatMap fun j => n34.map fun E =>
        { lhs := [.m5 A .p3 j, E, .n1 (n1At G j)],
          rhs := [[.nt (.m5 A .p1 (j + 1))], [.nt E], [.nt (.n1 (n1At G (j + 1)))]] }) ++
      (n34.map fun E =>
        { lhs := [.m5 A .p3 (n - 1), .prime B, E, .n1 (n1At G (n - 1))],
          rhs := [[.nt (.m0_1 (.nt C))], [.nt (.n1 (.nt D))], [.nt E], [.nt .endX]] }) ++
      (vs.map fun a =>
        { lhs := [.m5 A .p3 (n - 1), .pair4p B a, .n1 (n1At G (n - 1))],
          rhs := [[.nt (.m0_1 (.nt C))], [.nt (.pair3 (.nt D) a)], [.nt .endX]] }))
    | _ => []

/-- Masopust-Techet Rule Group 6 (`6(a)`-`6(c)`). -/
def masopustRules6 {N T : Type} [DecidableEq T] (G : KNFGrammar N T) : List (PSCRule (BarNT N T) T) :=
  let tms := G.toGrammar.usedTerms
  tms.flatMap fun a => tms.flatMap fun b =>
    [ { lhs := [.m0_2 (.tm a) (.tm b)], rhs := [[.nt (.m4 a b)]] },
      { lhs := [.m4 a b, .endX], rhs := [[.tm a], [.tm b]] } ] ++
    tms.map fun c => { lhs := [.n1 (.bar c), .m4 a b], rhs := [[.tm c], [.nt (.m4 a b)]] }

/-- Complete Masopust-Techet (2008) propagating scattered context grammar simulating `G`. -/
def masopustPSCG {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) : PSCG (BarNT N T) T where
  start := .start
  rules := masopustRules1 G ++ masopustRules2 G ++ masopustRules3 G ++
    masopustRules4 G ++ masopustRules5 G ++ masopustRules6 G

/-- Classification of every rule in `(masopustPSCG G).rules` into its exact Masopust-Techet clause. -/
inductive RuleShape {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) :
    PSCRule (BarNT N T) T -> Prop where
  | r1a (a : T) : MemL (.term G.start a) G.rules -> RuleShape G { lhs := [.start], rhs := [[.tm a]] }
  | r1b (B C : N) : MemL (.split G.start B C) G.rules ->
      RuleShape G { lhs := [.start], rhs := [[.nt (.m0_2 (.nt B) (.nt C)), .nt .endX]] }
  | r2a (a b : GSym N T) : RuleShape G { lhs := [.m0_1 a, .n1 (alphaSym b)], rhs := [[alphaG a], [.nt (.m0_1 b)]] }
  | r2b (a b : GSym N T) : RuleShape G { lhs := [.n1 (alphaSym a), .m0_1 b], rhs := [[.nt (.m0_1 a)], [alphaG b]] }
  | r2c (a b c : GSym N T) : RuleShape G { lhs := [.m0_1 a, .pair3 b c], rhs := [[alphaG a], [.nt (.m0_2 b c)]] }
  | r2d (a b c : GSym N T) :
      RuleShape G { lhs := [.n1 (alphaSym a), .m0_2 b c], rhs := [[.nt (.m0_1 a)], [.nt (.pair3 b c)]] }
  | r3a (A : N) (a : T) : MemL (.term A a) G.rules ->
      RuleShape G { lhs := [.m0_1 (.nt A)], rhs := [[.nt (.m0_1 (.tm a))]] }
  | r3b (A : N) (a : T) (b : GSym N T) : MemL (.term A a) G.rules ->
      RuleShape G { lhs := [.m0_2 (.nt A) b], rhs := [[.nt (.m0_2 (.tm a) b)]] }
  | r3c (A : N) (a : T) (b : GSym N T) : MemL (.term A a) G.rules ->
      RuleShape G { lhs := [.m0_2 b (.nt A)], rhs := [[.nt (.m0_2 b (.tm a))]] }
  | r4a (A B C : N) : MemL (.split A B C) G.rules ->
      RuleShape G { lhs := [.m0_1 (.nt A)], rhs := [[alphaG (.nt B), .nt (.m0_1 (.nt C))]] }
  | r4b (A B C : N) (a : GSym N T) : MemL (.split A B C) G.rules ->
      RuleShape G { lhs := [.m0_2 (.nt A) a], rhs := [[alphaG (.nt B), .nt (.m0_2 (.nt C) a)]] }
  | r4c (A B C : N) (a : GSym N T) : MemL (.split A B C) G.rules ->
      RuleShape G { lhs := [.m0_2 a (.nt A)], rhs := [[alphaG a, .nt (.m0_2 (.nt B) (.nt C))]] }
  | r5a (A B C D : N) : MemL (.binary A B C D) G.rules ->
      RuleShape G { lhs := [.m0_2 (.nt A) (.nt B)], rhs := [[.nt (.m0_2 (.nt C) (.nt D))]] }
  | r5b1 (A B C D : N) : MemL (.binary A B C D) G.rules ->
      RuleShape G
        { lhs := [.m0_1 (.nt A), .n1 (.nt B), .endX],
          rhs := [[.nt (.m5 A .p1 0)], [.nt (.prime B)], [.nt (.n1 (n1At G 0))]] }
  | r5b2 (A B C D : N) (a : GSym N T) : MemL (.binary A B C D) G.rules ->
      RuleShape G
        { lhs := [.m0_1 (.nt A), .pair3 (.nt B) a, .endX],
          rhs := [[.nt (.m5 A .p1 0)], [.nt (.pair4p B a)], [.nt (.n1 (n1At G 0))]] }
  | r5c1 (A B C D : N) (i : Nat) : MemL (.binary A B C D) G.rules -> i < (kUsedN1 G).length ->
      RuleShape G { lhs := [.m5 A .p1 i, .n1 (n1At G i)], rhs := [[.nt (.m5 A .p2 i)], [.nt (.hat (n1At G i))]] }
  | r5c2 (A B C D : N) (i : Nat) (F' : BarNT N T) : MemL (.binary A B C D) G.rules ->
      i < (kUsedN1 G).length -> (F' = .prime B \/ Exists fun a => F' = .pair4p B a) ->
      RuleShape G
        { lhs := [.m5 A .p2 i, F', .hat (n1At G i)],
          rhs := [[.nt (.m5 A .p3 i)], [.nt F'], [.nt (.n1 (n1At G i))]] }
  | r5c3 (A B C D : N) (j : Nat) (E : BarNT N T) : MemL (.binary A B C D) G.rules ->
      j < (kUsedN1 G).length - 1 -> MemL E (kUsedN34 G) ->
      RuleShape G
        { lhs := [.m5 A .p3 j, E, .n1 (n1At G j)],
          rhs := [[.nt (.m5 A .p1 (j + 1))], [.nt E], [.nt (.n1 (n1At G (j + 1)))]] }
  | r5d1 (A B C D : N) (E : BarNT N T) : MemL (.binary A B C D) G.rules -> MemL E (kUsedN34 G) ->
      RuleShape G
        { lhs := [.m5 A .p3 ((kUsedN1 G).length - 1), .prime B, E, .n1 (n1At G ((kUsedN1 G).length - 1))],
          rhs := [[.nt (.m0_1 (.nt C))], [.nt (.n1 (.nt D))], [.nt E], [.nt .endX]] }
  | r5d2 (A B C D : N) (a : GSym N T) : MemL (.binary A B C D) G.rules ->
      RuleShape G
        { lhs := [.m5 A .p3 ((kUsedN1 G).length - 1), .pair4p B a, .n1 (n1At G ((kUsedN1 G).length - 1))],
          rhs := [[.nt (.m0_1 (.nt C))], [.nt (.pair3 (.nt D) a)], [.nt .endX]] }
  | r6a (a b : T) : RuleShape G { lhs := [.m0_2 (.tm a) (.tm b)], rhs := [[.nt (.m4 a b)]] }
  | r6b (a b c : T) : RuleShape G { lhs := [.n1 (.bar c), .m4 a b], rhs := [[.tm c], [.nt (.m4 a b)]] }
  | r6c (a b : T) : RuleShape G { lhs := [.m4 a b, .endX], rhs := [[.tm a], [.tm b]] }

/-- Every rule in `(masopustPSCG G).rules` satisfies `RuleShape G`. -/
theorem masopust_rule_classify {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (hr : MemL r (masopustPSCG G).rules) : RuleShape G r := by
  dsimp only [masopustPSCG, MemL] at hr; simp only [List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6)
  . refine mem_flatMap_elim h1 (fun kr hkr hm => ?_); cases kr with
    | binary _ _ _ _ => cases hm
    | term _ a => cases ite_mem_iff hm with | intro hA h =>
        simp only [List.mem_singleton] at h; subst h; subst hA; exact RuleShape.r1a a hkr
    | split _ B C => cases ite_mem_iff hm with | intro hA h =>
        simp only [List.mem_singleton] at h; subst h; subst hA; exact RuleShape.r1b B C hkr
  . refine mem_flatMap_elim h2 (fun a _ ha => ?_)
    simp only [List.mem_append, List.mem_map, mem_flatMap_iff] at ha
    rcases ha with (((hb | hb) | hb) | hb)
    . cases hb with | intro b h => cases h with | intro _ e => subst e; exact RuleShape.r2a a b
    . cases hb with | intro b h => cases h with | intro _ e => subst e; exact RuleShape.r2b a b
    . cases hb with | intro b h => cases h.2 with | intro c hc => cases hc with | intro _ e =>
        subst e; exact RuleShape.r2c a b c
    . cases hb with | intro b h => cases h.2 with | intro c hc => cases hc with | intro _ e =>
        subst e; exact RuleShape.r2d a b c
  . refine mem_flatMap_elim h3 (fun kr hkr hm => ?_); cases kr with
    | split _ _ _ | binary _ _ _ _ => cases hm
    | term A a =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact RuleShape.r3a A a hkr
      | inr hb =>
        refine mem_flatMap_elim hb (fun b _ hbb => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb
        cases hbb with
        | inl e => subst e; exact RuleShape.r3b A a b hkr
        | inr e => subst e; exact RuleShape.r3c A a b hkr
  . refine mem_flatMap_elim h4 (fun kr hkr hm => ?_); cases kr with
    | term _ _ | binary _ _ _ _ => cases hm
    | split A B C =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact RuleShape.r4a A B C hkr
      | inr hb =>
        refine mem_flatMap_elim hb (fun a _ hbb => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb
        cases hbb with
        | inl e => subst e; exact RuleShape.r4b A B C a hkr
        | inr e => subst e; exact RuleShape.r4c A B C a hkr
  . refine mem_flatMap_elim h5 (fun kr hkr hm => ?_); cases kr with
    | term _ _ | split _ _ _ => cases hm
    | binary A B C D =>
      dsimp only at hm
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact RuleShape.r5a A B C D hkr
      | inr hrest =>
        cases List.mem_cons.mp hrest with
        | inl e => subst e; exact RuleShape.r5b1 A B C D hkr
        | inr hrest2 =>
          simp only [List.mem_append] at hrest2
          rcases hrest2 with (((((h5b2 | h5c1) | h5c2) | h5c3) | h5d1) | h5d2)
          . cases List.mem_map.mp h5b2 with | intro a h => cases h with | intro _ e =>
              subst e; exact RuleShape.r5b2 A B C D a hkr
          . cases List.mem_map.mp h5c1 with | intro i h => cases h with | intro hi e =>
              subst e; exact RuleShape.r5c1 A B C D i hkr (List.mem_range.mp hi)
          . cases mem_flatMap_iff.mp h5c2 with | intro i hi =>
              have hlt := List.mem_range.mp hi.1
              cases List.mem_cons.mp hi.2 with
              | inl e => subst e; exact RuleShape.r5c2 A B C D i (.prime B) hkr hlt (Or.inl rfl)
              | inr ha =>
                cases List.mem_map.mp ha with | intro a h' => cases h' with | intro _ e =>
                  subst e; exact RuleShape.r5c2 A B C D i (.pair4p B a) hkr hlt (Or.inr (Exists.intro a rfl))
          . cases mem_flatMap_iff.mp h5c3 with | intro j hj =>
              cases List.mem_map.mp hj.2 with | intro E hE => cases hE with | intro hEm e =>
                subst e; exact RuleShape.r5c3 A B C D j E hkr (List.mem_range.mp hj.1) hEm
          . cases List.mem_map.mp h5d1 with | intro E hE => cases hE with | intro hEm e =>
              subst e; exact RuleShape.r5d1 A B C D E hkr hEm
          . cases List.mem_map.mp h5d2 with | intro a ha => cases ha with | intro _ e =>
              subst e; exact RuleShape.r5d2 A B C D a hkr
  . refine mem_flatMap_elim h6 (fun a _ ha => mem_flatMap_elim ha (fun b _ hb => ?_))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hb
    rcases hb with (e | e) | hc
    . subst e; exact RuleShape.r6a a b
    . subst e; exact RuleShape.r6c a b
    . cases hc with | intro c hc' => cases hc' with | intro _ e => subst e; exact RuleShape.r6b a b c

/-- Every rule of `masopustPSCG G` is propagating (`PSCRule.IsPropagating`). -/
theorem masopustPSCG_isPropagating {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) : (masopustPSCG G).IsPropagating := by
  have mk1 : forall (x : BarNT N T) (w : List (GSym (BarNT N T) T)), Ne w [] ->
      PSCRule.IsPropagating { lhs := [x], rhs := [w] } := fun _ _ hw => And.intro (fun h => by cases h)
    (And.intro rfl (fun _ hy => by simp only [List.mem_singleton] at hy; subst hy; exact hw))
  have mk2 : forall (x y : BarNT N T) (w1 w2 : List (GSym (BarNT N T) T)), Ne w1 [] -> Ne w2 [] ->
      PSCRule.IsPropagating { lhs := [x, y], rhs := [w1, w2] } := fun _ _ _ _ h1 h2 =>
    And.intro (fun h => by cases h) (And.intro rfl (fun _ hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl e => rw [e]; exact h1
      | inr e => rw [e]; exact h2))
  have mk3 : forall (x y z : BarNT N T) (w1 w2 w3 : List (GSym (BarNT N T) T)),
      Ne w1 [] -> Ne w2 [] -> Ne w3 [] ->
      PSCRule.IsPropagating { lhs := [x, y, z], rhs := [w1, w2, w3] } := fun _ _ _ _ _ _ h1 h2 h3 =>
    And.intro (fun h => by cases h) (And.intro rfl (fun _ hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      cases hu with
      | inl e => rw [e]; exact h1
      | inr h =>
        cases h with
        | inl e => rw [e]; exact h2
        | inr e => rw [e]; exact h3))
  have mk4 : forall (x y z w : BarNT N T) (u1 u2 u3 u4 : List (GSym (BarNT N T) T)),
      Ne u1 [] -> Ne u2 [] -> Ne u3 [] -> Ne u4 [] ->
      PSCRule.IsPropagating { lhs := [x, y, z, w], rhs := [u1, u2, u3, u4] } := fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    And.intro (fun h => by cases h) (And.intro rfl (fun _ hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      cases hv with
      | inl e => rw [e]; exact h1
      | inr h =>
        cases h with
        | inl e => rw [e]; exact h2
        | inr h =>
          cases h with
          | inl e => rw [e]; exact h3
          | inr e => rw [e]; exact h4))
  intro r hr; cases masopust_rule_classify hr with
  | r1a | r1b | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r6a => exact mk1 _ _ (fun h => by cases h)
  | r2a | r2b | r2c | r2d | r5c1 | r6b | r6c => exact mk2 _ _ _ _ (fun h => by cases h) (fun h => by cases h)
  | r5b1 | r5b2 | r5c2 | r5c3 | r5d2 =>
    exact mk3 _ _ _ _ _ _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | r5d1 =>
    exact mk4 _ _ _ _ _ _ _ _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)

/-! ## Section 2: Completeness (`G.toGrammar.Lang w -> (masopustPSCG G).langLM w`) -/

/-- Encoded `Phase 0` sentential form with cursor at an interior symbol `cur`. -/
def encMid {N T : Type} (pre : List (GSym N T)) (cur : GSym N T)
    (mid : List (GSym N T)) (x y : GSym N T) : List (GSym (BarNT N T) T) :=
  pre.map alphaG ++ [.nt (.m0_1 cur)] ++ mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX]

/-- Encoded `Phase 0` sentential form with cursor on the penultimate pair `(x, y)`. -/
def encPen {N T : Type} (pre : List (GSym N T)) (x y : GSym N T) : List (GSym (BarNT N T) T) :=
  pre.map alphaG ++ [.nt (.m0_2 x y), .nt .endX]

/-- Encoded `Phase 0` configuration representing `u` (`|u| >= 2`) derived in `G`. -/
def EncConfig {N T : Type} (G : KNFGrammar N T) (u : List (GSym N T))
    (s : List (GSym (BarNT N T) T)) : Prop :=
  G.toGrammar.Derives [.nt G.start] u /\
  ((Exists fun pre => Exists fun cur => Exists fun mid => Exists fun x => Exists fun y =>
      u = pre ++ [cur] ++ mid ++ [x, y] /\ s = encMid pre cur mid x y) \/
   (Exists fun pre => Exists fun x => Exists fun y => u = pre ++ [x, y] /\ s = encPen pre x y))

/-- Helper: `NotMemL (.nt s) (xs.map alphaG)` whenever `s` is not of form `.n1 _`. -/
theorem notMem_map_alphaG {N T : Type} (xs : List (GSym N T)) (s : BarNT N T)
    (hs : forall a, s = .n1 a -> False) : NotMemL (.nt s) (xs.map alphaG) := by
  intro hm; cases List.mem_map.mp hm with
  | intro _ hx => unfold alphaG at hx; injection hx.2 with h1; exact hs _ h1.symm

private theorem mem_r1 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules1 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))

private theorem mem_r2 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules2 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h))))

private theorem mem_r3 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules3 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem mem_r4 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules4 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_r5 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules5 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_r6 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {r : PSCRule (BarNT N T) T} (h : MemL r (masopustRules6 G)) : MemL r (masopustPSCG G).rules :=
  List.mem_append_right _ h

/-- Rule `2(a)` shifts `.m0_1` one symbol to the right (`mid` head). -/
theorem lm_step_2a {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid : List (GSym N T)} {a b x y : GSym N T}
    (ha : MemL a G.toGrammar.usedV) (hb : MemL b G.toGrammar.usedV) :
    (masopustPSCG G).lmStep (encMid pre a (b :: mid) x y) (encMid (pre ++ [a]) b mid x y) := by
  let r : PSCRule (BarNT N T) T := { lhs := [.m0_1 a, .n1 (alphaSym b)], rhs := [[alphaG a], [.nt (.m0_1 b)]] }
  refine Exists.intro r (And.intro (mem_r2 (mem_flatMap_iff.mpr (Exists.intro a (And.intro ha
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr (Exists.intro b (And.intro hb rfl)))))))))) ?_)
  simpa only [r, encMid, alphaG, List.map_append, List.map_cons, List.map_nil, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] using PSCRule.applies_lm_2 (u1 := pre.map alphaG) (u2 := [])
    (u3 := mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX]) (x1 := [alphaG a]) (x2 := [.nt (.m0_1 b)])
    (A1 := .m0_1 a) (A2 := .n1 (alphaSym b)) (notMem_map_alphaG pre _ (fun _ e => by cases e)) (fun hm => by cases hm)

/-- Sweeps right from `encMid pre cur mid x y` to `encPen (pre ++ [cur] ++ mid) x y`. -/
theorem lm_sweep_to_pen {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T} :
    forall (mid pre : List (GSym N T)) (cur x y : GSym N T),
      (forall z, MemL z (pre ++ [cur] ++ mid ++ [x, y]) -> MemL z G.toGrammar.usedV) ->
      RedStar (masopustPSCG G).lmStep (encMid pre cur mid x y) (encPen (pre ++ [cur] ++ mid) x y)
  | [], pre, cur, x, y, hv => by
    have ha := hv cur
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))))
    have hx := hv x (List.mem_append_right _ (List.mem_cons_self ..))
    have hy := hv y (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let r : PSCRule (BarNT N T) T := { lhs := [.m0_1 cur, .pair3 x y], rhs := [[alphaG cur], [.nt (.m0_2 x y)]] }
    refine RedStar.single (Exists.intro r (And.intro (mem_r2 (mem_flatMap_iff.mpr (Exists.intro cur (And.intro ha
      (List.mem_append_left _ (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro x (And.intro hx
        (List.mem_map.mpr (Exists.intro y (And.intro hy rfl)))))))))))) ?_))
    simpa only [r, encMid, encPen, List.map_append, List.map_cons, List.map_nil, List.append_nil, List.nil_append,
      List.append_assoc, List.cons_append] using PSCRule.applies_lm_2 (u1 := pre.map alphaG) (u2 := [])
      (u3 := [.nt .endX]) (x1 := [alphaG cur]) (x2 := [.nt (.m0_2 x y)]) (A1 := .m0_1 cur) (A2 := .pair3 x y)
      (notMem_map_alphaG pre _ (fun _ e => by cases e)) (fun hm => by cases hm)
  | b :: bs, pre, cur, x, y, hv => by
    have hs : (masopustPSCG G).lmStep (encMid pre cur (b :: bs) x y) (encMid (pre ++ [cur]) b bs x y) :=
      lm_step_2a (hv cur (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))
        (hv b (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))))
    have ih := lm_sweep_to_pen bs (pre ++ [cur]) b x y (fun z hz =>
      hv z (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hz))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using RedStar.head hs ih

/-- Sweeps right from `encMid pre cur (mid1 ++ [t] ++ mid2) x y` to `encMid (pre ++ [cur] ++ mid1) t mid2 x y`. -/
theorem lm_sweep_to_mid {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T} :
    forall (mid1 pre mid2 : List (GSym N T)) (cur t x y : GSym N T),
      (forall z, MemL z (pre ++ [cur] ++ mid1 ++ [t] ++ mid2 ++ [x, y]) -> MemL z G.toGrammar.usedV) ->
      RedStar (masopustPSCG G).lmStep (encMid pre cur (mid1 ++ [t] ++ mid2) x y)
        (encMid (pre ++ [cur] ++ mid1) t mid2 x y)
  | [], pre, mid2, cur, t, x, y, hv => by
    have hs : (masopustPSCG G).lmStep (encMid pre cur (t :: mid2) x y) (encMid (pre ++ [cur]) t mid2 x y) :=
      lm_step_2a (hv cur (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))))
        (hv t (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))
    simpa only [List.nil_append, List.append_nil, List.singleton_append, List.append_assoc] using RedStar.single hs
  | b :: bs, pre, mid2, cur, t, x, y, hv => by
    have hs : (masopustPSCG G).lmStep (encMid pre cur (b :: bs ++ [t] ++ mid2) x y)
        (encMid (pre ++ [cur]) b (bs ++ [t] ++ mid2) x y) :=
      lm_step_2a (hv cur (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))))
        (hv b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_self ..))))))
    have ih := lm_sweep_to_mid bs (pre ++ [cur]) mid2 b t x y (fun z hz =>
      hv z (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hz))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using RedStar.head hs ih

/-- Reaches `encPen pre x y` from any `EncConfig G (pre ++ [x, y]) s` (repeated-symbol safe). -/
theorem lm_reach_pen {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre : List (GSym N T)} {x y : GSym N T} {s : List (GSym (BarNT N T) T)}
    (hc : EncConfig G (pre ++ [x, y]) s) : RedStar (masopustPSCG G).lmStep s (encPen pre x y) := by
  have hv : forall z, MemL z (pre ++ [x, y]) -> MemL z G.toGrammar.usedV := fun z hz => knf_mem_usedV_of_derives hc.1 hz
  cases hc.2 with
  | inl hmid =>
    cases hmid with | intro pre0 h1 => cases h1 with | intro cur0 h2 => cases h2 with | intro mid0 h3 =>
    cases h3 with | intro x0 h4 => cases h4 with | intro y0 h5 =>
      have hsw := lm_sweep_to_pen mid0 pre0 cur0 x0 y0 (fun z hz => hv z (by rw [h5.1]; exact hz))
      have hr : (pre0 ++ [cur0] ++ mid0) ++ [x0, y0] = pre ++ [x, y] := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h5.1.symm
      have he := append_pair_eq_inj hr
      rw [h5.2, <- he.1, <- he.2.1, <- he.2.2]; exact hsw
  | inr hpen =>
    cases hpen with | intro pre0 h1 => cases h1 with | intro x0 h2 => cases h2 with | intro y0 h3 =>
      have he := append_pair_eq_inj h3.1.symm
      rw [h3.2, he.1, he.2.1, he.2.2]; exact RedStar.refl _

/-- Reaches any `encMid pre cur mid x y` from any `EncConfig G (pre ++ [cur] ++ mid ++ [x, y]) s`. -/
theorem lm_reach_mid {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid : List (GSym N T)} {cur x y : GSym N T} {s : List (GSym (BarNT N T) T)}
    (hc : EncConfig G (pre ++ [cur] ++ mid ++ [x, y]) s) :
    RedStar (masopustPSCG G).lmStep s (encMid pre cur mid x y) := by
  have hpen := lm_reach_pen
    (by simpa only [List.append_assoc] using hc : EncConfig G ((pre ++ [cur] ++ mid) ++ [x, y]) s)
  have hv : forall z, MemL z (pre ++ [cur] ++ mid ++ [x, y]) -> MemL z G.toGrammar.usedV :=
    fun z hz => knf_mem_usedV_of_derives hc.1 hz
  have step_2d : forall (a0 : GSym N T) (rest : List (GSym N T)),
      MemL a0 G.toGrammar.usedV -> MemL x G.toGrammar.usedV -> MemL y G.toGrammar.usedV ->
      (masopustPSCG G).lmStep (encPen (a0 :: rest) x y) (encMid [] a0 rest x y) := fun a0 rest ha0 hx hy => by
    let r : PSCRule (BarNT N T) T :=
      { lhs := [.n1 (alphaSym a0), .m0_2 x y], rhs := [[.nt (.m0_1 a0)], [.nt (.pair3 x y)]] }
    refine Exists.intro r (And.intro (mem_r2 (mem_flatMap_iff.mpr (Exists.intro a0 (And.intro ha0
      (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro x (And.intro hx
        (List.mem_map.mpr (Exists.intro y (And.intro hy rfl))))))))))) ?_)
    simpa only [r, encMid, encPen, alphaG, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
      List.cons_append] using PSCRule.applies_lm_2 (u1 := []) (u2 := rest.map alphaG) (u3 := [.nt .endX])
      (x1 := [.nt (.m0_1 a0)]) (x2 := [.nt (.pair3 x y)]) (A1 := .n1 (alphaSym a0)) (A2 := .m0_2 x y)
      (fun hm => by cases hm) (notMem_map_alphaG rest _ (fun _ e => by cases e))
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hpen hv
    exact RedStar.trans hpen (RedStar.single (step_2d cur mid (hv cur (List.mem_cons_self ..))
      (hv x (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))))
      (hv y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  | cons a0 pre' =>
    have hd := step_2d a0 (pre' ++ [cur] ++ mid) (hv a0 (List.mem_cons_self ..))
      (hv x (List.mem_append_right _ (List.mem_cons_self ..)))
      (hv y (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hsw := lm_sweep_to_mid pre' [] mid a0 cur x y (fun z hz =>
      hv z (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using hz))
    simp only [List.nil_append, List.cons_append, List.append_assoc] at hpen hd hsw
    exact RedStar.trans hpen (RedStar.head hd hsw)

/-- Simulates Rule `3(a)`, `3(b)`, `3(c)` for `.term A a` when `u.length >= 2`. -/
theorem lm_sim_term {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {A : N} {a : T} (hkr : MemL (.term A a) G.rules) {l r : List (GSym N T)}
    {s : List (GSym (BarNT N T) T)} (hlen : 2 <= (l ++ [GSym.nt A] ++ r).length)
    (hc : EncConfig G (l ++ [GSym.nt A] ++ r) s) :
    Exists fun s' => RedStar (masopustPSCG G).lmStep s s' /\ EncConfig G (l ++ [GSym.tm a] ++ r) s' := by
  have hder' := RedStar.tail hc.1 (knf_step_of _ l r hkr)
  cases hrl : decide (2 <= r.length) with
  | true =>
    cases list_ge2_split_last2 r (of_decide_eq_true hrl) with | intro mid h1 => cases h1 with
      | intro x h2 => cases h2 with | intro y hr_eq =>
        have hc' : EncConfig G (l ++ [GSym.nt A] ++ mid ++ [x, y]) s := by
          simpa only [hr_eq, List.append_assoc] using hc
        let r3a : PSCRule (BarNT N T) T := { lhs := [.m0_1 (.nt A)], rhs := [[.nt (.m0_1 (.tm a))]] }
        have hr3a : MemL r3a (masopustPSCG G).rules := mem_r3 (mem_flatMap_iff.mpr (Exists.intro (.term A a)
          (And.intro hkr (List.mem_cons_self ..))))
        have hst : (masopustPSCG G).lmStep (encMid l (.nt A) mid x y) (encMid l (.tm a) mid x y) :=
          Exists.intro r3a (And.intro hr3a (by
            simpa only [r3a, encMid, List.append_assoc] using PSCRule.applies_lm_1 (u1 := l.map alphaG)
              (u2 := mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX])
              (notMem_map_alphaG l (.m0_1 (.nt A)) (fun _ e => by cases e))))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_mid hc') hst) (And.intro hder' (Or.inl (Exists.intro l
          (Exists.intro (.tm a) (Exists.intro mid (Exists.intro x (Exists.intro y
            (And.intro (by simp only [hr_eq, List.append_assoc]) rfl)))))))))
  | false =>
    cases r with
    | cons b r' =>
      cases r' with
      | cons _ _ => exact absurd (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (of_decide_eq_false hrl)
      | nil =>
        have hc' : EncConfig G (l ++ [GSym.nt A, b]) s := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc
        have hb := knf_mem_usedV_of_derives hc.1 (List.mem_append_right _ (List.mem_cons_self ..))
        let r3b : PSCRule (BarNT N T) T := { lhs := [.m0_2 (.nt A) b], rhs := [[.nt (.m0_2 (.tm a) b)]] }
        have hr3b : MemL r3b (masopustPSCG G).rules := mem_r3 (mem_flatMap_iff.mpr (Exists.intro (.term A a)
          (And.intro hkr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr
            (Exists.intro b (And.intro hb (List.mem_cons_self ..))))))))
        have hst : (masopustPSCG G).lmStep (encPen l (.nt A) b) (encPen l (.tm a) b) := by
          refine Exists.intro r3b (And.intro hr3b ?_)
          simpa only [r3b, encPen, List.singleton_append, List.append_assoc] using PSCRule.applies_lm_1
            (u1 := l.map alphaG) (u2 := [.nt .endX]) (x := [.nt (.m0_2 (.tm a) b)])
            (notMem_map_alphaG l (.m0_2 (.nt A) b) (fun _ e => by cases e))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_pen hc') hst) (And.intro hder' (Or.inr (Exists.intro l
          (Exists.intro (.tm a) (Exists.intro b (And.intro (by simp only [List.append_assoc, List.cons_append,
            List.nil_append]) rfl)))))))
    | nil =>
      have hl_ne : Ne l [] := fun hl0 => by
        subst hl0; simp only [List.nil_append, List.append_nil, List.length_singleton] at hlen
        cases hlen with | step hm => cases hm
      cases list_ne_nil_split_last l hl_ne with | intro l' hl2 => cases hl2 with | intro b hl_eq =>
        have hc' : EncConfig G (l' ++ [b, .nt A]) s := by
          simpa only [hl_eq, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hc
        have hb := knf_mem_usedV_of_derives hc.1 (List.mem_append_left _
          (List.mem_append_left _ (by rw [hl_eq]; exact List.mem_append_right _ (List.mem_cons_self ..))))
        let r3c : PSCRule (BarNT N T) T := { lhs := [.m0_2 b (.nt A)], rhs := [[.nt (.m0_2 b (.tm a))]] }
        have hr3c : MemL r3c (masopustPSCG G).rules := mem_r3 (mem_flatMap_iff.mpr (Exists.intro (.term A a)
          (And.intro hkr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro b (And.intro hb
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
        have hst : (masopustPSCG G).lmStep (encPen l' b (.nt A)) (encPen l' b (.tm a)) := by
          refine Exists.intro r3c (And.intro hr3c ?_)
          simpa only [r3c, encPen, List.singleton_append, List.append_assoc] using PSCRule.applies_lm_1
            (u1 := l'.map alphaG) (u2 := [.nt .endX]) (x := [.nt (.m0_2 b (.tm a))])
            (notMem_map_alphaG l' (.m0_2 b (.nt A)) (fun _ e => by cases e))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_pen hc') hst) (And.intro hder' (Or.inr (Exists.intro l'
          (Exists.intro b (Exists.intro (.tm a) (And.intro (by simp only [hl_eq, List.append_nil, List.append_assoc,
            List.cons_append, List.nil_append]) rfl)))))))

/-- Simulates Rule `4(a)`, `4(b)`, `4(c)` for `.split A B C` when `u.length >= 2`. -/
theorem lm_sim_split {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {A B C : N} (hkr : MemL (.split A B C) G.rules) {l r : List (GSym N T)}
    {s : List (GSym (BarNT N T) T)} (hlen : 2 <= (l ++ [GSym.nt A] ++ r).length)
    (hc : EncConfig G (l ++ [GSym.nt A] ++ r) s) :
    Exists fun s' => RedStar (masopustPSCG G).lmStep s s' /\ EncConfig G (l ++ [.nt B, .nt C] ++ r) s' := by
  have hder' := RedStar.tail hc.1 (knf_step_of _ l r hkr)
  cases hrl : decide (2 <= r.length) with
  | true =>
    cases list_ge2_split_last2 r (of_decide_eq_true hrl) with | intro mid h1 => cases h1 with
      | intro x h2 => cases h2 with | intro y hr_eq =>
        have hc' : EncConfig G (l ++ [GSym.nt A] ++ mid ++ [x, y]) s := by
          simpa only [hr_eq, List.append_assoc] using hc
        let r4a : PSCRule (BarNT N T) T := { lhs := [.m0_1 (.nt A)], rhs := [[alphaG (.nt B), .nt (.m0_1 (.nt C))]] }
        have hr4a : MemL r4a (masopustPSCG G).rules := mem_r4 (mem_flatMap_iff.mpr (Exists.intro (.split A B C)
          (And.intro hkr (List.mem_cons_self ..))))
        have hst : (masopustPSCG G).lmStep (encMid l (.nt A) mid x y) (encMid (l ++ [.nt B]) (.nt C) mid x y) := by
          refine Exists.intro r4a (And.intro hr4a ?_)
          simpa only [r4a, encMid, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append] using PSCRule.applies_lm_1 (u1 := l.map alphaG)
            (u2 := mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX]) (x := [alphaG (.nt B), .nt (.m0_1 (.nt C))])
            (notMem_map_alphaG l (.m0_1 (.nt A)) (fun _ e => by cases e))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_mid hc') hst) (And.intro hder' (Or.inl
          (Exists.intro (l ++ [.nt B]) (Exists.intro (.nt C) (Exists.intro mid (Exists.intro x (Exists.intro y
            (And.intro (by simp only [hr_eq, List.append_assoc, List.cons_append, List.nil_append]) rfl)))))))))
  | false =>
    cases r with
    | cons a r' =>
      cases r' with
      | cons _ _ => exact absurd (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (of_decide_eq_false hrl)
      | nil =>
        have hc' : EncConfig G (l ++ [GSym.nt A, a]) s := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc
        have ha := knf_mem_usedV_of_derives hc.1 (List.mem_append_right _ (List.mem_cons_self ..))
        let r4b : PSCRule (BarNT N T) T :=
          { lhs := [.m0_2 (.nt A) a], rhs := [[alphaG (.nt B), .nt (.m0_2 (.nt C) a)]] }
        have hr4b : MemL r4b (masopustPSCG G).rules := mem_r4 (mem_flatMap_iff.mpr (Exists.intro (.split A B C)
          (And.intro hkr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr
            (Exists.intro a (And.intro ha (List.mem_cons_self ..))))))))
        have hst : (masopustPSCG G).lmStep (encPen l (.nt A) a) (encPen (l ++ [.nt B]) (.nt C) a) := by
          refine Exists.intro r4b (And.intro hr4b ?_)
          simpa only [r4b, encPen, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append] using PSCRule.applies_lm_1 (u1 := l.map alphaG) (u2 := [.nt .endX])
            (x := [alphaG (.nt B), .nt (.m0_2 (.nt C) a)])
            (notMem_map_alphaG l (.m0_2 (.nt A) a) (fun _ e => by cases e))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_pen hc') hst) (And.intro hder' (Or.inr
          (Exists.intro (l ++ [.nt B]) (Exists.intro (.nt C) (Exists.intro a
            (And.intro (by simp only [List.append_assoc, List.cons_append, List.nil_append]) rfl)))))))
    | nil =>
      have hl_ne : Ne l [] := fun hl0 => by
        subst hl0; simp only [List.nil_append, List.append_nil, List.length_singleton] at hlen
        cases hlen with | step hm => cases hm
      cases list_ne_nil_split_last l hl_ne with | intro l' hl2 => cases hl2 with | intro a hl_eq =>
        have hc' : EncConfig G (l' ++ [a, .nt A]) s := by
          simpa only [hl_eq, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hc
        have ha := knf_mem_usedV_of_derives hc.1 (List.mem_append_left _
          (List.mem_append_left _ (by rw [hl_eq]; exact List.mem_append_right _ (List.mem_cons_self ..))))
        let r4c : PSCRule (BarNT N T) T :=
          { lhs := [.m0_2 a (.nt A)], rhs := [[alphaG a, .nt (.m0_2 (.nt B) (.nt C))]] }
        have hr4c : MemL r4c (masopustPSCG G).rules := mem_r4 (mem_flatMap_iff.mpr (Exists.intro (.split A B C)
          (And.intro hkr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro a (And.intro ha
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
        have hst : (masopustPSCG G).lmStep (encPen l' a (.nt A)) (encPen (l' ++ [a]) (.nt B) (.nt C)) := by
          refine Exists.intro r4c (And.intro hr4c ?_)
          simpa only [r4c, encPen, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append] using PSCRule.applies_lm_1 (u1 := l'.map alphaG) (u2 := [.nt .endX])
            (x := [alphaG a, .nt (.m0_2 (.nt B) (.nt C))])
            (notMem_map_alphaG l' (.m0_2 a (.nt A)) (fun _ e => by cases e))
        exact Exists.intro _ (And.intro (RedStar.tail (lm_reach_pen hc') hst) (And.intro hder' (Or.inr
          (Exists.intro (l' ++ [a]) (Exists.intro (.nt B) (Exists.intro (.nt C) (And.intro (by
            simp only [hl_eq, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]) rfl)))))))

/-- Unified `5(c)(i)..(iii)` verification loop for both `5(b)(i)` and `5(b)(ii)` modes. -/
theorem lm_5c_loop {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {A B C D : N} (hkr : MemL (.binary A B C D) G.rules) (pre : List (GSym N T))
    (sep : BarNT N T) (midRest u2_c3 : List (GSym (BarNT N T) T)) (E : BarNT N T) (hE : MemL E (kUsedN34 G))
    (hc2 : forall j, j < (kUsedN1 G).length ->
      MemL
        { lhs := [.m5 A .p2 j, sep, .hat (n1At G j)],
          rhs := [[.nt (.m5 A .p3 j)], [.nt sep], [.nt (.n1 (n1At G j))]] } (masopustPSCG G).rules)
    (hsep_n1 : forall z, sep = .n1 z -> False) (hm_hat : forall z, NotMemL (.nt (.hat z)) midRest)
    (hc3_eq : [.nt sep] ++ midRest = u2_c3 ++ [.nt E]) (hc3_nm : NotMemL (.nt E) u2_c3) :
    forall k, k < (kUsedN1 G).length ->
      RedStar (masopustPSCG G).lmStep
        (pre.map alphaG ++ [.nt (.m5 A .p1 0), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G 0))])
        (pre.map alphaG ++ [.nt (.m5 A .p3 k), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G k))]) := by
  let n := (kUsedN1 G).length
  have step_12 : forall j, j < n -> RedStar (masopustPSCG G).lmStep
      (pre.map alphaG ++ [.nt (.m5 A .p1 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))])
      (pre.map alphaG ++ [.nt (.m5 A .p3 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))]) := fun j hj => by
    let aj := n1At G j
    let r5c1 : PSCRule (BarNT N T) T := { lhs := [.m5 A .p1 j, .n1 aj], rhs := [[.nt (.m5 A .p2 j)], [.nt (.hat aj)]] }
    let r5c2 : PSCRule (BarNT N T) T :=
      { lhs := [.m5 A .p2 j, sep, .hat aj], rhs := [[.nt (.m5 A .p3 j)], [.nt sep], [.nt (.n1 aj)]] }
    have hr1 : MemL r5c1 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
      (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_range.mpr hj) rfl)))))))))))))
    cases hsp : splitFirst? (.nt (.n1 aj) : GSym (BarNT N T) T) midRest with
    | none =>
      have hs1 := PSCRule.applies_lm_2 (u1 := pre.map alphaG) (u2 := [.nt sep] ++ midRest) (u3 := [])
        (x1 := [.nt (.m5 A .p2 j)]) (x2 := [.nt (.hat aj)]) (A1 := .m5 A .p1 j) (A2 := .n1 aj)
        (notMem_map_alphaG pre _ (fun _ e => by cases e)) (fun hm => by
          cases List.mem_append.mp hm with
          | inl h => injection List.mem_singleton.mp h with he; exact hsep_n1 aj he.symm
          | inr h => exact ((splitFirst?_none_iff _ _).mp hsp) h)
      have hs2 := PSCRule.applies_lm_3 (u1 := pre.map alphaG) (u2 := []) (u3 := midRest) (u4 := [])
        (x1 := [.nt (.m5 A .p3 j)]) (x2 := [.nt sep]) (x3 := [.nt (.n1 aj)])
        (A1 := .m5 A .p2 j) (A2 := sep) (A3 := .hat aj) (notMem_map_alphaG pre _ (fun _ e => by cases e))
        (fun hm => by cases hm) (hm_hat aj)
      have hst1 : (masopustPSCG G).lmStep
          (pre.map alphaG ++ [.nt (.m5 A .p1 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))])
          (pre.map alphaG ++ [.nt (.m5 A .p2 j), .nt sep] ++ midRest ++ [.nt (.hat aj)]) := by
        refine Exists.intro r5c1 (And.intro hr1 ?_)
        simpa only [r5c1, aj, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hs1
      have hst2 : (masopustPSCG G).lmStep
          (pre.map alphaG ++ [.nt (.m5 A .p2 j), .nt sep] ++ midRest ++ [.nt (.hat aj)])
          (pre.map alphaG ++ [.nt (.m5 A .p3 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))]) := by
        refine Exists.intro r5c2 (And.intro (hc2 j hj) ?_)
        simpa only [r5c2, aj, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hs2
      exact RedStar.head hst1 (RedStar.single hst2)
    | some p =>
      have hsp' := splitFirst?_some_spec (GSym.nt (BarNT.n1 aj)) hsp
      have hs1 := PSCRule.applies_lm_2 (u1 := pre.map alphaG) (u2 := [.nt sep] ++ p.1)
        (u3 := p.2 ++ [.nt (.n1 aj)]) (x1 := [.nt (.m5 A .p2 j)]) (x2 := [.nt (.hat aj)])
        (A1 := .m5 A .p1 j) (A2 := .n1 aj) (notMem_map_alphaG pre _ (fun _ e => by cases e))
        (fun hm => by
          cases List.mem_append.mp hm with
          | inl h => injection List.mem_singleton.mp h with he; exact hsep_n1 aj he.symm
          | inr h => exact hsp'.2 h)
      have hs2 := PSCRule.applies_lm_3 (u1 := pre.map alphaG) (u2 := []) (u3 := p.1)
        (u4 := p.2 ++ [GSym.nt (BarNT.n1 aj)])
        (x1 := [.nt (.m5 A .p3 j)]) (x2 := [.nt sep]) (x3 := [.nt (.n1 aj)])
        (A1 := .m5 A .p2 j) (A2 := sep) (A3 := .hat aj) (notMem_map_alphaG pre _ (fun _ e => by cases e))
        (fun hm => by cases hm) (fun hm => hm_hat aj (by
          rw [hsp'.1]; exact List.mem_append_left _ hm))
      have hst1 : (masopustPSCG G).lmStep
          (pre.map alphaG ++ [.nt (.m5 A .p1 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))])
          (pre.map alphaG ++ [.nt (.m5 A .p2 j), .nt sep] ++ p.1 ++ [.nt (.hat aj)] ++ p.2 ++
            [.nt (.n1 (n1At G j))]) := by
        refine Exists.intro r5c1 (And.intro hr1 ?_)
        rw [hsp'.1]; simpa only [r5c1, aj, List.append_assoc, List.cons_append, List.nil_append] using hs1
      have hst2 : (masopustPSCG G).lmStep
          (pre.map alphaG ++ [.nt (.m5 A .p2 j), .nt sep] ++ p.1 ++ [.nt (.hat aj)] ++ p.2 ++
            [.nt (.n1 (n1At G j))])
          (pre.map alphaG ++ [.nt (.m5 A .p3 j), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G j))]) := by
        refine Exists.intro r5c2 (And.intro (hc2 j hj) ?_)
        rw [hsp'.1]; simpa only [r5c2, aj, List.append_assoc, List.cons_append, List.nil_append] using hs2
      exact RedStar.head hst1 (RedStar.single hst2)
  intro k; induction k with
  | zero => intro hk; exact step_12 0 hk
  | succ k' ih =>
    intro hk
    let r5c3 : PSCRule (BarNT N T) T :=
      { lhs := [.m5 A .p3 k', E, .n1 (n1At G k')],
        rhs := [[.nt (.m5 A .p1 (k' + 1))], [.nt E], [.nt (.n1 (n1At G (k' + 1)))]] }
    have hr3 : MemL r5c3 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
      (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro k'
          (And.intro (List.mem_range.mpr (Nat.lt_sub_of_add_lt hk)) (List.mem_map.mpr (Exists.intro E
            (And.intro hE rfl))))))))))))))
    have hs3 := PSCRule.applies_lm_3 (u1 := pre.map alphaG) (u2 := u2_c3) (u3 := []) (u4 := [])
      (x1 := [.nt (.m5 A .p1 (k' + 1))]) (x2 := [.nt E]) (x3 := [.nt (.n1 (n1At G (k' + 1)))])
      (A1 := .m5 A .p3 k') (A2 := E) (A3 := .n1 (n1At G k'))
      (notMem_map_alphaG pre _ (fun _ e => by cases e)) hc3_nm (fun hm => by cases hm)
    have hstep : (masopustPSCG G).lmStep
        (pre.map alphaG ++ [.nt (.m5 A .p3 k'), .nt sep] ++ midRest ++ [.nt (.n1 (n1At G k'))])
        (pre.map alphaG ++ [.nt (.m5 A .p1 (k' + 1)), .nt sep] ++ midRest ++
          [.nt (.n1 (n1At G (k' + 1)))]) := by
      refine Exists.intro r5c3 (And.intro hr3 ?_)
      have hm_eq : forall (X : BarNT N T) (z : BarNT N T),
          pre.map alphaG ++ [.nt X, .nt sep] ++ midRest ++ [.nt z] =
            pre.map alphaG ++ [.nt X] ++ ([.nt sep] ++ midRest) ++ [.nt z] := fun _ _ => by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hr_eq : forall (X : BarNT N T) (z : BarNT N T),
          pre.map alphaG ++ [.nt X] ++ u2_c3 ++ [.nt E] ++ [] ++ [.nt z] ++ [] =
            pre.map alphaG ++ [.nt X] ++ (u2_c3 ++ [.nt E]) ++ [.nt z] := fun _ _ => by
        simp only [List.append_nil, List.append_assoc]
      rw [hm_eq (.m5 A .p3 k') (.n1 (n1At G k')), hm_eq (.m5 A .p1 (k' + 1)) (.n1 (n1At G (k' + 1))),
        hc3_eq, <- hr_eq (.m5 A .p3 k') (.n1 (n1At G k')), <- hr_eq (.m5 A .p1 (k' + 1)) (.n1 (n1At G (k' + 1)))]
      exact hs3
    exact RedStar.trans (RedStar.tail (ih (Nat.lt_trans (Nat.lt_succ_self k') hk)) hstep) (step_12 (k' + 1) hk)

/-- Simulates Rule `5(a)-(d)` for `.binary A B C D` when `u.length >= 2`. -/
theorem lm_sim_binary {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {A B C D : N} (hkr : MemL (.binary A B C D) G.rules) {l r : List (GSym N T)}
    {s : List (GSym (BarNT N T) T)} (hc : EncConfig G (l ++ [.nt A, .nt B] ++ r) s) :
    Exists fun s' => RedStar (masopustPSCG G).lmStep s s' /\ EncConfig G (l ++ [.nt C, .nt D] ++ r) s' := by
  have hder' := RedStar.tail hc.1 (knf_step_of _ l r hkr)
  let n := (kUsedN1 G).length; have hnm1 : n - 1 < n := Nat.sub_lt (kUsedN1_pos G) (Nat.zero_lt_succ 0)
  have hmemB : MemL B G.toGrammar.usedNTs := mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr
    (Exists.intro (KRule.binary A B C D).toGRule (And.intro (List.mem_map.mpr (Exists.intro _ (And.intro hkr rfl)))
      (List.mem_append_left _ (by simp only [KRule.toGRule, collectNTs]
                                  exact List.mem_cons_of_mem A (List.mem_cons_self ..)))))))
  cases hrl : decide (2 <= r.length) with
  | true =>
    cases list_ge2_split_last2 r (of_decide_eq_true hrl) with | intro mid h1 => cases h1 with
      | intro x h2 => cases h2 with | intro y hr_eq =>
        have hc' : EncConfig G (l ++ [.nt A] ++ (.nt B :: mid) ++ [x, y]) s := by
          simpa only [hr_eq, List.append_assoc, List.cons_append, List.nil_append] using hc
        have hx := knf_mem_usedV_of_derives hc.1 (List.mem_append_right _ (by
          rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)))
        have hy := knf_mem_usedV_of_derives hc.1 (List.mem_append_right _ (by
          rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have hn34 : MemL (BarNT.pair3 x y) (kUsedN34 G) := List.mem_append_left _ (mem_flatMap_iff.mpr
          (Exists.intro x (And.intro hx (List.mem_map.mpr (Exists.intro y (And.intro hy rfl))))))
        let r5b1 : PSCRule (BarNT N T) T :=
          { lhs := [.m0_1 (.nt A), .n1 (.nt B), .endX],
            rhs := [[.nt (.m5 A .p1 0)], [.nt (.prime B)], [.nt (.n1 (n1At G 0))]] }
        let r5d1 : PSCRule (BarNT N T) T :=
          { lhs := [.m5 A .p3 (n - 1), .prime B, .pair3 x y, .n1 (n1At G (n - 1))],
            rhs := [[.nt (.m0_1 (.nt C))], [.nt (.n1 (.nt D))], [.nt (.pair3 x y)], [.nt .endX]] }
        have hrb : MemL r5b1 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
          (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        have hrd : MemL r5d1 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
          (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr (Exists.intro _ (And.intro hn34 rfl))))))))))
        have hc2 : forall j, j < n ->
            MemL
              { lhs := [.m5 A .p2 j, .prime B, .hat (n1At G j)],
                rhs := [[.nt (.m5 A .p3 j)], [.nt (.prime B)], [.nt (.n1 (n1At G j))]] }
              (masopustPSCG G).rules := fun j hj =>
          mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D) (And.intro hkr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro j (And.intro (List.mem_range.mpr hj)
                (List.mem_cons_self ..)))))))))))))
        have hsb := PSCRule.applies_lm_3 (u1 := l.map alphaG) (u2 := [])
          (u3 := mid.map alphaG ++ [.nt (.pair3 x y)]) (u4 := []) (x1 := [.nt (.m5 A .p1 0)])
          (x2 := [.nt (.prime B)]) (x3 := [.nt (.n1 (n1At G 0))])
          (A1 := .m0_1 (.nt A)) (A2 := .n1 (.nt B)) (A3 := .endX)
          (notMem_map_alphaG l _ (fun _ e => by cases e)) (fun hm => by cases hm)
          (fun hm => by
            cases List.mem_append.mp hm with
            | inl hm2 => exact notMem_map_alphaG mid _ (fun _ e => by cases e) hm2
            | inr e => cases List.mem_singleton.mp e)
        have hsd := PSCRule.applies_lm_4 (u1 := l.map alphaG) (u2 := []) (u3 := mid.map alphaG) (u4 := []) (u5 := [])
          (x1 := [.nt (.m0_1 (.nt C))]) (x2 := [.nt (.n1 (.nt D))]) (x3 := [.nt (.pair3 x y)]) (x4 := [.nt .endX])
          (A1 := .m5 A .p3 (n - 1)) (A2 := .prime B) (A3 := .pair3 x y) (A4 := .n1 (n1At G (n - 1)))
          (notMem_map_alphaG l _ (fun _ e => by cases e)) (fun hm => by cases hm)
          (notMem_map_alphaG mid _ (fun _ e => by cases e)) (fun hm => by cases hm)
        have hloop := lm_5c_loop hkr l (.prime B) (mid.map alphaG ++ [.nt (.pair3 x y)])
          ([.nt (.prime B)] ++ mid.map alphaG) (.pair3 x y) hn34 hc2 (fun _ e => by cases e)
          (fun _ hm => by
            cases List.mem_append.mp hm with
            | inl h => exact notMem_map_alphaG mid _ (fun _ e => by cases e) h
            | inr e => cases List.mem_singleton.mp e)
          (by simp only [List.append_assoc])
          (fun hm => by
            cases List.mem_cons.mp hm with
            | inl e => cases e
            | inr h => exact notMem_map_alphaG mid _ (fun _ e => by cases e) h) (n - 1) hnm1
        refine Exists.intro (encMid l (.nt C) (.nt D :: mid) x y) (And.intro ?_ (And.intro hder' (Or.inl
          (Exists.intro l (Exists.intro (.nt C) (Exists.intro (.nt D :: mid) (Exists.intro x (Exists.intro y
            (And.intro (by simp only [hr_eq, List.append_assoc, List.cons_append, List.nil_append]) rfl)))))))))
        let midB := l.map alphaG ++ [.nt (.m5 A .p1 0), .nt (.prime B)] ++
          (mid.map alphaG ++ [.nt (.pair3 x y)]) ++ [.nt (.n1 (n1At G 0))]
        let midD := l.map alphaG ++ [.nt (.m5 A .p3 (n - 1)), .nt (.prime B)] ++
          (mid.map alphaG ++ [.nt (.pair3 x y)]) ++ [.nt (.n1 (n1At G (n - 1)))]
        have hst_b : (masopustPSCG G).lmStep (encMid l (.nt A) (.nt B :: mid) x y) midB := by
          refine Exists.intro r5b1 (And.intro hrb ?_)
          simpa only [r5b1, encMid, midB, List.map_cons, alphaG, alphaSym, List.append_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hsb
        have hst_d : (masopustPSCG G).lmStep midD (encMid l (.nt C) (.nt D :: mid) x y) := by
          refine Exists.intro r5d1 (And.intro hrd ?_)
          simpa only [r5d1, encMid, midD, List.map_cons, alphaG, alphaSym, List.append_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hsd
        have hloop_rw : RedStar (masopustPSCG G).lmStep midB midD := hloop
        exact RedStar.trans (lm_reach_mid hc') (RedStar.head hst_b (RedStar.tail hloop_rw hst_d))
  | false =>
    cases r with
    | cons a r' =>
      cases r' with
      | cons _ _ => exact absurd (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (of_decide_eq_false hrl)
      | nil =>
        have hc' : EncConfig G (l ++ [.nt A] ++ [] ++ [.nt B, a]) s := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc
        have ha := knf_mem_usedV_of_derives hc.1 (List.mem_append_right _ (List.mem_cons_self ..))
        have hn34 : MemL (BarNT.pair4p B a) (kUsedN34 G) := List.mem_append_right _ (mem_flatMap_iff.mpr
          (Exists.intro B (And.intro hmemB (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))))))
        let r5b2 : PSCRule (BarNT N T) T :=
          { lhs := [.m0_1 (.nt A), .pair3 (.nt B) a, .endX],
            rhs := [[.nt (.m5 A .p1 0)], [.nt (.pair4p B a)], [.nt (.n1 (n1At G 0))]] }
        let r5d2 : PSCRule (BarNT N T) T :=
          { lhs := [.m5 A .p3 (n - 1), .pair4p B a, .n1 (n1At G (n - 1))],
            rhs := [[.nt (.m0_1 (.nt C))], [.nt (.pair3 (.nt D) a)], [.nt .endX]] }
        have hrb : MemL r5b2 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
          (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr (Exists.intro a (And.intro ha rfl)))))))))))))
        have hrd : MemL r5d2 (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
          (And.intro hkr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_map.mpr (Exists.intro a (And.intro ha rfl)))))))))
        have hc2 : forall j, j < n ->
            MemL
              { lhs := [.m5 A .p2 j, .pair4p B a, .hat (n1At G j)],
                rhs := [[.nt (.m5 A .p3 j)], [.nt (.pair4p B a)], [.nt (.n1 (n1At G j))]] }
              (masopustPSCG G).rules := fun j hj =>
          mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D) (And.intro hkr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro j (And.intro (List.mem_range.mpr hj)
                (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))))))))))))))))
        have hsb := PSCRule.applies_lm_3 (u1 := l.map alphaG) (u2 := []) (u3 := []) (u4 := [])
          (x1 := [.nt (.m5 A .p1 0)]) (x2 := [.nt (.pair4p B a)]) (x3 := [.nt (.n1 (n1At G 0))])
          (A1 := .m0_1 (.nt A)) (A2 := .pair3 (.nt B) a) (A3 := .endX)
          (notMem_map_alphaG l _ (fun _ e => by cases e)) (fun hm => by cases hm) (fun hm => by cases hm)
        have hsd := PSCRule.applies_lm_3 (u1 := l.map alphaG) (u2 := []) (u3 := []) (u4 := [])
          (x1 := [.nt (.m0_1 (.nt C))]) (x2 := [.nt (.pair3 (.nt D) a)]) (x3 := [.nt .endX])
          (A1 := .m5 A .p3 (n - 1)) (A2 := .pair4p B a) (A3 := .n1 (n1At G (n - 1)))
          (notMem_map_alphaG l _ (fun _ e => by cases e)) (fun hm => by cases hm) (fun hm => by cases hm)
        have hloop := lm_5c_loop hkr l (.pair4p B a) [] [] (.pair4p B a) hn34 hc2 (fun _ e => by cases e)
          (fun _ hm => by cases hm) rfl (fun hm => by cases hm) (n - 1) hnm1
        refine Exists.intro (encMid l (.nt C) [] (.nt D) a) (And.intro ?_ (And.intro hder' (Or.inl
          (Exists.intro l (Exists.intro (.nt C) (Exists.intro [] (Exists.intro (.nt D) (Exists.intro a
            (And.intro (by simp only [List.append_assoc, List.cons_append, List.nil_append]) rfl)))))))))
        let midB := l.map alphaG ++ [.nt (.m5 A .p1 0), .nt (.pair4p B a), .nt (.n1 (n1At G 0))]
        let midD := l.map alphaG ++ [.nt (.m5 A .p3 (n - 1)), .nt (.pair4p B a), .nt (.n1 (n1At G (n - 1)))]
        have hst_b : (masopustPSCG G).lmStep (encMid l (.nt A) [] (.nt B) a) midB := by
          refine Exists.intro r5b2 (And.intro hrb ?_)
          simpa only [r5b2, encMid, midB, List.map_nil, List.append_nil, List.append_assoc, List.cons_append,
            List.nil_append] using hsb
        have hst_d : (masopustPSCG G).lmStep midD (encMid l (.nt C) [] (.nt D) a) := by
          refine Exists.intro r5d2 (And.intro hrd ?_)
          simpa only [r5d2, encMid, midD, List.map_nil, List.append_nil, List.append_assoc, List.cons_append,
            List.nil_append] using hsd
        have hloop_rw : RedStar (masopustPSCG G).lmStep midB midD := by
          simpa only [midB, midD, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hloop
        exact RedStar.trans (lm_reach_mid hc') (RedStar.head hst_b (RedStar.tail hloop_rw hst_d))
    | nil =>
      have hc' : EncConfig G (l ++ [.nt A, .nt B]) s := by simpa only [List.append_nil, List.append_assoc] using hc
      let r5a : PSCRule (BarNT N T) T := { lhs := [.m0_2 (.nt A) (.nt B)], rhs := [[.nt (.m0_2 (.nt C) (.nt D))]] }
      have hr5a : MemL r5a (masopustPSCG G).rules := mem_r5 (mem_flatMap_iff.mpr (Exists.intro (.binary A B C D)
        (And.intro hkr (List.mem_cons_self ..))))
      have hsa : (masopustPSCG G).lmStep (encPen l (.nt A) (.nt B)) (encPen l (.nt C) (.nt D)) := by
        refine Exists.intro r5a (And.intro hr5a ?_)
        simpa only [r5a, encPen, List.singleton_append, List.append_assoc] using PSCRule.applies_lm_1
          (u1 := l.map alphaG) (u2 := [.nt .endX]) (x := [.nt (.m0_2 (.nt C) (.nt D))])
          (A := .m0_2 (.nt A) (.nt B)) (notMem_map_alphaG l _ (fun _ e => by cases e))
      exact Exists.intro (encPen l (.nt C) (.nt D)) (And.intro (RedStar.tail (lm_reach_pen hc') hsa) (And.intro hder'
        (Or.inr (Exists.intro l (Exists.intro (.nt C) (Exists.intro (.nt D)
          (And.intro (by simp only [List.append_nil]) rfl)))))))

/-- Unwraps `encPen (ts.map GSym.tm) (.tm a) (.tm b)` to `(ts ++ [a, b]).map GSym.tm` via Rule `6(a-c)`. -/
theorem lm_unwrap_term {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    (ts : List T) (a b : T) (ha : MemL a G.toGrammar.usedTerms) (hb : MemL b G.toGrammar.usedTerms)
    (hts : forall c, MemL c ts -> MemL c G.toGrammar.usedTerms) :
    RedStar (masopustPSCG G).lmStep (encPen (ts.map GSym.tm) (.tm a) (.tm b)) ((ts ++ [a, b]).map GSym.tm) := by
  let r6a : PSCRule (BarNT N T) T := { lhs := [.m0_2 (.tm a) (.tm b)], rhs := [[.nt (.m4 a b)]] }
  let r6c : PSCRule (BarNT N T) T := { lhs := [.m4 a b, .endX], rhs := [[.tm a], [.tm b]] }
  have hr6a : MemL r6a (masopustPSCG G).rules := mem_r6 (mem_flatMap_iff.mpr (Exists.intro a (And.intro ha
    (mem_flatMap_iff.mpr (Exists.intro b (And.intro hb (List.mem_cons_self ..)))))))
  have hr6c : MemL r6c (masopustPSCG G).rules := mem_r6 (mem_flatMap_iff.mpr (Exists.intro a (And.intro ha
    (mem_flatMap_iff.mpr (Exists.intro b (And.intro hb (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  have h6a : (masopustPSCG G).lmStep (encPen (ts.map GSym.tm) (.tm a) (.tm b))
      ((ts.map (fun (c : T) => alphaG (GSym.tm c))) ++ [.nt (BarNT.m4 a b), .nt BarNT.endX]) := by
    refine Exists.intro r6a (And.intro hr6a ?_)
    have heq1 : (ts.map (GSym.tm : T -> GSym N T)).map alphaG = ts.map (fun (c : T) => alphaG (GSym.tm c)) := by
      simp only [List.map_map]; rfl
    simpa only [r6a, encPen, heq1, List.singleton_append, List.append_assoc] using PSCRule.applies_lm_1
      (u1 := (ts.map (GSym.tm : T -> GSym N T)).map alphaG) (u2 := [.nt BarNT.endX]) (x := [.nt (BarNT.m4 a b)])
      (notMem_map_alphaG (ts.map GSym.tm) (BarNT.m0_2 (.tm a) (.tm b)) (fun _ e => by cases e))
  have h6b_loop : forall (done rem : List T), (forall c, MemL c rem -> MemL c G.toGrammar.usedTerms) ->
      RedStar (masopustPSCG G).lmStep
        (done.map GSym.tm ++ rem.map (fun (c : T) => alphaG (GSym.tm c)) ++ [.nt (BarNT.m4 a b), .nt BarNT.endX])
        ((done ++ rem).map GSym.tm ++ [.nt (BarNT.m4 a b), .nt BarNT.endX]) := by
    intro done rem; induction rem generalizing done with
    | nil => intro _; simp only [List.map_nil, List.append_nil]; exact RedStar.refl _
    | cons c rem' ih =>
      intro hrem; have hc := hrem c (List.mem_cons_self ..)
      let r6b : PSCRule (BarNT N T) T := { lhs := [.n1 (.bar c), .m4 a b], rhs := [[.tm c], [.nt (.m4 a b)]] }
      have hr6b : MemL r6b (masopustPSCG G).rules := mem_r6 (mem_flatMap_iff.mpr (Exists.intro a (And.intro ha
        (mem_flatMap_iff.mpr (Exists.intro b (And.intro hb (List.mem_append_right _ (List.mem_map.mpr
          (Exists.intro c (And.intro hc rfl))))))))))
      have hst : (masopustPSCG G).lmStep
          (done.map GSym.tm ++ (c :: rem').map (fun (d : T) => alphaG (GSym.tm d)) ++
            [.nt (BarNT.m4 a b), .nt BarNT.endX])
          ((done ++ [c]).map GSym.tm ++ rem'.map (fun (d : T) => alphaG (GSym.tm d)) ++
            [.nt (BarNT.m4 a b), .nt BarNT.endX]) := Exists.intro r6b (And.intro hr6b (by
        simpa only [r6b, alphaG, alphaSym, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using PSCRule.applies_lm_2 (u1 := done.map GSym.tm)
          (u2 := rem'.map (fun (d : T) => alphaG (GSym.tm d))) (u3 := [.nt BarNT.endX])
          (x1 := [.tm c]) (x2 := [.nt (BarNT.m4 a b)]) (A1 := .n1 (.bar c)) (A2 := .m4 a b)
          (fun hm => by cases List.mem_map.mp hm with | intro _ h => cases h.2)
          (fun hm => by cases List.mem_map.mp hm with | intro _ h => cases h.2)))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        RedStar.head hst (ih (done ++ [c]) (fun d hd => hrem d (List.mem_cons_of_mem c hd)))
  have h6c : (masopustPSCG G).lmStep (ts.map GSym.tm ++ [.nt (BarNT.m4 a b), .nt BarNT.endX])
      ((ts ++ [a, b]).map GSym.tm) := Exists.intro r6c (And.intro hr6c (by
    simpa only [r6c, List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append] using PSCRule.applies_lm_2 (u1 := ts.map GSym.tm) (u2 := []) (u3 := [])
      (x1 := [.tm a]) (x2 := [.tm b]) (A1 := BarNT.m4 a b) (A2 := BarNT.endX)
      (fun hm => by cases List.mem_map.mp hm with | intro _ h => cases h.2) (fun hm => by cases hm)))
  have h6b := h6b_loop [] ts hts; simp only [List.map_nil, List.nil_append] at h6b
  exact RedStar.head h6a (RedStar.tail h6b h6c)

/-- Completeness of `masopustPSCG G`: `G.toGrammar.Lang w -> (masopustPSCG G).langLM w`. -/
theorem masopustPSCG_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {w : List T} (hw : G.toGrammar.Lang w) : (masopustPSCG G).langLM w := by
  cases w with
  | nil => have h1 := knf_derives_nonempty hw; simp only [List.length_map, List.length_nil] at h1; cases h1
  | cons a0 w0 =>
    cases w0 with
    | nil =>
      have hm := (knf_singleton_mem_iff G a0).mp hw
      let r1a : PSCRule (BarNT N T) T := { lhs := [.start], rhs := [[.tm a0]] }
      have hr1a : MemL r1a (masopustPSCG G).rules := mem_r1 (mem_flatMap_iff.mpr (Exists.intro (.term G.start a0)
        (And.intro hm (by dsimp only; rw [ite_eq_left rfl]; exact List.mem_cons_self ..))))
      exact RedStar.single (Exists.intro r1a (And.intro hr1a
        (PSCRule.applies_lm_1 (u1 := []) (u2 := []) (fun h => by cases h))))
    | cons a1 w1 =>
      have hlen2 : 2 <= (a0 :: a1 :: w1).length := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      cases knf_derives_ge2_split_head hlen2 hw with | intro B h1 => cases h1 with | intro C h2 =>
        let r1b : PSCRule (BarNT N T) T := { lhs := [.start], rhs := [[.nt (.m0_2 (.nt B) (.nt C)), .nt .endX]] }
        have hr1b : MemL r1b (masopustPSCG G).rules := mem_r1 (mem_flatMap_iff.mpr (Exists.intro (.split G.start B C)
          (And.intro h2.1 (by dsimp only; rw [ite_eq_left rfl]; exact List.mem_cons_self ..))))
        have hstep1 : (masopustPSCG G).lmStep [.nt .start] (encPen [] (.nt B) (.nt C)) :=
          Exists.intro r1b (And.intro hr1b (PSCRule.applies_lm_1 (u1 := []) (u2 := []) (fun hm => by cases hm)))
        have hinit : EncConfig G [.nt B, .nt C] (encPen [] (.nt B) (.nt C)) :=
          And.intro (RedStar.single (knf_step_of _ [] [] h2.1))
            (Or.inr (Exists.intro [] (Exists.intro (.nt B) (Exists.intro (.nt C) (And.intro rfl rfl)))))
        have hsim : forall u, G.toGrammar.Derives [.nt B, .nt C] u ->
            Exists fun s => RedStar (masopustPSCG G).lmStep (encPen [] (.nt B) (.nt C)) s /\ EncConfig G u s := by
          intro u hu; induction hu with
          | refl => exact Exists.intro (encPen [] (.nt B) (.nt C)) (And.intro (RedStar.refl _) hinit)
          | @tail u v hdu hst ih =>
            cases ih with | intro s hs =>
              have hul : 2 <= u.length := by
                clear hs hst hw h2 s; induction hdu with
                | refl => exact Nat.le_refl 2
                | tail _ hst' ih' =>
                  refine step_cases hst' (fun r _ _ hr hu' hv' => ?_); subst hu' hv'
                  have hnc := knf_isNCG G r hr; simp only [List.length_append] at ih' |-
                  exact Nat.le_trans ih' (Nat.add_le_add_right (Nat.add_le_add_left hnc.2.2 _) _)
              refine step_cases hst (fun gr l r hr hul hv => mem_map_elim hr (fun kr hkr hke => ?_))
              rw [<- hke] at hul hv; subst hul hv; cases kr with
              | term _ _ =>
                cases lm_sim_term hkr hul hs.2 with | intro s' hs' =>
                  exact Exists.intro s' (And.intro (RedStar.trans hs.1 hs'.1) hs'.2)
              | split _ _ _ =>
                cases lm_sim_split hkr hul hs.2 with | intro s' hs' =>
                  exact Exists.intro s' (And.intro (RedStar.trans hs.1 hs'.1) hs'.2)
              | binary _ _ _ _ =>
                cases lm_sim_binary hkr hs.2 with | intro s' hs' =>
                  exact Exists.intro s' (And.intro (RedStar.trans hs.1 hs'.1) hs'.2)
        cases hsim ((a0 :: a1 :: w1).map GSym.tm) h2.2 with | intro sEnd hsEnd =>
          cases list_ge2_split_last2 (a0 :: a1 :: w1) hlen2 with | intro ts ht1 =>
            cases ht1 with | intro a ht2 => cases ht2 with | intro b hweq =>
              have hc' : EncConfig G (ts.map GSym.tm ++ [.tm a, .tm b]) sEnd := by
                simpa only [hweq, List.map_append, List.map_cons, List.map_nil] using hsEnd.2
              have husedT : forall c, MemL c (a0 :: a1 :: w1) -> MemL c G.toGrammar.usedTerms := fun c hc =>
                G.toGrammar.mem_usedTerms_of_derives hw c (List.mem_map.mpr (Exists.intro c (And.intro hc rfl)))
              have hunw := lm_unwrap_term ts a b
                (husedT a (by rw [hweq]; exact List.mem_append_right ts (List.mem_cons_self ..)))
                (husedT b (by
                  rw [hweq]; exact List.mem_append_right ts (List.mem_cons_of_mem a (List.mem_cons_self ..))))
                (fun c hc => husedT c (by rw [hweq]; exact List.mem_append_left [a, b] hc))
              rw [<- hweq] at hunw
              exact RedStar.head hstep1 (RedStar.trans hsEnd.1 (RedStar.trans (lm_reach_pen hc') hunw))


end PNP.MasopustT08
