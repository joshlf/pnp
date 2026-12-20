/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore

/-!
# Formal Grammars, Scattered Context Grammars, and Terminal Isolation

Standalone formal grammar infrastructure (zero external algebra dependencies) for
Tomas Masopust and Jiri Techet, *"Leftmost Derivations of Propagating Scattered
Context Grammars: A New Proof"*, *DMTCS* **10**(2):39-46 (2008),
`doi:10.46298/dmtcs.446`, anchored directly on `PNP.Huet80AbstractRewritingCore`
(`ARS`, `RedPlus`, `RedStar`).

## Main Components

1. **Constructive List & Pigeonhole Utilities (Section 1):**
   - Choice-free decidable branch lemmas (`ite_eq_left`, `ite_eq_right`),
     `splitFirst?`, order-preserving `dedup`, duplicate-free `NoDup`, and
     constructive pigeonhole bound `noDup_length_le_subset`.
2. **Formal Grammars, CSG, NCG, KNF, and Reversal Duality (Section 2):**
   - Symbols `GSym N T`, rules `GRule N T`, `Grammar.Step` as an `ARS`, `Grammar.Lang`,
     context-sensitive (`IsCSG`), noncontracting (`IsNCG`), strict Kuroda normal form
     (`IsKNF` and `KRule`/`KNFGrammar`), and string reversal `revGrammar`.
3. **Propagating Scattered Context Grammars & `lm <-> rm` Duality (Section 3):**
   - `PSCRule`, `PSCG`, `PSCG.IsPropagating`, `MatchMode` (`free`, `leftmost`,
     `rightmost`), gap-interleaved semantics `PSCG.Step`, `lmStep`, `rmStep`,
     `MatchTailLM`, and exact reversal duality `revPSCG` (`rmStep <-> lmStep`).
4. **CSG-to-NCG Embedding and Terminal Isolation (Section 4):**
   - `csg_isNCG` and Stage A terminal isolation (`TIsoRule`, `TIsoGrammar`,
     `ncgToTermIso`, `ncgToTermIso_lang`).
-/

set_option autoImplicit false

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Constructive Decidable, List, and Pigeonhole Utilities -/

/-- Pure ASCII membership predicate equivalent to `Membership.mem`. -/
abbrev MemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Membership.mem xs x

/-- Pure ASCII non-membership predicate. -/
abbrev NotMemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Not (Membership.mem xs x)

/-- Rewrites an `if-then-else` expression to its true branch under a true guard. -/
theorem ite_eq_left {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hp : p) :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

/-- Rewrites an `if-then-else` expression to its false branch under a false guard. -/
theorem ite_eq_right {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hnp : Not p) :
    (if p then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

/-- Left cancellation for `List.append`. -/
theorem list_append_cancel_left {alpha : Type} :
    forall (p a b : List alpha), p ++ a = p ++ b -> a = b
  | [], _, _, h => h
  | _ :: p, a, b, h => by
    injection h with _ htail
    exact list_append_cancel_left p a b htail

/-- Right cancellation for `List.append`. -/
theorem list_append_cancel_right {alpha : Type} (a b s : List alpha)
    (h : a ++ s = b ++ s) : a = b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append] at hrev
  have hcan := list_append_cancel_left s.reverse a.reverse b.reverse hrev
  have hrev2 := congrArg List.reverse hcan
  simp only [List.reverse_reverse] at hrev2
  exact hrev2

/-- Maps a function fixing every element of `xs` to `xs` itself. -/
theorem list_map_eq_self {alpha : Type} {f : alpha -> alpha} :
    forall {xs : List alpha}, (forall x, MemL x xs -> f x = x) -> xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x (List.mem_cons_self ..),
      list_map_eq_self (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Splits a list at the first occurrence of `x`, returning `some (pre, suf)` with `NotMemL x pre`. -/
def splitFirst? {alpha : Type} [DecidableEq alpha] (x : alpha) :
    List alpha -> Option (Prod (List alpha) (List alpha))
  | [] => none
  | y :: ys =>
    if y = x then some ([], ys)
    else match splitFirst? x ys with
      | none => none
      | some (pre, suf) => some (y :: pre, suf)

/-- `splitFirst? x xs = none` holds if and only if `NotMemL x xs`. -/
theorem splitFirst?_none_iff {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall (xs : List alpha), splitFirst? x xs = none <-> NotMemL x xs
  | [] => Iff.intro (fun _ hm => by cases hm) (fun _ => rfl)
  | y :: ys => by
    unfold splitFirst?
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [ite_eq_left hyx]
      refine Iff.intro (fun h => by cases h) (fun hm => ?_)
      exact absurd (Eq.subst hyx (List.mem_cons_self ..)) hm
    | isFalse hyx =>
      rw [ite_eq_right hyx]
      cases hsub : splitFirst? x ys with
      | none =>
        refine Iff.intro (fun _ hm => ?_) (fun _ => rfl)
        cases List.mem_cons.mp hm with
        | inl hxy => exact hyx hxy.symm
        | inr hmy => exact (splitFirst?_none_iff x ys).mp hsub hmy
      | some p =>
        refine Iff.intro (fun h => by cases h) (fun hm => ?_)
        have hnot : NotMemL x ys := fun hmy => hm (List.mem_cons_of_mem y hmy)
        have hn : splitFirst? x ys = none := (splitFirst?_none_iff x ys).mpr hnot
        rw [hn] at hsub
        cases hsub

/-- Specification of `splitFirst?`: `some (pre, suf)` decomposes `xs` at the first `x`. -/
theorem splitFirst?_some_spec {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall {xs pre suf : List alpha},
      splitFirst? x xs = some (pre, suf) -> xs = pre ++ x :: suf /\ NotMemL x pre
  | [], _, _, h => by cases h
  | y :: ys, pre, suf, h => by
    unfold splitFirst? at h
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [ite_eq_left hyx] at h
      injection h with hp
      have hp1 := congrArg Prod.fst hp
      have hp2 := congrArg Prod.snd hp
      dsimp only at hp1 hp2
      subst hp1 hp2 hyx
      exact And.intro rfl (fun hm => by cases hm)
    | isFalse hyx =>
      rw [ite_eq_right hyx] at h
      cases hsub : splitFirst? x ys with
      | none => rw [hsub] at h; cases h
      | some p =>
        rw [hsub] at h
        injection h with hp
        have hp1 := congrArg Prod.fst hp
        have hp2 := congrArg Prod.snd hp
        dsimp only at hp1 hp2
        subst hp1 hp2
        have ih := splitFirst?_some_spec x hsub
        refine And.intro (by rw [ih.1]; rfl) (fun hm => ?_)
        cases List.mem_cons.mp hm with
        | inl hxy => exact hyx hxy.symm
        | inr hmp => exact ih.2 hmp

/-- Every membership `MemL x xs` yields a leftmost split `xs = pre ++ [x] ++ suf` with `NotMemL x pre`. -/
theorem splitFirst?_some_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} {xs : List alpha}
    (hx : MemL x xs) :
    Exists fun pre => Exists fun suf => xs = pre ++ [x] ++ suf /\ NotMemL x pre := by
  cases h : splitFirst? x xs with
  | none => exact absurd hx ((splitFirst?_none_iff x xs).mp h)
  | some p =>
    have hs := splitFirst?_some_spec x h
    exact Exists.intro p.1 (Exists.intro p.2 (And.intro (by rw [hs.1]; simp) hs.2))

/-- Order-preserving deduplication of a list with decidable equality. -/
def dedup {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs => if MemL x xs then dedup xs else x :: dedup xs

/-- Membership in `dedup xs` coincides with membership in `xs`. -/
theorem mem_dedup {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {xs : List alpha}, MemL x (dedup xs) <-> MemL x xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | y :: ys => by
    unfold dedup
    cases (inferInstance : Decidable (MemL y ys)) with
    | isTrue hy =>
      rw [ite_eq_left hy, mem_dedup]
      exact Iff.intro (fun h => List.mem_cons_of_mem y h)
        (fun h => (List.mem_cons.mp h).elim (fun e => by rw [e]; exact hy) id)
    | isFalse hy =>
      rw [ite_eq_right hy]
      refine Iff.intro ?_ ?_
      . intro h
        cases List.mem_cons.mp h with
        | inl he => rw [he]; exact List.mem_cons_self ..
        | inr hm => exact List.mem_cons_of_mem y (mem_dedup.mp hm)
      . intro h
        cases List.mem_cons.mp h with
        | inl he => rw [he]; exact List.mem_cons_self ..
        | inr hm => exact List.mem_cons_of_mem y (mem_dedup.mpr hm)

/-- Inductive duplicate-free predicate on lists. -/
inductive NoDup {alpha : Type} : List alpha -> Prop where
  | nil : NoDup []
  | cons {x : alpha} {xs : List alpha} : NotMemL x xs -> NoDup xs -> NoDup (x :: xs)

/-- `dedup xs` is always duplicate-free. -/
theorem noDup_dedup {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha), NoDup (dedup xs)
  | [] => NoDup.nil
  | y :: ys => by
    unfold dedup
    cases (inferInstance : Decidable (MemL y ys)) with
    | isTrue hy => rw [ite_eq_left hy]; exact noDup_dedup ys
    | isFalse hy =>
      rw [ite_eq_right hy]
      exact NoDup.cons (fun hm => hy (mem_dedup.mp hm)) (noDup_dedup ys)

/-- Erasing a member strictly reduces list length by one. -/
theorem length_erase_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {ys : List alpha}, MemL x ys -> (ys.erase x).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
    rw [List.erase_cons]
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [beq_iff_eq.mpr hyx]
      rfl
    | isFalse hyx =>
      rw [beq_false_of_ne hyx]
      cases List.mem_cons.mp h with
      | inl hxy => exact absurd hxy.symm hyx
      | inr hmy =>
        simp only [List.length_cons]
        exact congrArg Nat.succ (length_erase_of_mem hmy)

/-- Erasing `x` preserves membership of every element `Ne y x`. -/
theorem mem_erase_of_ne {alpha : Type} [DecidableEq alpha] {x y : alpha} (hne : Ne y x) :
    forall {zs : List alpha}, MemL y zs -> MemL y (zs.erase x)
  | [], h => by cases h
  | z :: zs, h => by
    rw [List.erase_cons]
    cases (inferInstance : Decidable (z = x)) with
    | isTrue hzx =>
      rw [beq_iff_eq.mpr hzx]
      cases List.mem_cons.mp h with
      | inl hyz => exact absurd (hyz.trans hzx) hne
      | inr hmz => exact hmz
    | isFalse hzx =>
      rw [beq_false_of_ne hzx]
      cases List.mem_cons.mp h with
      | inl hyz => rw [hyz]; exact List.mem_cons_self ..
      | inr hmz => exact List.mem_cons_of_mem z (mem_erase_of_ne hne hmz)

/-- Constructive list pigeonhole bound: duplicate-free list inside `nodes` has `length <= nodes.length`. -/
theorem noDup_length_le_subset {alpha : Type} [DecidableEq alpha] :
    forall {xs nodes : List alpha}, NoDup xs -> (forall x, MemL x xs -> MemL x nodes) ->
      xs.length <= nodes.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, nodes, NoDup.cons hnx hnd, hsub => by
    have hx_in : MemL x nodes := hsub x (List.mem_cons_self ..)
    have hlen : (nodes.erase x).length + 1 = nodes.length := length_erase_of_mem hx_in
    have hsub' : forall y, MemL y xs -> MemL y (nodes.erase x) := by
      intro y hy
      have hne : Ne y x := fun he => hnx (by rw [<- he]; exact hy)
      exact mem_erase_of_ne hne (hsub y (List.mem_cons_of_mem x hy))
    have ih := noDup_length_le_subset hnd hsub'
    rw [<- hlen]
    exact Nat.succ_le_succ ih

/-- FlatMap membership characterization. -/
theorem mem_flatMap_iff {alpha beta : Type} {f : alpha -> List beta} {y : beta} {xs : List alpha} :
    MemL y (xs.flatMap f) <-> Exists fun x => MemL x xs /\ MemL y (f x) :=
  List.mem_flatMap

/-! ## Section 2: Formal Grammars, CSG, NCG, KNF, and Reversal Duality -/

/-- Disjoint union of nonterminal symbols `N` and terminal symbols `T`. -/
inductive GSym (N T : Type) : Type where
  | nt : N -> GSym N T
  | tm : T -> GSym N T
  deriving DecidableEq, Repr

/-- Boolean predicate testing whether a grammar symbol is a nonterminal. -/
def GSym.isNT {N T : Type} : GSym N T -> Bool
  | .nt _ => true
  | .tm _ => false

/-- Injectivity of `GSym.nt`. -/
theorem GSym.nt_inj {N T : Type} {a b : N} (h : (GSym.nt a : GSym N T) = GSym.nt b) : a = b := by
  injection h

/-- Injectivity of `GSym.tm`. -/
theorem GSym.tm_inj {N T : Type} {a b : T} (h : (GSym.tm a : GSym N T) = GSym.tm b) : a = b := by
  injection h

/-- A phrase-structure production rule `lhs -> rhs` over alphabet `GSym N T`. -/
structure GRule (N T : Type) : Type where
  -- Left-hand side sentential pattern.
  lhs : List (GSym N T)
  -- Right-hand side replacement word.
  rhs : List (GSym N T)
  deriving DecidableEq, Repr

/-- A formal grammar `G = (V, T, P, S)` with nonterminal type `N` and terminal type `T`. -/
structure Grammar (N T : Type) : Type where
  -- Start nonterminal `S`.
  start : N
  -- Finite list of production rules `P`.
  rules : List (GRule N T)

/-- One-step grammar derivation `u =>_G v` as an `ARS (List (GSym N T))`. -/
def Grammar.Step {N T : Type} (G : Grammar N T) : ARS (List (GSym N T)) :=
  fun u v =>
    Exists fun r => Exists fun pre => Exists fun suf =>
      MemL r G.rules /\ u = pre ++ r.lhs ++ suf /\ v = pre ++ r.rhs ++ suf

/-- Reflexive-transitive closure `=>*_G` inherited from `Huet80`. -/
abbrev Grammar.Derives {N T : Type} (G : Grammar N T) :
    List (GSym N T) -> List (GSym N T) -> Prop :=
  RedStar G.Step

/-- Language `L(G)` of terminal words derived from `[nt G.start]`. -/
def Grammar.Lang {N T : Type} (G : Grammar N T) (w : List T) : Prop :=
  G.Derives [.nt G.start] (w.map GSym.tm)

/-- Context-framing lemma: if `u =>_G v`, then `l ++ u ++ r =>_G l ++ v ++ r`. -/
theorem Grammar.Step.frame {N T : Type} {G : Grammar N T} {u v : List (GSym N T)}
    (l r : List (GSym N T)) (h : G.Step u v) : G.Step (l ++ u ++ r) (l ++ v ++ r) := by
  cases h with
  | intro rl h1 =>
    cases h1 with
    | intro pre h2 =>
      cases h2 with
      | intro suf h3 =>
        cases h3 with
        | intro hmem h4 =>
          cases h4 with
          | intro hu hv =>
            subst hu hv
            refine Exists.intro rl (Exists.intro (l ++ pre) (Exists.intro (suf ++ r)
              (And.intro hmem (And.intro ?_ ?_)))) <;>
              simp only [List.append_assoc]

/-- Context-framing lemma lifted to `RedStar G.Step`. -/
theorem Grammar.Derives.frame {N T : Type} {G : Grammar N T} {u v : List (GSym N T)}
    (l r : List (GSym N T)) (h : G.Derives u v) : G.Derives (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (Grammar.Step.frame l r hs)

/-- Collects all nonterminals occurring in a symbol list. -/
def collectNTs {N T : Type} : List (GSym N T) -> List N
  | [] => []
  | .nt a :: xs => a :: collectNTs xs
  | .tm _ :: xs => collectNTs xs

/-- Collects all terminals occurring in a symbol list. -/
def collectTerms {N T : Type} : List (GSym N T) -> List T
  | [] => []
  | .nt _ :: xs => collectTerms xs
  | .tm a :: xs => a :: collectTerms xs

/-- Membership characterization for `collectNTs`. -/
theorem mem_collectNTs_iff {N T : Type} {a : N} :
    forall {xs : List (GSym N T)}, MemL a (collectNTs xs) <-> MemL (GSym.nt a) xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | .nt b :: xs => by
    simp only [collectNTs, List.mem_cons, mem_collectNTs_iff]
    exact Iff.intro (fun h => h.elim (fun e => Or.inl (congrArg GSym.nt e)) Or.inr)
      (fun h => h.elim (fun e => Or.inl (GSym.nt_inj e)) Or.inr)
  | .tm _ :: xs => by
    simp only [collectNTs, List.mem_cons, mem_collectNTs_iff]
    exact Iff.intro (fun h => Or.inr h) (fun h => h.elim (fun e => by cases e) id)

/-- Membership characterization for `collectTerms`. -/
theorem mem_collectTerms_iff {N T : Type} {a : T} :
    forall {xs : List (GSym N T)}, MemL a (collectTerms xs) <-> MemL (GSym.tm a) xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | .nt _ :: xs => by
    simp only [collectTerms, List.mem_cons, mem_collectTerms_iff]
    exact Iff.intro (fun h => Or.inr h) (fun h => h.elim (fun e => by cases e) id)
  | .tm b :: xs => by
    simp only [collectTerms, List.mem_cons, mem_collectTerms_iff]
    exact Iff.intro (fun h => h.elim (fun e => Or.inl (congrArg GSym.tm e)) Or.inr)
      (fun h => h.elim (fun e => Or.inl (GSym.tm_inj e)) Or.inr)

/-- `collectNTs` recovers `xs` from `xs.map GSym.nt`. -/
theorem collectNTs_map_nt {N T : Type} :
    forall (xs : List N), collectNTs (xs.map (GSym.nt : N -> GSym N T)) = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (collectNTs_map_nt xs)

/-- Finite list of all nonterminals appearing in `G.start` or any rule of `G` (always nonempty). -/
def Grammar.usedNTs {N T : Type} [DecidableEq N] (G : Grammar N T) : List N :=
  dedup (G.start :: G.rules.flatMap (fun r => collectNTs r.lhs ++ collectNTs r.rhs))

/-- Finite list of all terminals appearing in any rule of `G`. -/
def Grammar.usedTerms {N T : Type} [DecidableEq T] (G : Grammar N T) : List T :=
  dedup (G.rules.flatMap (fun r => collectTerms r.lhs ++ collectTerms r.rhs))

/-- Finite list of all symbols (`GSym N T`) appearing in `G`. -/
def Grammar.usedV {N T : Type} [DecidableEq N] [DecidableEq T] (G : Grammar N T) : List (GSym N T) :=
  G.usedNTs.map GSym.nt ++ G.usedTerms.map GSym.tm

/-- `G.start` always belongs to `G.usedNTs`. -/
theorem Grammar.start_mem_usedNTs {N T : Type} [DecidableEq N] (G : Grammar N T) :
    MemL G.start G.usedNTs :=
  mem_dedup.mpr (List.mem_cons_self ..)

/-- Any terminal appearing in a word derived from `[nt G.start]` lies in `G.usedTerms`. -/
theorem Grammar.mem_usedTerms_of_derives {N T : Type} [DecidableEq T]
    {G : Grammar N T} {w : List (GSym N T)} (hd : G.Derives [.nt G.start] w) :
    forall a, MemL (GSym.tm a) w -> MemL a G.usedTerms := by
  induction hd with
  | refl =>
    intro a ha
    simp only [List.mem_singleton] at ha
    cases ha
  | tail _ hstep ih =>
    intro a ha
    cases hstep with
    | intro r h1 =>
      cases h1 with
      | intro pre h2 =>
        cases h2 with
        | intro suf h3 =>
          cases h3 with
          | intro hr h4 =>
            cases h4 with
            | intro hu hv =>
              subst hu hv
              simp only [List.mem_append] at ha
              cases ha with
              | inl hpr =>
                cases hpr with
                | inl hp => exact ih a (List.mem_append_left _ (List.mem_append_left _ hp))
                | inr hrr =>
                  exact mem_dedup.mpr (mem_flatMap_iff.mpr (Exists.intro r (And.intro hr
                    (List.mem_append_right _ (mem_collectTerms_iff.mpr hrr)))))
              | inr hsuf => exact ih a (List.mem_append_right _ hsuf)

/-- Context-sensitive rule predicate: `x A y -> x u y` with `Ne u []`. -/
def GRule.IsCS {N T : Type} (r : GRule N T) : Prop :=
  Exists fun pre => Exists fun A => Exists fun suf => Exists fun u =>
    Ne u [] /\ r.lhs = pre ++ [.nt A] ++ suf /\ r.rhs = pre ++ u ++ suf

/-- Noncontracting rule predicate: `lhs` contains a nonterminal and `1 <= |lhs| <= |rhs|`. -/
def GRule.IsNC {N T : Type} (r : GRule N T) : Prop :=
  (Exists fun A => MemL (GSym.nt A) r.lhs) /\ 1 <= r.lhs.length /\ r.lhs.length <= r.rhs.length

/-- Strict Kuroda normal form rule predicate: `AB -> CD`, `A -> BC`, or `A -> a`. -/
def GRule.IsKuroda {N T : Type} (r : GRule N T) : Prop :=
  (Exists fun A => Exists fun B => Exists fun C => Exists fun D =>
    r.lhs = [.nt A, .nt B] /\ r.rhs = [.nt C, .nt D]) \/
  (Exists fun A => Exists fun B => Exists fun C =>
    r.lhs = [.nt A] /\ r.rhs = [.nt B, .nt C]) \/
  (Exists fun A => Exists fun a =>
    r.lhs = [.nt A] /\ r.rhs = [.tm a])

/-- Structured representation of a strict Kuroda normal form rule (`AB -> CD`, `A -> BC`, `A -> a`). -/
inductive KRule (N T : Type) : Type where
  | binary : N -> N -> N -> N -> KRule N T
  | split : N -> N -> N -> KRule N T
  | term : N -> T -> KRule N T
  deriving DecidableEq, Repr

/-- Converts a structured `KRule` into a standard `GRule`. -/
def KRule.toGRule {N T : Type} : KRule N T -> GRule N T
  | .binary A B C D => { lhs := [.nt A, .nt B], rhs := [.nt C, .nt D] }
  | .split A B C => { lhs := [.nt A], rhs := [.nt B, .nt C] }
  | .term A a => { lhs := [.nt A], rhs := [.tm a] }

/-- Structured Kuroda normal form grammar. -/
structure KNFGrammar (N T : Type) : Type where
  -- Start nonterminal `S`.
  start : N
  -- Finite list of Kuroda rules.
  rules : List (KRule N T)

/-- Converts a `KNFGrammar` to a `Grammar`. -/
def KNFGrammar.toGrammar {N T : Type} (G : KNFGrammar N T) : Grammar N T where
  start := G.start
  rules := G.rules.map KRule.toGRule

/-- Context-sensitive grammar predicate. -/
def Grammar.IsCSG {N T : Type} (G : Grammar N T) : Prop :=
  forall r, MemL r G.rules -> r.IsCS

/-- Noncontracting grammar predicate. -/
def Grammar.IsNCG {N T : Type} (G : Grammar N T) : Prop :=
  forall r, MemL r G.rules -> r.IsNC

/-- Strict Kuroda normal form grammar predicate (no unit rules `A -> B`). -/
def Grammar.IsKNF {N T : Type} (G : Grammar N T) : Prop :=
  forall r, MemL r G.rules -> r.IsKuroda

/-- Every `KNFGrammar` automatically satisfies `Grammar.IsKNF`. -/
theorem KNFGrammar.isKNF {N T : Type} (G : KNFGrammar N T) : G.toGrammar.IsKNF := by
  intro r hr
  cases List.mem_map.mp hr with
  | intro kr hkr =>
    cases hkr with
    | intro hkmem hkeq =>
      subst hkeq
      cases kr with
      | binary A B C D =>
        exact Or.inl (Exists.intro A (Exists.intro B (Exists.intro C (Exists.intro D (And.intro rfl rfl)))))
      | split A B C =>
        exact Or.inr (Or.inl (Exists.intro A (Exists.intro B (Exists.intro C (And.intro rfl rfl)))))
      | term A a =>
        exact Or.inr (Or.inr (Exists.intro A (Exists.intro a (And.intro rfl rfl))))

/-- Decidably extracts a `KRule` from a `GRule` when it has strict Kuroda shape. -/
def GRule.toKRule? {N T : Type} (r : GRule N T) : Option (KRule N T) :=
  match r.lhs, r.rhs with
  | [.nt A, .nt B], [.nt C, .nt D] => some (.binary A B C D)
  | [.nt A], [.nt B, .nt C] => some (.split A B C)
  | [.nt A], [.tm a] => some (.term A a)
  | _, _ => none

/-- Specification of `GRule.toKRule?` on Kuroda rules. -/
theorem GRule.toKRule?_of_isKuroda {N T : Type} {r : GRule N T} (hk : r.IsKuroda) :
    Exists fun kr : KRule N T => r.toKRule? = some kr /\ kr.toGRule = r := by
  cases r with | mk lhs rhs =>
  exact match hk with
    | Or.inl (Exists.intro A (Exists.intro B (Exists.intro C (Exists.intro D (And.intro hl hr))))) =>
      Exists.intro (.binary A B C D) (And.intro
        (by dsimp only at hl hr; unfold GRule.toKRule?; rw [hl, hr])
        (by dsimp only at hl hr; unfold KRule.toGRule; rw [hl, hr]))
    | Or.inr (Or.inl (Exists.intro A (Exists.intro B (Exists.intro C (And.intro hl hr))))) =>
      Exists.intro (.split A B C) (And.intro
        (by dsimp only at hl hr; unfold GRule.toKRule?; rw [hl, hr])
        (by dsimp only at hl hr; unfold KRule.toGRule; rw [hl, hr]))
    | Or.inr (Or.inr (Exists.intro A (Exists.intro a (And.intro hl hr)))) =>
      Exists.intro (.term A a) (And.intro
        (by dsimp only at hl hr; unfold GRule.toKRule?; rw [hl, hr])
        (by dsimp only at hl hr; unfold KRule.toGRule; rw [hl, hr]))

/-- Converts any `Grammar` satisfying `IsKNF` into a `KNFGrammar` with identical rule list. -/
def Grammar.toKNFGrammar {N T : Type} (G : Grammar N T) : KNFGrammar N T where
  start := G.start
  rules := G.rules.filterMap GRule.toKRule?

/-- If `G.IsKNF`, then `G.toKNFGrammar.toGrammar = G`. -/
theorem Grammar.toKNFGrammar_toGrammar {N T : Type} {G : Grammar N T} (hk : G.IsKNF) :
    G.toKNFGrammar.toGrammar = G := by
  cases G with | mk st rs =>
  simp only [Grammar.toKNFGrammar, KNFGrammar.toGrammar]
  congr 1
  suffices forall r, MemL r rs -> r.IsKuroda from
    by
      clear hk
      induction rs with
      | nil => rfl
      | cons r0 rs0 ih =>
        have hr0 : r0.IsKuroda := this r0 (List.mem_cons_self ..)
        cases GRule.toKRule?_of_isKuroda hr0 with
        | intro kr hk2 =>
          simp only [List.filterMap_cons, hk2.1, List.map_cons, hk2.2]
          exact congrArg (List.cons r0) (ih (fun r hr => this r (List.mem_cons_of_mem r0 hr)))
  exact hk

/-- Reversed language `revLang L w <-> L w.reverse`. -/
def revLang {T : Type} (L : List T -> Prop) (w : List T) : Prop :=
  L w.reverse

/-- Reverses every production rule in a grammar. -/
def revGrammar {N T : Type} (G : Grammar N T) : Grammar N T where
  start := G.start
  rules := G.rules.map (fun r => { lhs := r.lhs.reverse, rhs := r.rhs.reverse })

/-- Reversing a context-sensitive grammar yields a context-sensitive grammar. -/
theorem revGrammar_isCSG {N T : Type} {G : Grammar N T} (hcs : G.IsCSG) :
    (revGrammar G).IsCSG := by
  intro r hr
  cases List.mem_map.mp hr with
  | intro r0 hr0_eq =>
    have hr0 := hr0_eq.1
    rw [<- hr0_eq.2]
    exact match hcs r0 hr0 with
    | Exists.intro pre (Exists.intro A (Exists.intro suf (Exists.intro u (And.intro hne (And.intro hl hrhs))))) =>
      Exists.intro suf.reverse (Exists.intro A (Exists.intro pre.reverse (Exists.intro u.reverse
        (And.intro (fun hrev => hne (by
          have h2 := congrArg List.reverse hrev
          simpa only [List.reverse_reverse, List.reverse_nil] using h2))
          (And.intro (by simp only [hl, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc])
            (by simp only [hrhs, List.reverse_append, List.append_assoc]))))))

/-- Reversed single-step derivation correspondence for `revGrammar`. -/
theorem revGrammar_step_iff {N T : Type} {G : Grammar N T} {u v : List (GSym N T)} :
    (revGrammar G).Step u v <-> G.Step u.reverse v.reverse := by
  constructor
  . intro h
    exact match h with
    | Exists.intro r (Exists.intro pre (Exists.intro suf (And.intro hr (And.intro hu hv)))) => by
      subst hu hv
      exact match List.mem_map.mp hr with
      | Exists.intro r0 (And.intro hr0 heq) =>
        Exists.intro r0 (Exists.intro suf.reverse (Exists.intro pre.reverse
          (And.intro hr0 (And.intro
            (by rw [<- heq]; simp only [List.reverse_append, List.reverse_reverse, List.append_assoc])
            (by rw [<- heq]; simp only [List.reverse_append, List.reverse_reverse, List.append_assoc])))))
  . intro h
    exact match h with
    | Exists.intro r0 (Exists.intro pre (Exists.intro suf (And.intro hr0 (And.intro hu hv)))) =>
      Exists.intro { lhs := r0.lhs.reverse, rhs := r0.rhs.reverse }
        (Exists.intro suf.reverse (Exists.intro pre.reverse
          (And.intro (List.mem_map.mpr (Exists.intro r0 (And.intro hr0 rfl)))
            (And.intro
              (by
                dsimp only
                have := congrArg List.reverse hu
                simp only [List.reverse_reverse, List.reverse_append] at this
                rw [<- List.append_assoc] at this
                exact this)
              (by
                dsimp only
                have := congrArg List.reverse hv
                simp only [List.reverse_reverse, List.reverse_append] at this
                rw [<- List.append_assoc] at this
                exact this)))))

/-- `revGrammar G` derives `w.reverse` iff `G` derives `w`. -/
theorem revGrammar_derives_iff {N T : Type} {G : Grammar N T} {u v : List (GSym N T)} :
    (revGrammar G).Derives u v <-> G.Derives u.reverse v.reverse := by
  constructor
  . intro h
    induction h with
    | refl => exact RedStar.refl _
    | tail _ hs ih => exact RedStar.tail ih (revGrammar_step_iff.mp hs)
  . intro h
    have h1 : G.Derives u.reverse v.reverse := h
    suffices forall a b, G.Derives a b -> (revGrammar G).Derives a.reverse b.reverse by
      simpa only [List.reverse_reverse] using this u.reverse v.reverse h1
    intro a b hab
    induction hab with
    | refl => exact RedStar.refl _
    | tail _ hs ih =>
      refine RedStar.tail ih (revGrammar_step_iff.mpr ?_)
      simpa only [List.reverse_reverse] using hs

/-- `L(revGrammar G) = revLang (L(G))`. -/
theorem revGrammar_lang {N T : Type} (G : Grammar N T) (w : List T) :
    (revGrammar G).Lang w <-> revLang G.Lang w := by
  unfold Grammar.Lang revLang
  change (revGrammar G).Derives [.nt G.start] (w.map GSym.tm) <->
    G.Derives [.nt G.start] (w.reverse.map GSym.tm)
  have h := @revGrammar_derives_iff N T G [.nt G.start] (w.map GSym.tm)
  simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_reverse] using h

/-! ## Section 3: Propagating Scattered Context Grammars and `lm <-> rm` Duality -/

/-- Interleaves `n + 1` gap lists with `n` middle slices: `g_0 ++ m_0 ++ g_1 ++ ... ++ g_n`. -/
def interleave {alpha : Type} : List (List alpha) -> List (List alpha) -> List alpha
  | [g], [] => g
  | g :: gs, m :: ms => g ++ m ++ interleave gs ms
  | _, _ => []

/-- Reversing an interleaved word reverses both gap/slice orders and each constituent word. -/
theorem interleave_reverse {alpha : Type} :
    forall (gaps mids : List (List alpha)), gaps.length = mids.length + 1 ->
      (interleave gaps mids).reverse =
        interleave (gaps.map List.reverse).reverse (mids.map List.reverse).reverse
  | [g], [], _ => by
    simp only [interleave, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
  | g :: g' :: gs, m :: ms, hlen => by
    have hlen' : (g' :: gs).length = ms.length + 1 := by
      simp only [List.length_cons] at hlen
      exact Nat.succ.inj hlen
    have ih := interleave_reverse (g' :: gs) ms hlen'
    change ((g ++ m ++ interleave (g' :: gs) ms).reverse) =
      interleave ((g :: g' :: gs).map List.reverse).reverse ((m :: ms).map List.reverse).reverse
    simp only [List.reverse_append]
    rw [ih]
    clear ih hlen'
    suffices forall (xs : List (List alpha)) (ys : List (List alpha)) (a b : List alpha),
        xs.length = ys.length + 1 ->
        interleave (xs ++ [a]) (ys ++ [b]) = interleave xs ys ++ b ++ a by
      have h1 : ((g' :: gs).map List.reverse).reverse.length =
          (ms.map List.reverse).reverse.length + 1 := by
        simp only [List.length_reverse, List.length_map]
        exact Nat.succ.inj hlen
      have h2 := this ((g' :: gs).map List.reverse).reverse (ms.map List.reverse).reverse
        g.reverse m.reverse h1
      simpa only [List.map_cons, List.reverse_cons, List.append_assoc] using h2.symm
    intro xs
    induction xs with
    | nil => intro ys a b h; simp only [List.length_nil] at h; cases h
    | cons x xs ihx =>
      intro ys a b h
      cases xs with
      | nil =>
        cases ys with
        | nil => simp only [interleave, List.cons_append, List.nil_append, List.append_assoc]
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
      | cons x2 xs2 =>
        cases ys with
        | nil => simp only [List.length_cons, List.length_nil] at h; cases h
        | cons y ys2 =>
          simp only [List.length_cons] at h
          have hsub : (x2 :: xs2).length = ys2.length + 1 := Nat.succ.inj h
          have ih' := ihx ys2 a b hsub
          simp only [List.cons_append, interleave]
          rw [<- List.cons_append, ih']
          simp only [List.append_assoc]
  | [], _, hlen => by simp only [List.length_nil] at hlen; cases hlen
  | [_], _ :: _, hlen => by simp only [List.length_cons] at hlen; cases hlen

/-- Scattered context production rule `(A_1, ..., A_n) -> (x_1, ..., x_n)`. -/
structure PSCRule (N T : Type) : Type where
  -- Tuple of nonterminals matched left-to-right.
  lhs : List N
  -- Tuple of replacement words.
  rhs : List (List (GSym N T))
  deriving DecidableEq, Repr

/-- Propagating well-formedness: `lhs` is nonempty, `|lhs| = |rhs|`, and every `x in rhs` is nonempty. -/
def PSCRule.IsPropagating {N T : Type} (r : PSCRule N T) : Prop :=
  Ne r.lhs [] /\ r.lhs.length = r.rhs.length /\ (forall x, MemL x r.rhs -> Ne x [])

/-- A scattered context grammar `G = (V, T, P, S)`. -/
structure PSCG (N T : Type) : Type where
  -- Start nonterminal `S`.
  start : N
  -- Finite list of scattered context rules `P`.
  rules : List (PSCRule N T)

/-- Propagating scattered context grammar predicate. -/
def PSCG.IsPropagating {N T : Type} (G : PSCG N T) : Prop :=
  forall r, MemL r G.rules -> r.IsPropagating

/-- Derivation mode for scattered context grammars: free, leftmost, or rightmost. -/
inductive MatchMode : Type where
  | free
  | leftmost
  | rightmost
  deriving DecidableEq, Repr

/-- One-step scattered context application of `r` to `u` yielding `v` under `mode`. -/
def PSCRule.Applies {N T : Type} (mode : MatchMode) (r : PSCRule N T)
    (u v : List (GSym N T)) : Prop :=
  r.lhs.length = r.rhs.length /\
  Exists fun gaps : List (List (GSym N T)) =>
    gaps.length = r.lhs.length + 1 /\
    u = interleave gaps (r.lhs.map (fun A => [GSym.nt A])) /\
    v = interleave gaps r.rhs /\
    (mode = .leftmost -> forall (i : Nat) (hl : i < r.lhs.length) (hg : i < gaps.length),
      NotMemL (GSym.nt r.lhs[i]) gaps[i]) /\
    (mode = .rightmost -> forall (i : Nat) (hl : i < r.lhs.length) (hg : i + 1 < gaps.length),
      NotMemL (GSym.nt r.lhs[i]) gaps[i + 1])

/-- One-step scattered context derivation `ARS` parameterized by `mode`. -/
def PSCG.Step {N T : Type} (mode : MatchMode) (G : PSCG N T) : ARS (List (GSym N T)) :=
  fun u v => Exists fun r => MemL r G.rules /\ r.Applies mode u v

/-- Leftmost derivation step `lm=>_G`. -/
abbrev PSCG.lmStep {N T : Type} (G : PSCG N T) : ARS (List (GSym N T)) :=
  PSCG.Step .leftmost G

/-- Rightmost derivation step `rm=>_G`. -/
abbrev PSCG.rmStep {N T : Type} (G : PSCG N T) : ARS (List (GSym N T)) :=
  PSCG.Step .rightmost G

/-- Unrestricted derivation step `=>_G`. -/
abbrev PSCG.freeStep {N T : Type} (G : PSCG N T) : ARS (List (GSym N T)) :=
  PSCG.Step .free G

/-- Leftmost language `L(G, lm)`. -/
def PSCG.langLM {N T : Type} (G : PSCG N T) (w : List T) : Prop :=
  RedStar G.lmStep [.nt G.start] (w.map GSym.tm)

/-- Rightmost language `L(G, rm)`. -/
def PSCG.langRM {N T : Type} (G : PSCG N T) (w : List T) : Prop :=
  RedStar G.rmStep [.nt G.start] (w.map GSym.tm)

/-- Unrestricted language `L(G)`. -/
def PSCG.langFree {N T : Type} (G : PSCG N T) (w : List T) : Prop :=
  RedStar G.freeStep [.nt G.start] (w.map GSym.tm)

/-- Finite list of all nonterminals appearing in `G.start` or any rule of `G` (always nonempty). -/
def PSCG.usedNTs {N T : Type} [DecidableEq N] (G : PSCG N T) : List N :=
  dedup (G.start :: G.rules.flatMap (fun r => r.lhs ++ r.rhs.flatMap collectNTs))

/-- Finite list of all terminals appearing in any rule of `G`. -/
def PSCG.usedTerms {N T : Type} [DecidableEq T] (G : PSCG N T) : List T :=
  dedup (G.rules.flatMap (fun r => r.rhs.flatMap collectTerms))

/-- `G.start` belongs to `G.usedNTs`. -/
theorem PSCG.start_mem_usedNTs {N T : Type} [DecidableEq N] (G : PSCG N T) :
    MemL G.start G.usedNTs :=
  mem_dedup.mpr (List.mem_cons_self ..)

/-- Any symbol in a word derived from `[nt G.start]` under `mode` lies in `G.usedNTs`/`G.usedTerms`. -/
theorem PSCG.mem_used_of_derives {N T : Type} [DecidableEq N] [DecidableEq T]
    {mode : MatchMode} {G : PSCG N T} {w : List (GSym N T)}
    (hd : RedStar (PSCG.Step mode G) [.nt G.start] w) :
    forall s, MemL s w -> match s with | .nt a => MemL a G.usedNTs | .tm a => MemL a G.usedTerms := by
  induction hd with
  | refl =>
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact G.start_mem_usedNTs
  | tail _ hstep ih =>
    intro s hs
    exact match hstep with
    | Exists.intro r (And.intro hr (And.intro hlreq (Exists.intro gaps (And.intro hglen
        (And.intro hu (And.intro hv _)))))) => by
      subst hu hv
      have hind : forall (gs ms1 ms2 : List (List (GSym N T))),
          gs.length = ms1.length + 1 -> gs.length = ms2.length + 1 ->
          (forall m, MemL m ms2 -> forall t, MemL t m ->
            match t with | .nt a => MemL a G.usedNTs | .tm a => MemL a G.usedTerms) ->
          (forall t, MemL t (interleave gs ms1) ->
            match t with | .nt a => MemL a G.usedNTs | .tm a => MemL a G.usedTerms) ->
          forall t, MemL t (interleave gs ms2) ->
            match t with | .nt a => MemL a G.usedNTs | .tm a => MemL a G.usedTerms := by
        intro gs
        induction gs with
        | nil => intro ms1 _ h1 _ _ _ _; cases h1
        | cons g gs' ihg =>
          intro ms1 ms2 h1 h2 hm2 hprev t ht
          cases gs' with
          | nil =>
            cases ms1 with
            | cons _ _ => simp only [List.length_cons] at h1; cases h1
            | nil =>
              cases ms2 with
              | cons _ _ => simp only [List.length_cons] at h2; cases h2
              | nil => exact hprev t ht
          | cons g2 gs2 =>
            cases ms1 with
            | nil => simp only [List.length_cons] at h1; cases h1
            | cons m1 ms1' =>
              cases ms2 with
              | nil => simp only [List.length_cons] at h2; cases h2
              | cons m2 ms2' =>
                simp only [interleave, List.mem_append] at ht
                cases ht with
                | inl hgm =>
                  cases hgm with
                  | inl hg =>
                    exact hprev t (by simp only [interleave, List.mem_append]; exact Or.inl (Or.inl hg))
                  | inr hm => exact hm2 m2 (List.mem_cons_self ..) t hm
                | inr htl =>
                  exact ihg ms1' ms2' (Nat.succ.inj h1) (Nat.succ.inj h2)
                    (fun m hm => hm2 m (List.mem_cons_of_mem m2 hm))
                    (fun t' ht' => hprev t' (by simp only [interleave, List.mem_append]; exact Or.inr ht'))
                    t htl
      have hm2 : forall m, MemL m r.rhs -> forall t, MemL t m ->
          match t with | .nt a => MemL a G.usedNTs | .tm a => MemL a G.usedTerms := by
        intro m hm t ht
        cases t with
        | nt a =>
          exact mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr
            (Exists.intro r (And.intro hr (List.mem_append_right _ (mem_flatMap_iff.mpr
              (Exists.intro m (And.intro hm (mem_collectNTs_iff.mpr ht)))))))))
        | tm a =>
          exact mem_dedup.mpr (mem_flatMap_iff.mpr
            (Exists.intro r (And.intro hr (mem_flatMap_iff.mpr
              (Exists.intro m (And.intro hm (mem_collectTerms_iff.mpr ht)))))))
      exact hind gaps (r.lhs.map (fun A => [GSym.nt A])) r.rhs
        (by simpa only [List.length_map] using hglen) (by rw [<- hlreq]; exact hglen) hm2 ih s hs

/-- Leftmost step constructor for a `1`-tuple production `(A) -> (x)`. -/
theorem PSCRule.applies_lm_1 {N T : Type} {A : N} {x u1 u2 : List (GSym N T)}
    (h1 : NotMemL (GSym.nt A) u1) :
    PSCRule.Applies .leftmost { lhs := [A], rhs := [x] }
      (u1 ++ [.nt A] ++ u2) (u1 ++ x ++ u2) := by
  refine And.intro rfl (Exists.intro [u1, u2] (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (fun h => by cases h))))))
  intro _ i hl _
  cases i with
  | zero => exact h1
  | succ k => simp only [List.length_singleton] at hl; cases hl with | step hm => cases hm

/-- Leftmost step constructor for a `2`-tuple production `(A1, A2) -> (x1, x2)`. -/
theorem PSCRule.applies_lm_2 {N T : Type} {A1 A2 : N} {x1 x2 u1 u2 u3 : List (GSym N T)}
    (h1 : NotMemL (GSym.nt A1) u1) (h2 : NotMemL (GSym.nt A2) u2) :
    PSCRule.Applies .leftmost { lhs := [A1, A2], rhs := [x1, x2] }
      (u1 ++ [.nt A1] ++ u2 ++ [.nt A2] ++ u3)
      (u1 ++ x1 ++ u2 ++ x2 ++ u3) := by
  refine And.intro rfl (Exists.intro [u1, u2, u3] (And.intro rfl (And.intro ?_ (And.intro ?_
    (And.intro ?_ (fun h => by cases h))))))
  . simp only [List.map_cons, List.map_nil, interleave, List.append_assoc]
  . simp only [interleave, List.append_assoc]
  . intro _ i hl _
    cases i with
    | zero => exact h1
    | succ k =>
      cases k with
      | zero => exact h2
      | succ _ =>
        simp only [List.length_cons, List.length_nil] at hl
        exact absurd hl (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-- Leftmost step constructor for a `3`-tuple production `(A1, A2, A3) -> (x1, x2, x3)`. -/
theorem PSCRule.applies_lm_3 {N T : Type} {A1 A2 A3 : N}
    {x1 x2 x3 u1 u2 u3 u4 : List (GSym N T)}
    (h1 : NotMemL (GSym.nt A1) u1) (h2 : NotMemL (GSym.nt A2) u2) (h3 : NotMemL (GSym.nt A3) u3) :
    PSCRule.Applies .leftmost { lhs := [A1, A2, A3], rhs := [x1, x2, x3] }
      (u1 ++ [.nt A1] ++ u2 ++ [.nt A2] ++ u3 ++ [.nt A3] ++ u4)
      (u1 ++ x1 ++ u2 ++ x2 ++ u3 ++ x3 ++ u4) := by
  refine And.intro rfl (Exists.intro [u1, u2, u3, u4] (And.intro rfl (And.intro ?_ (And.intro ?_
    (And.intro ?_ (fun h => by cases h))))))
  . simp only [List.map_cons, List.map_nil, interleave, List.append_assoc]
  . simp only [interleave, List.append_assoc]
  . intro _ i hl _
    cases i with
    | zero => exact h1
    | succ k =>
      cases k with
      | zero => exact h2
      | succ k2 =>
        cases k2 with
        | zero => exact h3
        | succ _ =>
          simp only [List.length_cons, List.length_nil] at hl
          exact absurd hl (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))

/-- Leftmost step constructor for a `4`-tuple production `(A1, A2, A3, A4) -> (x1, x2, x3, x4)`. -/
theorem PSCRule.applies_lm_4 {N T : Type} {A1 A2 A3 A4 : N}
    {x1 x2 x3 x4 u1 u2 u3 u4 u5 : List (GSym N T)}
    (h1 : NotMemL (GSym.nt A1) u1) (h2 : NotMemL (GSym.nt A2) u2)
    (h3 : NotMemL (GSym.nt A3) u3) (h4 : NotMemL (GSym.nt A4) u4) :
    PSCRule.Applies .leftmost { lhs := [A1, A2, A3, A4], rhs := [x1, x2, x3, x4] }
      (u1 ++ [.nt A1] ++ u2 ++ [.nt A2] ++ u3 ++ [.nt A3] ++ u4 ++ [.nt A4] ++ u5)
      (u1 ++ x1 ++ u2 ++ x2 ++ u3 ++ x3 ++ u4 ++ x4 ++ u5) := by
  refine And.intro rfl (Exists.intro [u1, u2, u3, u4, u5] (And.intro rfl (And.intro ?_ (And.intro ?_
    (And.intro ?_ (fun h => by cases h))))))
  . simp only [List.map_cons, List.map_nil, interleave, List.append_assoc]
  . simp only [interleave, List.append_assoc]
  . intro _ i hl _
    cases i with
    | zero => exact h1
    | succ k =>
      cases k with
      | zero => exact h2
      | succ k2 =>
        cases k2 with
        | zero => exact h3
        | succ k3 =>
          cases k3 with
          | zero => exact h4
          | succ _ =>
            simp only [List.length_cons, List.length_nil] at hl
            exact absurd hl (Nat.not_lt_of_ge
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))))

/-- Inductive decomposition of leftmost scattered-context matching for arbitrary tuple arity. -/
inductive MatchTailLM {N T : Type} :
    List N -> List (List (GSym N T)) -> List (GSym N T) -> List (GSym N T) -> Prop where
  | nil (u_end : List (GSym N T)) : MatchTailLM [] [] u_end u_end
  | cons {A : N} {As : List N} {x : List (GSym N T)} {xs : List (List (GSym N T))}
      {gap restU restV : List (GSym N T)} :
      NotMemL (GSym.nt A) gap ->
      MatchTailLM As xs restU restV ->
      MatchTailLM (A :: As) (x :: xs) (gap ++ [.nt A] ++ restU) (gap ++ x ++ restV)

/-- Converts `MatchTailLM` to `PSCRule.Applies .leftmost`. -/
theorem matchTailLM_to_applies {N T : Type} {lhs : List N} {rhs : List (List (GSym N T))}
    {u v : List (GSym N T)} (hm : MatchTailLM lhs rhs u v) :
    PSCRule.Applies .leftmost { lhs := lhs, rhs := rhs } u v := by
  induction hm with
  | nil u_end =>
    exact And.intro rfl (Exists.intro [u_end] (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro (fun _ _ hl _ => by simp only [List.length_nil] at hl; cases hl) (fun h => by cases h))))))
  | @cons A As x xs gap restU restV hA _ ih =>
    exact match ih with
    | And.intro heq (Exists.intro gs (And.intro hglen (And.intro hu (And.intro hv (And.intro hlm _))))) => by
      subst hu hv
      refine And.intro (congrArg Nat.succ heq) (Exists.intro (gap :: gs) (And.intro (congrArg Nat.succ hglen)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun h => by cases h))))))
      . simp only [List.map_cons, interleave, List.append_assoc]
      . simp only [interleave, List.append_assoc]
      . intro _ i hl hg
        cases i with
        | zero => exact hA
        | succ k => exact hlm rfl k (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hg)

/-- Converts `PSCRule.Applies .leftmost` into `MatchTailLM` and vice versa. -/
theorem applies_lm_iff_matchTailLM {N T : Type} {r : PSCRule N T} {u v : List (GSym N T)} :
    r.Applies .leftmost u v <-> MatchTailLM r.lhs r.rhs u v := by
  constructor
  . intro h
    exact match h with
    | And.intro heq (Exists.intro gaps (And.intro hlen (And.intro hu (And.intro hv (And.intro hlm _))))) => by
      subst hu hv
      have hgaps : forall (lhs : List N) (rhs : List (List (GSym N T))) (gs : List (List (GSym N T))),
          gs.length = lhs.length + 1 -> lhs.length = rhs.length ->
          (forall (i : Nat) (hl : i < lhs.length) (hg : i < gs.length), NotMemL (GSym.nt lhs[i]) gs[i]) ->
          MatchTailLM lhs rhs (interleave gs (lhs.map (fun A => [GSym.nt A]))) (interleave gs rhs) := by
        intro lhs
        induction lhs with
        | nil =>
          intro rhs gs hglen hlreq _
          cases rhs with
          | nil =>
            cases gs with
            | nil => cases hglen
            | cons g gs' =>
              cases gs' with
              | nil => exact MatchTailLM.nil g
              | cons _ _ => simp only [List.length_cons] at hglen; cases hglen
          | cons _ _ => simp only [List.length_nil, List.length_cons] at hlreq; cases hlreq
        | cons A As ih =>
          intro rhs gs hglen hlreq hc
          cases rhs with
          | nil => simp only [List.length_cons, List.length_nil] at hlreq; cases hlreq
          | cons x xs =>
            cases gs with
            | nil => simp only [List.length_nil, List.length_cons] at hglen; cases hglen
            | cons g gs' =>
              have hA : NotMemL (GSym.nt A) g := hc 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have hglen' : gs'.length = As.length + 1 := Nat.succ.inj hglen
              have hlreq' : As.length = xs.length := Nat.succ.inj hlreq
              have hc' : forall (i : Nat) (hl : i < As.length) (hg : i < gs'.length),
                  NotMemL (GSym.nt As[i]) gs'[i] := fun i hl hg =>
                hc (i + 1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hg)
              simpa only [List.map_cons, interleave, List.append_assoc] using
                MatchTailLM.cons hA (ih xs gs' hglen' hlreq' hc')
      exact hgaps r.lhs r.rhs gaps hlen heq (hlm rfl)
  . intro hm
    cases r with | mk rlhs rrhs =>
    exact matchTailLM_to_applies hm

/-- Helper bound for reverse indexing: if `i < n`, then `n - 1 - i < n`. -/
theorem rev_idx_lt (i n : Nat) (h : i < n) : n - 1 - i < n := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) h
  have h2 : n - 1 < n := Nat.sub_lt hpos (Nat.zero_lt_succ 0)
  exact Nat.lt_of_le_of_lt (Nat.sub_le (n - 1) i) h2

/-- Helper step identity for reverse indexing: if `i < n`, then `n - 1 - i + 1 = n - i`. -/
theorem rev_idx_step (i n : Nat) (h : i < n) : n - 1 - i + 1 = n - i := by
  rw [Nat.sub_right_comm n 1 i]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt h))

/-- Reverses a scattered context rule: reverses `lhs`, `rhs` order, and each word in `rhs`. -/
def PSCRule.reverse {N T : Type} (r : PSCRule N T) : PSCRule N T where
  lhs := r.lhs.reverse
  rhs := (r.rhs.map List.reverse).reverse

/-- Reversing a scattered context grammar reverses all rules while preserving `start`. -/
def revPSCG {N T : Type} (G : PSCG N T) : PSCG N T where
  start := G.start
  rules := G.rules.map PSCRule.reverse

/-- Reversing a propagating scattered context grammar preserves `IsPropagating`. -/
theorem revPSCG_isPropagating {N T : Type} {G : PSCG N T} (hp : G.IsPropagating) :
    (revPSCG G).IsPropagating := by
  intro r hr
  exact match List.mem_map.mp hr with
  | Exists.intro r0 (And.intro hr0 heq) => by
    subst heq
    exact match hp r0 hr0 with
    | And.intro hne (And.intro hlen hprop) =>
      And.intro (fun hnil => hne (by
        have h2 := congrArg List.reverse hnil
        unfold PSCRule.reverse at h2
        simpa only [List.reverse_reverse, List.reverse_nil] using h2))
        (And.intro (by simp only [PSCRule.reverse, List.length_reverse, List.length_map, hlen])
          (fun x hx => by
            unfold PSCRule.reverse at hx
            dsimp only at hx
            change Membership.mem (List.map List.reverse r0.rhs).reverse x at hx
            rw [List.mem_reverse] at hx
            exact match List.mem_map.mp hx with
            | Exists.intro y (And.intro hy heqy) => fun hynil => hprop y hy (by
              rw [<- heqy] at hynil
              have h2 := congrArg List.reverse hynil
              simpa only [List.reverse_reverse, List.reverse_nil] using h2)))

/-- Reversing a rule equates leftmost application on `(u, v)` with rightmost on `(u.reverse, v.reverse)`. -/
theorem PSCRule.reverse_applies_rm_iff_lm {N T : Type} (r : PSCRule N T)
    {u v : List (GSym N T)} :
    r.reverse.Applies .rightmost u.reverse v.reverse <-> r.Applies .leftmost u v := by
  constructor
  . intro h
    exact match h with
    | And.intro hrlen (Exists.intro rgs (And.intro hrgl (And.intro hru (And.intro hrv (And.intro _ hrm))))) => by
      have hlen : r.lhs.length = r.rhs.length := by
        simpa only [PSCRule.reverse, List.length_reverse, List.length_map] using hrlen
      let gs := (rgs.map List.reverse).reverse
      refine And.intro hlen (Exists.intro gs (And.intro
        (by simp only [gs, List.length_reverse, List.length_map, hrgl, PSCRule.reverse, List.length_reverse])
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun h => by cases h))))))
      . have hu' := congrArg List.reverse hru
        have hm1 : (r.lhs.map (fun A : N => ([GSym.nt A] : List (GSym N T)))) =
            (((r.reverse.lhs).map (fun A : N => ([GSym.nt A] : List (GSym N T)))).map List.reverse).reverse := by
          simp only [PSCRule.reverse, List.map_reverse, List.reverse_reverse, List.map_map]
          rfl
        rw [List.reverse_reverse] at hu'
        rw [hu', interleave_reverse rgs _ (by simpa only [List.length_map, PSCRule.reverse] using hrgl), hm1]
      . have hv' := congrArg List.reverse hrv
        rw [List.reverse_reverse] at hv'
        have hrr : r.rhs = (r.reverse.rhs.map List.reverse).reverse := by
          simp only [PSCRule.reverse, List.map_reverse, List.reverse_reverse, List.map_map]
          exact (list_map_eq_self (fun x _ => List.reverse_reverse x)).symm
        rw [hv', interleave_reverse rgs _ (by
          rw [hrgl]; simp only [PSCRule.reverse, List.length_reverse, List.length_map, hlen]), hrr]
      . intro _ i hl hg
        have hj_lt : r.lhs.length - 1 - i < r.reverse.lhs.length := by
          simp only [PSCRule.reverse, List.length_reverse]
          exact rev_idx_lt i r.lhs.length hl
        have hg_lt : (r.lhs.length - 1 - i) + 1 < rgs.length := by
          rw [hrgl]; simp only [PSCRule.reverse, List.length_reverse]
          exact Nat.succ_lt_succ (rev_idx_lt i r.lhs.length hl)
        have hnot := hrm rfl (r.lhs.length - 1 - i) hj_lt hg_lt
        have hlhs_eq : r.lhs[i]'hl = r.reverse.lhs[r.lhs.length - 1 - i]'hj_lt := by
          unfold PSCRule.reverse
          dsimp only
          rw [List.getElem_reverse hj_lt]
          congr 1
          exact (Nat.sub_sub_self (Nat.le_pred_of_lt hl)).symm
        have hgs_eq : gs[i]'hg = (rgs[r.lhs.length - 1 - i + 1]'hg_lt).reverse := by
          simp only [gs]
          rw [List.getElem_reverse hg, List.getElem_map]
          congr 1
          have heq_idx : rgs.length - 1 - i = r.lhs.length - 1 - i + 1 := by
            rw [hrgl]; simp only [PSCRule.reverse, List.length_reverse]
            rw [Nat.add_sub_cancel]
            exact (rev_idx_step i r.lhs.length hl).symm
          simp only [List.length_map, heq_idx]
        rw [hlhs_eq, hgs_eq]
        unfold NotMemL
        rw [List.mem_reverse]
        exact hnot
  . intro h
    exact match h with
    | And.intro hlen (Exists.intro gs (And.intro hgl (And.intro hu (And.intro hv (And.intro hlm _))))) => by
      let rgs := (gs.map List.reverse).reverse
      refine And.intro (by simp only [PSCRule.reverse, List.length_reverse, List.length_map, hlen])
        (Exists.intro rgs (And.intro (by simp only [rgs, List.length_reverse, List.length_map, PSCRule.reverse, hgl])
          (And.intro ?_ (And.intro ?_ (And.intro (fun h => by cases h) ?_)))))
      . have hmap : (r.reverse.lhs.map (fun A : N => ([GSym.nt A] : List (GSym N T)))) =
            ((r.lhs.map (fun A : N => ([GSym.nt A] : List (GSym N T)))).map List.reverse).reverse := by
          simp only [PSCRule.reverse, List.map_reverse, List.map_map]; rfl
        rw [hu, interleave_reverse gs _ (by simpa only [List.length_map] using hgl), hmap]
      . rw [hv, interleave_reverse gs r.rhs (by rw [<- hlen]; exact hgl)]; rfl
      . intro _ j hl hg
        have hj_lt : j < r.lhs.length := by simpa only [PSCRule.reverse, List.length_reverse] using hl
        have hidx_rev : r.lhs.length - 1 - j < r.lhs.length := rev_idx_lt j r.lhs.length hj_lt
        have hidx_g : r.lhs.length - 1 - j < gs.length :=
          Nat.lt_trans hidx_rev (by rw [hgl]; exact Nat.lt_succ_self _)
        have hnot := hlm rfl (r.lhs.length - 1 - j) hidx_rev hidx_g
        have hlhs_eq : r.reverse.lhs[j]'hl = r.lhs[r.lhs.length - 1 - j]'hidx_rev :=
          List.getElem_reverse hl
        have hgs_eq : rgs[j + 1]'hg = (gs[r.lhs.length - 1 - j]'hidx_g).reverse := by
          simp only [rgs]
          rw [List.getElem_reverse hg, List.getElem_map]
          congr 1
          have hk2 : gs.length - 1 - (j + 1) = r.lhs.length - 1 - j := by
            rw [hgl, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 j, <- Nat.sub_sub]
          simp only [List.length_map, hk2]
        rw [hlhs_eq, hgs_eq]
        unfold NotMemL
        rw [List.mem_reverse]
        exact hnot

/-- `revPSCG G` matches `rmStep` iff `G` matches `lmStep` on reversed strings. -/
theorem revPSCG_rmStep_iff_lmStep {N T : Type} {G : PSCG N T} {u v : List (GSym N T)} :
    (revPSCG G).rmStep u.reverse v.reverse <-> G.lmStep u v := by
  constructor
  . intro h
    exact match h with
    | Exists.intro r (And.intro hr happ) =>
      match List.mem_map.mp hr with
      | Exists.intro r0 (And.intro hr0 heq) =>
        Exists.intro r0 (And.intro hr0 (r0.reverse_applies_rm_iff_lm.mp (by rw [heq]; exact happ)))
  . intro h
    exact match h with
    | Exists.intro r0 (And.intro hr0 happ) =>
      Exists.intro r0.reverse (And.intro (List.mem_map.mpr (Exists.intro r0 (And.intro hr0 rfl)))
        (r0.reverse_applies_rm_iff_lm.mpr happ))

/-- `L(revPSCG G, rm) = revLang (L(G, lm))`. -/
theorem revPSCG_langRM {N T : Type} (G : PSCG N T) (w : List T) :
    (revPSCG G).langRM w <-> revLang G.langLM w := by
  unfold PSCG.langRM PSCG.langLM revLang
  constructor
  . intro h
    suffices forall a b, RedStar (revPSCG G).rmStep a b -> RedStar G.lmStep a.reverse b.reverse by
      have h1 := this _ _ h
      simpa only [revPSCG, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_reverse] using h1
    intro a b hab
    induction hab with
    | refl => exact RedStar.refl _
    | tail _ hs ih =>
      refine RedStar.tail ih (revPSCG_rmStep_iff_lmStep.mp ?_)
      simpa only [List.reverse_reverse] using hs
  . intro h
    suffices forall a b, RedStar G.lmStep a b -> RedStar (revPSCG G).rmStep a.reverse b.reverse by
      have h1 := this _ _ h
      simpa only [revPSCG, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_reverse,
        List.reverse_reverse] using h1
    intro a b hab
    induction hab with
    | refl => exact RedStar.refl _
    | tail _ hs ih => exact RedStar.tail ih (revPSCG_rmStep_iff_lmStep.mpr hs)

/-! ## Section 4: CSG-to-NCG Embedding and Terminal Isolation -/

/-- Every context-sensitive grammar is already a noncontracting grammar. -/
theorem csg_isNCG {N T : Type} {G : Grammar N T} (hcs : G.IsCSG) : G.IsNCG := by
  intro r hr
  exact match hcs r hr with
  | Exists.intro pre (Exists.intro A (Exists.intro suf (Exists.intro u
      (And.intro hne (And.intro hl hrhs))))) => by
    refine And.intro (Exists.intro A ?_) (And.intro ?_ ?_)
    . rw [hl]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
    . rw [hl]; simp only [List.length_append, List.length_singleton]
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.le_add_right 1 suf.length) (Nat.le_add_left (1 + suf.length) pre.length)
    . rw [hl, hrhs]
      simp only [List.length_append, List.length_singleton]
      have hpos : 1 <= u.length := by
        cases u with
        | nil => exact absurd rfl hne
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.add_le_add_right (Nat.add_le_add_left hpos _) _

/-- Nonterminals for terminal-isolated noncontracting grammars. -/
inductive IsoNT (N T : Type) : Type where
  | orig : N -> IsoNT N T
  | termNT : T -> IsoNT N T
  deriving DecidableEq, Repr

/-- Structured terminal-isolated noncontracting rule (`1 <= |lhs| <= |rhs|` on nonterminals, or `A -> a`). -/
inductive TIsoRule (N T : Type) : Type where
  | nonterm : List N -> List N -> TIsoRule N T
  | term : N -> T -> TIsoRule N T
  deriving DecidableEq, Repr

/-- Converts a `TIsoRule` to a standard `GRule`. -/
def TIsoRule.toGRule {N T : Type} : TIsoRule N T -> GRule N T
  | .nonterm u v => { lhs := u.map GSym.nt, rhs := v.map GSym.nt }
  | .term A a => { lhs := [.nt A], rhs := [.tm a] }

/-- Structured terminal-isolated noncontracting grammar. -/
structure TIsoGrammar (N T : Type) : Type where
  -- Start nonterminal.
  start : N
  -- Structured rules.
  rules : List (TIsoRule N T)

/-- Converts a `TIsoGrammar` to a standard `Grammar`. -/
def TIsoGrammar.toGrammar {N T : Type} (G : TIsoGrammar N T) : Grammar N T where
  start := G.start
  rules := G.rules.map TIsoRule.toGRule

/-- Noncontracting invariant for `TIsoRule`. -/
def TIsoRule.IsNC {N T : Type} : TIsoRule N T -> Prop
  | .nonterm u v => 1 <= u.length /\ u.length <= v.length
  | .term _ _ => True

/-- Noncontracting invariant for `TIsoGrammar`. -/
def TIsoGrammar.IsNC {N T : Type} (G : TIsoGrammar N T) : Prop :=
  forall r, MemL r G.rules -> r.IsNC

/-- Lifts a symbol `GSym N T` to an `IsoNT N T` nonterminal. -/
def liftIsoNT {N T : Type} : GSym N T -> IsoNT N T
  | .nt a => .orig a
  | .tm a => .termNT a

/-- Lifts a symbol `GSym N T` to `GSym (IsoNT N T) T`. -/
def liftIsoSym {N T : Type} (s : GSym N T) : GSym (IsoNT N T) T :=
  .nt (liftIsoNT s)

/-- Projects `GSym (IsoNT N T) T` back onto `GSym N T`. -/
def projIsoSym {N T : Type} : GSym (IsoNT N T) T -> GSym N T
  | .nt (.orig a) => .nt a
  | .nt (.termNT a) => .tm a
  | .tm a => .tm a

/-- `projIsoSym (liftIsoSym s) = s`. -/
theorem projIsoSym_liftIsoSym {N T : Type} (s : GSym N T) : projIsoSym (liftIsoSym s) = s := by
  cases s <;> rfl

/-- Stage A: converts any `Grammar` into a structured `TIsoGrammar`. -/
def ncgToTermIso {N T : Type} [DecidableEq T] (G : Grammar N T) : TIsoGrammar (IsoNT N T) T where
  start := .orig G.start
  rules :=
    G.rules.map (fun r => TIsoRule.nonterm (r.lhs.map liftIsoNT) (r.rhs.map liftIsoNT)) ++
    G.usedTerms.map (fun a => TIsoRule.term (.termNT a) a)

/-- If `G.IsNCG`, then `(ncgToTermIso G).IsNC`. -/
theorem ncgToTermIso_isNC {N T : Type} [DecidableEq T] {G : Grammar N T}
    (hnc : G.IsNCG) : (ncgToTermIso G).IsNC := by
  intro r hr
  simp only [ncgToTermIso, List.mem_append, List.mem_map] at hr
  cases hr with
  | inl h1 =>
    exact match h1 with
    | Exists.intro r0 (And.intro hr0 heq) => by
      subst heq
      exact match hnc r0 hr0 with
      | And.intro _ (And.intro hu1 hle) =>
        And.intro (by simpa only [List.length_map] using hu1)
          (by simpa only [List.length_map] using hle)
  | inr h2 =>
    exact match h2 with
    | Exists.intro _ (And.intro _ heq) => by subst heq; trivial

/-- Language equivalence `L((ncgToTermIso G).toGrammar) = L(G)`. -/
theorem ncgToTermIso_lang {N T : Type} [DecidableEq T] (G : Grammar N T) (w : List T) :
    (ncgToTermIso G).toGrammar.Lang w <-> G.Lang w := by
  constructor
  . intro h
    suffices forall u v, (ncgToTermIso G).toGrammar.Derives u v ->
        G.Derives (u.map projIsoSym) (v.map projIsoSym) by
      have h1 := this _ _ h
      have hmap : (w.map (GSym.tm : T -> GSym (IsoNT N T) T)).map projIsoSym = w.map GSym.tm := by
        simp only [List.map_map]; apply List.map_congr_left; intro a _; rfl
      unfold Grammar.Lang
      simpa only [TIsoGrammar.toGrammar, ncgToTermIso, List.map_cons, List.map_nil, projIsoSym, hmap] using h1
    intro u v huv
    induction huv with
    | refl => exact RedStar.refl _
    | tail _ hstep ih =>
      exact match hstep with
      | Exists.intro r (Exists.intro pre (Exists.intro suf (And.intro hr (And.intro hu hv)))) => by
        subst hu hv
        exact match List.mem_map.mp hr with
        | Exists.intro tr (And.intro htr heqtr) => by
          subst heqtr
          simp only [ncgToTermIso, List.mem_append, List.mem_map] at htr
          cases htr with
          | inl h1 =>
            exact match h1 with
            | Exists.intro r0 (And.intro hr0 heq) => by
              subst heq
              refine RedStar.tail ih (Exists.intro r0 (Exists.intro (pre.map projIsoSym)
                (Exists.intro (suf.map projIsoSym) (And.intro hr0 (And.intro ?_ ?_)))))
              . simp only [TIsoRule.toGRule, List.map_append, List.map_map]
                congr 1; congr 1
                have hf : Function.comp (@projIsoSym N T) (Function.comp GSym.nt (@liftIsoNT N T)) = id :=
                  funext (fun s => projIsoSym_liftIsoSym s)
                rw [hf, List.map_id]
              . simp only [TIsoRule.toGRule, List.map_append, List.map_map]
                congr 1; congr 1
                have hf : Function.comp (@projIsoSym N T) (Function.comp GSym.nt (@liftIsoNT N T)) = id :=
                  funext (fun s => projIsoSym_liftIsoSym s)
                rw [hf, List.map_id]
          | inr h2 =>
            exact match h2 with
            | Exists.intro a (And.intro _ heq) => by
              subst heq
              simpa only [TIsoRule.toGRule, List.map_append, List.map_cons, List.map_nil, projIsoSym] using ih
  . intro h
    have h1 : (ncgToTermIso G).toGrammar.Derives [.nt (.orig G.start)] ((w.map GSym.tm).map liftIsoSym) := by
      suffices forall u v, G.Derives u v ->
          (ncgToTermIso G).toGrammar.Derives (u.map liftIsoSym) (v.map liftIsoSym) from
        this _ _ h
      intro u v huv
      induction huv with
      | refl => exact RedStar.refl _
      | tail _ hstep ih =>
        exact match hstep with
        | Exists.intro r0 (Exists.intro pre (Exists.intro suf (And.intro hr0 (And.intro hu hv)))) => by
          subst hu hv
          refine RedStar.tail ih (Exists.intro (TIsoRule.nonterm (r0.lhs.map liftIsoNT)
            (r0.rhs.map liftIsoNT)).toGRule (Exists.intro (pre.map liftIsoSym)
            (Exists.intro (suf.map liftIsoSym) (And.intro ?_ (And.intro ?_ ?_)))))
          . exact List.mem_map.mpr (Exists.intro _ (And.intro
              (List.mem_append_left _ (List.mem_map.mpr (Exists.intro r0 (And.intro hr0 rfl)))) rfl))
          . simp only [TIsoRule.toGRule, List.map_append, List.map_map]; rfl
          . simp only [TIsoRule.toGRule, List.map_append, List.map_map]; rfl
    have hsub : forall a, MemL a w -> MemL a G.usedTerms := fun a ha =>
      G.mem_usedTerms_of_derives h a (List.mem_map.mpr (Exists.intro a (And.intro ha rfl)))
    have h2 : (ncgToTermIso G).toGrammar.Derives ((w.map GSym.tm).map liftIsoSym) (w.map GSym.tm) := by
      clear h h1
      induction w with
      | nil => exact RedStar.refl _
      | cons a ws ih =>
        have ha : MemL a G.usedTerms := hsub a (List.mem_cons_self ..)
        have hws : forall b, MemL b ws -> MemL b G.usedTerms :=
          fun b hb => hsub b (List.mem_cons_of_mem a hb)
        have hstep : (ncgToTermIso G).toGrammar.Step
            ([.nt (.termNT a)] ++ (ws.map GSym.tm).map liftIsoSym)
            ([.tm a] ++ (ws.map GSym.tm).map liftIsoSym) :=
          Exists.intro (TIsoRule.term (.termNT a) a).toGRule (Exists.intro [] (Exists.intro _
            (And.intro (List.mem_map.mpr (Exists.intro _ (And.intro
              (List.mem_append_right _ (List.mem_map.mpr (Exists.intro a (And.intro ha rfl)))) rfl)))
              (And.intro rfl rfl))))
        have htail : (ncgToTermIso G).toGrammar.Derives
            ([.tm a] ++ (ws.map GSym.tm).map liftIsoSym) ([.tm a] ++ ws.map GSym.tm) := by
          simpa only [List.append_nil] using Grammar.Derives.frame [.tm a] [] (ih hws)
        exact RedStar.head hstep htail
    exact RedStar.trans h1 h2

