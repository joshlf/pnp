/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MasopustT08GrammarsAndKurodaCore

/-! # Kuroda Normal Form Completion and CSG Equivalence (Lemma 1)
Completes the inline proof of **Lemma 1** (`CSG <-> NCG <-> KNF`, zero external dependencies) from
Stage A (`TIsoGrammar`) via Stage B binarization (`binChainL2U`, `b2PairRules`, `termIsoToL2U`), Stage C
constructive unit elimination (`unitReachList`, `len2UnitToKNF`, `knf_singleton_mem_iff`,
`knf_len2_step_iff`), and the 4-rule context-sensitive gadget (`knfToCSG`, `decCWin`) to `ncgToKNF`. -/

set_option autoImplicit false

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Stage B - Binarization and Decomposition (`TIsoGrammar -> L2UGrammar`) -/

/-- Chain nonterminals for Stage B: original `N` plus suffix nonterminals `binY xs`. -/
inductive BinNT (N : Type) : Type where | orig : N -> BinNT N | binY : List N -> BinNT N deriving DecidableEq, Repr

/-- Structured rule after Stage B: `A -> a`, `A -> B`, `A -> BC`, or `AB -> CD`. -/
inductive L2URule (N T : Type) : Type where
  | term : N -> T -> L2URule N T | unit : N -> N -> L2URule N T
  | split : N -> N -> N -> L2URule N T | pair : N -> N -> N -> N -> L2URule N T
  deriving DecidableEq, Repr

/-- Converts an `L2URule` to a standard `GRule`. -/
def L2URule.toGRule {N T : Type} : L2URule N T -> GRule N T
  | .term A a => { lhs := [.nt A], rhs := [.tm a] }
  | .unit A B => { lhs := [.nt A], rhs := [.nt B] }
  | .split A B C => { lhs := [.nt A], rhs := [.nt B, .nt C] }
  | .pair A B C D => { lhs := [.nt A, .nt B], rhs := [.nt C, .nt D] }

/-- Structured Stage B grammar (Kuroda rules plus optional unit rules). -/
structure L2UGrammar (N T : Type) : Type where
  -- Start nonterminal.
  start : N
  -- Structured Stage B rules.
  rules : List (L2URule N T)

/-- Converts an `L2UGrammar` to a standard `Grammar`. -/
def L2UGrammar.toGrammar {N T : Type} (G : L2UGrammar N T) : Grammar N T where
  start := G.start; rules := G.rules.map L2URule.toGRule

/-- Unpacks a `Grammar.Step` with rule, prefix, and suffix. -/
theorem step_cases {N T : Type} {G : Grammar N T} {u v : List (GSym N T)} {P : Prop} (h : G.Step u v)
    (k : forall r pre suf, MemL r G.rules -> u = pre ++ r.lhs ++ suf -> v = pre ++ r.rhs ++ suf -> P) : P :=
  match h with | Exists.intro r (Exists.intro pre (Exists.intro suf h3)) => k r pre suf h3.1 h3.2.1 h3.2.2

/-- Eliminates existential membership in `List.map`. -/
theorem mem_map_elim {alpha beta : Type} {f : alpha -> beta} {b : beta} {xs : List alpha} {P : Prop}
    (h : MemL b (xs.map f)) (k : forall a, MemL a xs -> f a = b -> P) : P :=
  match List.mem_map.mp h with | Exists.intro a ha => k a ha.1 ha.2

/-- Eliminates existential membership in `List.flatMap`. -/
theorem mem_flatMap_elim {alpha beta : Type} {f : alpha -> List beta} {b : beta} {xs : List alpha} {P : Prop}
    (h : MemL b (xs.flatMap f)) (k : forall a, MemL a xs -> MemL b (f a) -> P) : P :=
  match mem_flatMap_iff.mp h with | Exists.intro a ha => k a ha.1 ha.2

/-- Step helper from a rule in an `L2UGrammar`. -/
theorem l2u_step_of {N T : Type} {G : L2UGrammar N T} (r : L2URule N T) (pre suf : List (GSym N T))
    (hm : MemL r G.rules) : G.toGrammar.Step (pre ++ r.toGRule.lhs ++ suf) (pre ++ r.toGRule.rhs ++ suf) :=
  Exists.intro r.toGRule (Exists.intro pre (Exists.intro suf
    (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hm rfl))) (And.intro rfl rfl))))

/-- Step helper from a rule in a `TIsoGrammar`. -/
theorem tiso_step_of {N T : Type} {G : TIsoGrammar N T} (r : TIsoRule N T) (pre suf : List (GSym N T))
    (hm : MemL r G.rules) : G.toGrammar.Step (pre ++ r.toGRule.lhs ++ suf) (pre ++ r.toGRule.rhs ++ suf) :=
  Exists.intro r.toGRule (Exists.intro pre (Exists.intro suf
    (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hm rfl))) (And.intro rfl rfl))))

/-- Step helper from a rule in a `KNFGrammar`. -/
theorem knf_step_of {N T : Type} {G : KNFGrammar N T} (r : KRule N T) (pre suf : List (GSym N T))
    (hm : MemL r G.rules) : G.toGrammar.Step (pre ++ r.toGRule.lhs ++ suf) (pre ++ r.toGRule.rhs ++ suf) :=
  Exists.intro r.toGRule (Exists.intro pre (Exists.intro suf
    (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hm rfl))) (And.intro rfl rfl))))

/-- Eliminates `(if P then some x else none) = some y`. -/
theorem ite_some_eq {alpha : Type} {P : Prop} [Decidable P] {x y : alpha}
    (h : (if P then some x else none) = some y) : P /\ x = y := by
  cases (inferInstance : Decidable P) with
  | isTrue hp => rw [ite_eq_left hp] at h; exact And.intro hp (Option.some.inj h)
  | isFalse hp => rw [ite_eq_right hp] at h; cases h

/-- Eliminates `MemL a (if P then xs else [])`. -/
theorem ite_mem_iff {alpha : Type} {P : Prop} [Decidable P] {a : alpha} {xs : List alpha}
    (h : MemL a (if P then xs else [])) : P /\ MemL a xs := by
  cases (inferInstance : Decidable P) with
  | isTrue hp => rw [ite_eq_left hp] at h; exact And.intro hp h
  | isFalse hp => rw [ite_eq_right hp] at h; cases h

/-- Sweep direction for Stage B decomposition of `m >= 3` length-preserving rules. -/
inductive B2Phase : Type where | fwd | bwd deriving DecidableEq, Repr

/-- Nonterminals for Stage B: `BinNT N` plus forward and backward sweep states. -/
inductive B2NT (N : Type) : Type where
  | orig : N -> B2NT N | fwdP : Prod (List N) (List N) -> Nat -> B2NT N
  | sweepQ : B2Phase -> Prod (List N) (List N) -> Nat -> B2NT N
  deriving DecidableEq, Repr

/-- Total `List` indexing with default `d`. -/
def nthOr {alpha : Type} (d : alpha) (xs : List alpha) (i : Nat) : alpha :=
  match xs[i]? with | some x => x | none => d

/-- `take (k + 1) xs` decomposes into `take k xs ++ [nthOr d xs k]` when `k < xs.length`. -/
theorem list_take_succ_nthOr {alpha : Type} (d : alpha) :
    forall (xs : List alpha) (k : Nat), k < xs.length -> xs.take (k + 1) = xs.take k ++ [nthOr d xs k]
  | [], _, h => by cases h | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, h => by
    have ih := list_take_succ_nthOr d xs k (Nat.lt_of_succ_lt_succ h)
    simp only [List.take_succ_cons, ih, List.cons_append]; rfl

/-- When `k < xs.length`, `xs.drop k = nthOr d xs k :: xs.drop (k + 1)`. -/
theorem list_drop_succ_cons {alpha : Type} (d : alpha) (xs : List alpha) (k : Nat)
    (h : k < xs.length) : xs.drop k = nthOr d xs k :: xs.drop (k + 1) := by
  have heq : xs.take k ++ xs.drop k = xs.take k ++ (nthOr d xs k :: xs.drop (k + 1)) := by
    rw [List.take_append_drop, <- List.singleton_append, <- List.append_assoc,
      <- list_take_succ_nthOr d xs k h, List.take_append_drop]
  exact list_append_cancel_left (xs.take k) _ _ heq

/-- When `k + 1 = xs.length`, `xs.drop k = [nthOr d xs k]`. -/
theorem list_drop_eq_singleton_nthOr {alpha : Type} (d : alpha) (xs : List alpha) (k : Nat)
    (h : k + 1 = xs.length) : xs.drop k = [nthOr d xs k] := by
  rw [list_drop_succ_cons d xs k (by rw [<- h]; exact Nat.lt_succ_self k),
    List.drop_eq_nil_of_le (by rw [h]; exact Nat.le_refl _)]

/-- A length-2 list equals `[nthOr d xs 0, nthOr d xs 1]`. -/
theorem pair_eq_of_len2 {alpha : Type} (d : alpha) :
    forall (xs : List alpha), xs.length = 2 -> [nthOr d xs 0, nthOr d xs 1] = xs
  | [_, _], _ => rfl | [], h => by cases h | [_], h => by cases h | _ :: _ :: _ :: _, h => by cases h

/-- Clean `Nat` decomposition for `3 <= m`. -/
theorem nat_ge3_decomp {m : Nat} (h : 3 <= m) :
    Exists fun k => m = k + 3 /\ m - 3 = k /\ m - 2 = k + 1 /\ m - 1 = k + 2 := by
  have hk := Nat.sub_add_cancel h
  refine Exists.intro (m - 3) (And.intro hk.symm (And.intro rfl (And.intro ?_ ?_))) <;> (rw [<- hk]; rfl)

/-- Symbol-level homomorphism decoding `GSym (BinNT N) T` back into `List (GSym N T)`. -/
def decBinSym {N T : Type} : GSym (BinNT N) T -> List (GSym N T)
  | .nt (.orig a) => [.nt a] | .nt (.binY xs) => xs.map GSym.nt | .tm a => [.tm a]

/-- Decoding `u.map (GSym.nt . BinNT.orig)` yields `u.map GSym.nt`. -/
theorem flatMap_decBinSym_orig {N T : Type} : forall (u : List N),
    ((u.map BinNT.orig).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = u.map GSym.nt
  | [] => rfl | x :: xs => by
    simp only [List.map_cons, List.flatMap_cons, decBinSym, List.cons_append, List.nil_append]
    exact congrArg (List.cons (.nt x)) (flatMap_decBinSym_orig xs)

/-- Chain of `1 -> 2` / `1 -> 1` rules expanding `orig A` into `xs.map (.orig . BinNT.orig)`. -/
def binChainL2U {N T : Type} : BinNT N -> List N -> List (L2URule (B2NT (BinNT N)) T)
  | _, [] => [] | A, [B] => [.unit (.orig A) (.orig (.orig B))]
  | A, [B, C] => [.split (.orig A) (.orig (.orig B)) (.orig (.orig C))]
  | A, B :: C :: D :: rest =>
    .split (.orig A) (.orig (.orig B)) (.orig (.binY (C :: D :: rest))) ::
      binChainL2U (.binY (C :: D :: rest)) (C :: D :: rest)

/-- Opening pair rule for Stage B sweep decomposition. -/
def b2Step0 {M T : Type} (d : M) (u v : List M) : L2URule (B2NT M) T :=
  .pair (.orig (nthOr d u 0)) (.orig (nthOr d u 1)) (.fwdP (u, v) 0) (.sweepQ .fwd (u, v) 1)

/-- Forward sweep rule at offset `k0` for Stage B decomposition. -/
def b2Fwd {M T : Type} (d : M) (u v : List M) (k0 : Nat) : L2URule (B2NT M) T :=
  .pair (.sweepQ .fwd (u, v) (k0 + 1)) (.orig (nthOr d u (k0 + 2)))
    (.fwdP (u, v) (k0 + 1)) (.sweepQ .fwd (u, v) (k0 + 2))

/-- Turnaround rule at right end of `u -> v` for Stage B decomposition. -/
def b2Turn {M T : Type} (d : M) (u v : List M) : L2URule (B2NT M) T :=
  .pair (.sweepQ .fwd (u, v) (u.length - 2)) (.orig (nthOr d u (u.length - 1)))
    (.sweepQ .bwd (u, v) (u.length - 2)) (.orig (nthOr d v (u.length - 1)))

/-- Backward sweep rule at offset `k0` for Stage B decomposition. -/
def b2Bwd {M T : Type} (d : M) (u v : List M) (k0 : Nat) : L2URule (B2NT M) T :=
  .pair (.fwdP (u, v) (k0 + 1)) (.sweepQ .bwd (u, v) (k0 + 2))
    (.sweepQ .bwd (u, v) (k0 + 1)) (.orig (nthOr d v (k0 + 2)))

/-- Closing pair rule at left end of Stage B sweep decomposition. -/
def b2Fin {M T : Type} (d : M) (u v : List M) : L2URule (B2NT M) T :=
  .pair (.fwdP (u, v) 0) (.sweepQ .bwd (u, v) 1) (.orig (nthOr d v 0)) (.orig (nthOr d v 1))

/-- Decomposes a length-preserving `u -> v` (`|u| = |v| >= 2`) into `L2URule.pair`s. -/
def b2PairRules {M T : Type} (d : M) (u v : List M) : List (L2URule (B2NT M) T) := if u.length <= 2 then
    [.pair (.orig (nthOr d u 0)) (.orig (nthOr d u 1)) (.orig (nthOr d v 0)) (.orig (nthOr d v 1))] else
    b2Step0 d u v :: (List.range (u.length - 3)).map (b2Fwd d u v) ++ [b2Turn d u v] ++
      (List.range (u.length - 3)).map (b2Bwd d u v) ++ [b2Fin d u v]

/-- Stage B conversion of one `TIsoRule` into `L2URule`s over `B2NT (BinNT N)`. -/
def l2uRulesFor {N T : Type} (d : BinNT N) : TIsoRule N T -> List (L2URule (B2NT (BinNT N)) T)
  | .term A a => [.term (.orig (.orig A)) a]
  | .nonterm [A] [B] => [.unit (.orig (.orig A)) (.orig (.orig B))]
  | .nonterm [A] [B, C] => [.split (.orig (.orig A)) (.orig (.orig B)) (.orig (.orig C))]
  | .nonterm [A] (B :: C :: D :: rest) => binChainL2U (.orig A) (B :: C :: D :: rest)
  | .nonterm [A] [] => [.unit (.orig (.orig A)) (.orig (.orig A))]
  | .nonterm u v => if u.length == v.length then b2PairRules d (u.map BinNT.orig) (v.map BinNT.orig) else
      let plen := u.length - 1; let tail := v.drop plen
      b2PairRules d (u.map BinNT.orig) ((v.take plen).map BinNT.orig ++ [.binY tail]) ++ binChainL2U (.binY tail) tail

/-- Stage B: converts a `TIsoGrammar` directly into an `L2UGrammar`. -/
def termIsoToL2U {N T : Type} (G : TIsoGrammar N T) : L2UGrammar (B2NT (BinNT N)) T where
  start := .orig (.orig G.start); rules := G.rules.flatMap (l2uRulesFor (.orig G.start))

/-- Lifts a `GSym (BinNT N) T` symbol into `GSym (B2NT (BinNT N)) T`. -/
def liftB2Sym {N T : Type} : GSym (BinNT N) T -> GSym (B2NT (BinNT N)) T
  | .nt a => .nt (.orig a) | .tm a => .tm a

/-- Lifts a `GSym N T` symbol directly into `GSym (B2NT (BinNT N)) T`. -/
def liftIsoToL2USym {N T : Type} : GSym N T -> GSym (B2NT (BinNT N)) T
  | .nt a => .nt (.orig (.orig a)) | .tm a => .tm a

/-- Prefix `P`-chain `fwdP p 0 .. fwdP p (k - 1)`. -/
def b2PrefixP {M T : Type} (p : Prod (List M) (List M)) (k : Nat) : List (GSym (B2NT M) T) :=
  (List.range k).map (fun j => .nt (.fwdP p j))

/-- `b2PrefixP p (k + 1)` appends `[nt (fwdP p k)]` to `b2PrefixP p k`. -/
theorem b2PrefixP_succ {M T : Type} (p : Prod (List M) (List M)) (k : Nat) :
    (b2PrefixP p (k + 1) : List (GSym (B2NT M) T)) = b2PrefixP p k ++ [.nt (.fwdP p k)] := by
  simp only [b2PrefixP, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- Structural block invariant for Stage B soundness. -/
inductive B2Block (N T : Type) : Type where
  | atom : GSym (BinNT N) T -> B2Block N T
  | sweep : B2Phase -> List (BinNT N) -> List (BinNT N) -> Nat -> B2Block N T deriving DecidableEq, Repr

/-- Expands a `B2Block` to its encoded `GSym (B2NT (BinNT N)) T` word. -/
def B2Block.toList {N T : Type} : B2Block N T -> List (GSym (B2NT (BinNT N)) T)
  | .atom s => [liftB2Sym s] | .sweep ph u v k => b2PrefixP (u, v) k ++ [.nt (.sweepQ ph (u, v) k)]

/-- Decodes a `B2Block` back into its underlying `GSym N T` slice. -/
def B2Block.decode {N T : Type} : B2Block N T -> List (GSym N T)
  | .atom s => decBinSym s
  | .sweep .fwd u _ k => ((u.take (k + 1)).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym
  | .sweep .bwd _ v k => ((v.take (k + 1)).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym

/-- Splits `l1 ++ l2 = pre ++ [a] ++ suf` when `a` is absent from `l1`. -/
theorem list_split_of_notMem {alpha : Type} {a : alpha} :
    forall {l1 l2 pre suf : List alpha}, l1 ++ l2 = pre ++ [a] ++ suf -> NotMemL a l1 ->
      Exists fun rest => pre = l1 ++ rest /\ l2 = rest ++ [a] ++ suf
  | [], _, pre, _, h, _ => Exists.intro pre (And.intro rfl h)
  | _ :: _, _, [], _, h, hna => by
    simp only [List.cons_append, List.nil_append] at h; injection h with hxa _
    exact absurd (by rw [<- hxa]; exact List.mem_cons_self ..) hna
  | x :: _, _, y :: _, _, h, hna => by
    simp only [List.cons_append] at h; injection h with hxy htail; subst hxy
    exact match list_split_of_notMem htail (fun hm => hna (List.mem_cons_of_mem x hm)) with
    | Exists.intro rest (And.intro hpre hl2) => Exists.intro rest (And.intro (by rw [hpre]; rfl) hl2)

/-- Inspects a `B2Block` list whose encoded head is `[nt (orig A)]`. -/
theorem b2_head_orig {N T : Type} {A : BinNT N} :
    forall {bs : List (B2Block N T)} {suf : List (GSym (B2NT (BinNT N)) T)},
      bs.flatMap B2Block.toList = [.nt (.orig A)] ++ suf ->
      Exists fun bs' => bs = .atom (.nt A) :: bs' /\ suf = bs'.flatMap B2Block.toList
  | [], _, h => by cases h
  | .atom s :: bs', _, h => by
    cases s with | tm _ => cases h | nt B =>
      simp only [List.flatMap_cons, B2Block.toList, liftB2Sym, List.singleton_append,
        List.cons.injEq, GSym.nt.injEq, B2NT.orig.injEq] at h
      have hba := h.1; subst hba; exact Exists.intro bs' (And.intro rfl h.2.symm)
  | .sweep _ _ _ k :: _, _, h => by cases k with | zero => cases h | succ _ =>
    simp only [List.flatMap_cons, B2Block.toList, b2PrefixP, List.range_succ_eq_map,
      List.map_cons, List.cons_append] at h; cases h

/-- Splitting `bs.flatMap toList` around `[nt (orig A)]`. -/
theorem b2_split_orig {N T : Type} {A : BinNT N} :
    forall {bs : List (B2Block N T)} {pre suf : List (GSym (B2NT (BinNT N)) T)},
      bs.flatMap B2Block.toList = pre ++ [.nt (.orig A)] ++ suf ->
      Exists fun bs1 => Exists fun bs2 => bs = bs1 ++ [.atom (.nt A)] ++ bs2 /\
        pre = bs1.flatMap B2Block.toList /\ suf = bs2.flatMap B2Block.toList := by
  intro bs; induction bs with | nil => intro pre _ h; cases pre <;> cases h | cons b bs ih =>
    intro pre suf h; have hnot_in : forall p k, NotMemL (GSym.nt (.orig A) : GSym (B2NT (BinNT N)) T) (b2PrefixP p k) :=
      fun _ _ hm => match List.mem_map.mp hm with | Exists.intro _ (And.intro _ e) => by cases e
    cases b with
    | atom s => cases pre with
      | nil => cases s with | tm _ => cases h | nt B =>
        simp only [List.flatMap_cons, B2Block.toList, liftB2Sym, List.nil_append, List.cons_append] at h
        injection h with h1 ht; injection h1 with hB; injection hB with hB'; subst hB'
        exact Exists.intro [] (Exists.intro bs (And.intro rfl (And.intro rfl ht.symm)))
      | cons _ _ =>
        simp only [List.flatMap_cons, B2Block.toList, List.cons_append] at h; injection h with hx ht; subst hx
        exact match ih ht with
        | Exists.intro bs1 (Exists.intro bs2 h2) => Exists.intro (.atom s :: bs1) (Exists.intro bs2
            (And.intro (by rw [h2.1]; rfl) (And.intro (by rw [h2.2.1]; rfl) h2.2.2)))
    | sweep ph u v k =>
      have hna : NotMemL (GSym.nt (.orig A) : GSym (B2NT (BinNT N)) T) (B2Block.sweep ph u v k).toList := fun hm => by
        simp only [B2Block.toList, List.mem_append, List.mem_singleton] at hm
        cases hm with | inl hp => exact hnot_in _ _ hp | inr hq => cases hq
      rw [List.flatMap_cons] at h; cases list_split_of_notMem h hna with | intro rest hr => exact match ih hr.2 with
        | Exists.intro bs1 (Exists.intro bs2 h2) => Exists.intro (.sweep ph u v k :: bs1) (Exists.intro bs2
            (And.intro (by rw [h2.1]; rfl) (And.intro (by rw [hr.1, h2.2.1, List.flatMap_cons]) h2.2.2)))

/-- Splitting `bs.flatMap toList` around `[nt (sweepQ ph p k)]`. -/
theorem b2_split_sweepQ {N T : Type} [DecidableEq N]
    {ph : B2Phase} {p : Prod (List (BinNT N)) (List (BinNT N))} {k : Nat} :
    forall {bs : List (B2Block N T)} {pre suf : List (GSym (B2NT (BinNT N)) T)},
      bs.flatMap B2Block.toList = pre ++ [.nt (.sweepQ ph p k)] ++ suf ->
      Exists fun bs1 => Exists fun bs2 => bs = bs1 ++ [.sweep ph p.1 p.2 k] ++ bs2 /\
        pre = bs1.flatMap B2Block.toList ++ b2PrefixP p k /\ suf = bs2.flatMap B2Block.toList := by
  intro bs; induction bs with | nil => intro pre _ h; cases pre <;> cases h | cons b bs ih =>
    intro pre suf h
    have hnot_in : forall q j, NotMemL (GSym.nt (.sweepQ ph p k) : GSym (B2NT (BinNT N)) T) (b2PrefixP q j) :=
      fun _ _ hm => match List.mem_map.mp hm with | Exists.intro _ (And.intro _ e) => by cases e
    have skip_step : NotMemL (.nt (.sweepQ ph p k)) b.toList ->
        Exists fun bs1 => Exists fun bs2 => (b :: bs) = bs1 ++ [.sweep ph p.1 p.2 k] ++ bs2 /\
          pre = bs1.flatMap B2Block.toList ++ b2PrefixP p k /\ suf = bs2.flatMap B2Block.toList := fun hb => by
      rw [List.flatMap_cons] at h; cases list_split_of_notMem h hb with | intro _ hr => exact match ih hr.2 with
        | Exists.intro bs1 (Exists.intro bs2 h2) => Exists.intro (b :: bs1) (Exists.intro bs2 (And.intro
            (by rw [h2.1]; rfl) (And.intro (by rw [hr.1, h2.2.1, List.flatMap_cons, List.append_assoc]) h2.2.2)))
    cases b with
    | atom s =>
      exact skip_step (fun hm => by simp only [B2Block.toList, List.mem_singleton] at hm; cases s <;> cases hm)
    | sweep ph' u v j => cases (inferInstance : Decidable (ph' = ph /\ (u, v) = p /\ j = k)) with
      | isFalse hnep => refine skip_step (fun hm => by
        simp only [B2Block.toList, List.mem_append, List.mem_singleton] at hm
        cases hm with | inl hp => exact hnot_in _ _ hp | inr hq =>
          injection hq with hq1; injection hq1 with h1 h2 h3
          exact hnep (And.intro h1.symm (And.intro h2.symm h3.symm)))
      | isTrue heqp =>
        have hph := heqp.1; have huv := heqp.2.1; have hjk := heqp.2.2; subst hph hjk
        rw [List.flatMap_cons, B2Block.toList, List.append_assoc] at h
        cases list_split_of_notMem h (hnot_in (u, v) j) with | intro rest hr =>
          have hu1 : p.1 = u := (congrArg Prod.fst huv).symm; have hv1 : p.2 = v := (congrArg Prod.snd huv).symm
          cases rest with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hr; injection hr.2 with _ hsuf
            exact Exists.intro [] (Exists.intro bs (And.intro (by rw [hu1, hv1]; rfl)
              (And.intro (by simpa only [List.flatMap_nil, List.nil_append, huv, List.append_nil] using hr.1)
                hsuf.symm)))
          | cons _ _ =>
            simp only [List.cons_append] at hr; injection hr.2 with hz' ht'; subst hz'; exact match ih ht' with
            | Exists.intro bs1 (Exists.intro bs2 h2) => Exists.intro (.sweep ph' u v j :: bs1) (Exists.intro bs2
                (And.intro (by rw [h2.1, hu1, hv1]; rfl) (And.intro (by
                  rw [hr.1, h2.2.1, List.flatMap_cons, B2Block.toList, huv]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]) h2.2.2)))

/-- Splitting `bs.flatMap toList` around adjacent `[nt (orig A), nt (orig B)]`. -/
theorem b2_split_pair_orig {N T : Type} {A B : BinNT N}
    {bs : List (B2Block N T)} {pre suf : List (GSym (B2NT (BinNT N)) T)}
    (h : bs.flatMap B2Block.toList = pre ++ [.nt (.orig A), .nt (.orig B)] ++ suf) :
    Exists fun bs1 => Exists fun bs2 => bs = bs1 ++ [.atom (.nt A), .atom (.nt B)] ++ bs2 /\
      pre = bs1.flatMap B2Block.toList /\ suf = bs2.flatMap B2Block.toList := by
  have hy' : bs.flatMap B2Block.toList = pre ++ [.nt (.orig A)] ++ ([.nt (.orig B)] ++ suf) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  cases b2_split_orig hy' with | intro bs1 hsp1 => cases hsp1 with | intro _ hsp2 =>
    cases b2_head_orig hsp2.2.2.symm with | intro bs2 hsp3 => exact Exists.intro bs1 (Exists.intro bs2
      (And.intro (by rw [hsp2.1, hsp3.1]; simp only [List.append_assoc, List.cons_append, List.nil_append])
        (And.intro hsp2.2.1 hsp3.2)))

/-- Splitting `bs.flatMap toList` around `[nt (sweepQ .fwd p k), nt (orig A)]`. -/
theorem b2_split_sweep_orig {N T : Type} [DecidableEq N] {p : Prod (List (BinNT N)) (List (BinNT N))}
    {k : Nat} {A : BinNT N} {bs : List (B2Block N T)} {pre suf : List (GSym (B2NT (BinNT N)) T)}
    (h : bs.flatMap B2Block.toList = pre ++ [.nt (.sweepQ .fwd p k), .nt (.orig A)] ++ suf) :
    Exists fun bs1 => Exists fun bs2 => bs = bs1 ++ [.sweep .fwd p.1 p.2 k, .atom (.nt A)] ++ bs2 /\
      pre = bs1.flatMap B2Block.toList ++ b2PrefixP p k /\ suf = bs2.flatMap B2Block.toList := by
  have hy' : bs.flatMap B2Block.toList = pre ++ [.nt (.sweepQ .fwd p k)] ++ ([.nt (.orig A)] ++ suf) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  cases b2_split_sweepQ hy' with | intro bs1 hsp1 => cases hsp1 with | intro _ hsp2 =>
    cases b2_head_orig hsp2.2.2.symm with | intro bs2 hsp3 => exact Exists.intro bs1 (Exists.intro bs2
      (And.intro (by rw [hsp2.1, hsp3.1]; simp only [List.append_assoc, List.cons_append, List.nil_append])
        (And.intro hsp2.2.1 hsp3.2)))

/-- Decoded word of `B2Block`s matching terminal target equals that target. -/
theorem b2_decode_tm {N T : Type} : forall (bs : List (B2Block N T)) (ws : List T),
    bs.flatMap B2Block.toList = ws.map GSym.tm -> bs.flatMap B2Block.decode = ws.map GSym.tm
  | [], [], _ => rfl | [], _ :: _, h => by cases h | .atom (.nt _) :: _, ws, h => by cases ws <;> cases h
  | .atom (.tm _) :: _, [], h => by cases h
  | .atom (.tm a) :: bs', _ :: cs, h => by
    simp only [List.flatMap_cons, B2Block.toList, liftB2Sym, List.map_cons, List.singleton_append,
      List.cons.injEq, GSym.tm.injEq] at h; have hac := h.1; subst hac
    simp only [List.flatMap_cons, B2Block.decode, decBinSym, List.map_cons, List.singleton_append]
    exact congrArg (List.cons (GSym.tm a)) (b2_decode_tm bs' cs h.2)
  | .sweep _ _ _ k :: _, ws, h => by cases k with | zero => cases ws <;> cases h | succ _ =>
    simp only [List.flatMap_cons, B2Block.toList, b2PrefixP, List.range_succ_eq_map,
      List.map_cons, List.cons_append] at h; cases ws <;> cases h

/-- Decoding property for `binChainL2U`: first rule expands `A` to `xs`, tail stutters. -/
theorem binChainL2U_dec {N T : Type} :
    forall (A : BinNT N) (xs : List N) (r : L2URule (B2NT (BinNT N)) T), MemL r (binChainL2U A xs) ->
      Exists fun B => Exists fun m2 : List (B2Block N T) =>
        r.toGRule.lhs = [.nt (.orig B)] /\ r.toGRule.rhs = m2.flatMap B2Block.toList /\
        (decBinSym (.nt B) = m2.flatMap B2Block.decode \/ ((decBinSym (.nt B) : List (GSym N T)) =
          (match A with | .orig X => [(.nt X : GSym N T)] | .binY ys => ys.map GSym.nt) /\
          m2.flatMap B2Block.decode = xs.map GSym.nt))
  | _, [], _, h => by cases h
  | A, [B], _, h => by
    simp only [binChainL2U, List.mem_singleton] at h; subst h
    exact Exists.intro A (Exists.intro [.atom (.nt (.orig B))]
      (And.intro rfl (And.intro rfl (Or.inr (And.intro (by cases A <;> rfl) rfl)))))
  | A, [B, C], _, h => by
    simp only [binChainL2U, List.mem_singleton] at h; subst h
    exact Exists.intro A (Exists.intro [.atom (.nt (.orig B)), .atom (.nt (.orig C))]
      (And.intro rfl (And.intro rfl (Or.inr (And.intro (by cases A <;> rfl) (by
        simp only [List.flatMap_cons, List.flatMap_nil, B2Block.decode, decBinSym, List.append_nil,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append]))))))
  | A, B :: C :: D :: rest, r, h => by
    simp only [binChainL2U, List.mem_cons] at h
    cases h with
    | inl he =>
      subst he; exact Exists.intro A (Exists.intro [.atom (.nt (.orig B)), .atom (.nt (.binY (C :: D :: rest)))]
        (And.intro rfl (And.intro rfl (Or.inr (And.intro (by cases A <;> rfl) (by
          simp only [List.flatMap_cons, List.flatMap_nil, B2Block.decode, decBinSym, List.append_nil,
            List.map_cons, List.cons_append, List.nil_append]))))))
    | inr hm => cases binChainL2U_dec (.binY (C :: D :: rest)) (C :: D :: rest) r hm with
      | intro B0 h1 => cases h1 with
        | intro m2 h2 => exact Exists.intro B0 (Exists.intro m2 (And.intro h2.1 (And.intro h2.2.1
          (h2.2.2.elim Or.inl fun hact => Or.inl (by rw [hact.1, hact.2])))))

/-- Forward derivation of `binChainL2U` rules in `termIsoToL2U G`. -/
theorem binChainL2U_derives {N T : Type} (G' : L2UGrammar (B2NT (BinNT N)) T) :
    forall (A : BinNT N) (xs : List N), Ne xs [] -> (forall r, MemL r (binChainL2U A xs) -> MemL r G'.rules) ->
      G'.toGrammar.Derives [.nt (.orig A)] ((xs.map BinNT.orig).map (fun x => .nt (.orig x)))
  | _, [], hne, _ => absurd rfl hne
  | A, [B], _, hsub => RedStar.single (l2u_step_of _ [] [] (hsub _ (List.mem_cons_self ..)))
  | A, [B, C], _, hsub => RedStar.single (l2u_step_of _ [] [] (hsub _ (List.mem_cons_self ..)))
  | A, B :: C :: D :: rest, _, hsub =>
    have hs : G'.toGrammar.Step [.nt (.orig A)] [.nt (.orig (.orig B)), .nt (.orig (.binY (C :: D :: rest)))] :=
      l2u_step_of _ [] [] (hsub _ (List.mem_cons_self ..))
    have ht := Grammar.Derives.frame [.nt (.orig (.orig B))] [] (binChainL2U_derives G' (.binY (C :: D :: rest))
      (C :: D :: rest) (fun h => by cases h) (fun r hr => hsub r (List.mem_cons_of_mem _ hr)))
    RedStar.head hs (by simpa only [List.cons_append, List.nil_append, List.append_nil, List.map_cons] using ht)

/-- Forward sweep helper for `b2PairRules`. -/
theorem b2_fwd_sweep_derives {M T : Type} (d : M) (G' : L2UGrammar (B2NT M) T) (u v : List M)
    (h3 : 3 <= u.length) (hsub : forall r, MemL r (b2PairRules d u v) -> MemL r G'.rules) :
    forall k0, k0 <= u.length - 3 -> G'.toGrammar.Derives
        (b2PrefixP (u, v) 1 ++ [.nt (.sweepQ .fwd (u, v) 1)] ++ ((u.drop 2).map (fun x => .nt (.orig x))))
        (b2PrefixP (u, v) (k0 + 1) ++ [.nt (.sweepQ .fwd (u, v) (k0 + 1))] ++
          ((u.drop (k0 + 2)).map (fun x => .nt (.orig x))))
  | 0, _ => RedStar.refl _
  | k0 + 1, hk => by
    have ih := b2_fwd_sweep_derives d G' u v h3 hsub k0 (Nat.le_trans (Nat.le_succ k0) hk)
    cases nat_ge3_decomp h3 with | intro len3 hlen =>
      have hlt : k0 < u.length - 3 := Nat.lt_of_succ_le hk; have hbound : k0 + 2 < u.length := by
        rw [hlen.1]; exact Nat.lt_succ_of_lt (Nat.add_lt_add_right (by rw [<- hlen.2.1]; exact hlt) 2)
      have hr : MemL (b2Fwd d u v k0 : L2URule (B2NT M) T) G'.rules := hsub _ (by
        unfold b2PairRules; rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3))]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr (Exists.intro k0 (And.intro (List.mem_range.mpr hlt) rfl)))))))
      have hs := l2u_step_of (b2Fwd d u v k0) (b2PrefixP (u, v) (k0 + 1))
        ((u.drop (k0 + 3)).map (fun x => .nt (.orig x))) hr
      dsimp only [b2Fwd, L2URule.toGRule] at hs; rw [Nat.add_assoc k0 1 1, Nat.add_assoc k0 1 2]
      exact RedStar.tail ih (by
        rw [list_drop_succ_cons d u (k0 + 2) hbound, List.map_cons, b2PrefixP_succ _ (k0 + 1)]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs)

/-- Backward sweep helper for `b2PairRules`. -/
theorem b2_bwd_sweep_derives {M T : Type} (d : M) (G' : L2UGrammar (B2NT M) T) (u v : List M)
    (h3 : 3 <= u.length) (heq : u.length = v.length) (hsub : forall r, MemL r (b2PairRules d u v) -> MemL r G'.rules) :
    forall k, 1 <= k -> k + 2 <= u.length -> G'.toGrammar.Derives
        (b2PrefixP (u, v) k ++ [.nt (.sweepQ .bwd (u, v) k)] ++ ((v.drop (k + 1)).map (fun x => .nt (.orig x))))
        (b2PrefixP (u, v) 1 ++ [.nt (.sweepQ .bwd (u, v) 1)] ++ ((v.drop 2).map (fun x => .nt (.orig x))))
  | 0, hk1, _ => by cases hk1 | 1, _, _ => RedStar.refl _
  | k' + 2, _, hkm => by
    cases nat_ge3_decomp h3 with | intro len3 hlen =>
      have hlt' : k' < len3 := Nat.lt_of_succ_le (Nat.le_of_add_le_add_right
        (by rw [<- hlen.1, Nat.add_assoc k' 1 3]; exact hkm))
      have hlt : k' < u.length - 3 := by rw [hlen.2.1]; exact hlt'
      have hbound : k' + 2 < v.length := by rw [<- heq, hlen.1]; exact Nat.lt_succ_of_lt (Nat.add_lt_add_right hlt' 2)
      have hr : MemL (b2Bwd d u v k' : L2URule (B2NT M) T) G'.rules := hsub _ (by
        unfold b2PairRules; rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3))]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr (Exists.intro k' (And.intro (List.mem_range.mpr hlt) rfl))))))
      have hs := l2u_step_of (b2Bwd d u v k') (b2PrefixP (u, v) (k' + 1))
        ((v.drop (k' + 3)).map (fun x => .nt (.orig x))) hr
      dsimp only [b2Bwd, L2URule.toGRule] at hs; have hb := b2_bwd_sweep_derives d G' u v h3 heq hsub (k' + 1)
        (Nat.le_add_left 1 k') (Nat.le_trans (Nat.le_succ _) hkm)
      rw [Nat.add_assoc k' 1 1] at hb; rw [Nat.add_assoc k' 2 1]; exact RedStar.head (by
        rw [b2PrefixP_succ, list_drop_succ_cons d v (k' + 2) hbound, List.map_cons]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs) hb

/-- Forward simulation of `b2PairRules d u v` whenever `2 <= |u| = |v|`. -/
theorem b2PairRules_derives {M T : Type} (d : M) (G' : L2UGrammar (B2NT M) T) (u v : List M)
    (h2 : 2 <= u.length) (heq : u.length = v.length) (hsub : forall r, MemL r (b2PairRules d u v) -> MemL r G'.rules) :
    G'.toGrammar.Derives (u.map (fun x => .nt (.orig x))) (v.map (fun x => .nt (.orig x))) := by
  let fO : M -> GSym (B2NT M) T := fun x => .nt (.orig x); cases hle2 : decide (u.length <= 2) with
  | true =>
    have hle2p := of_decide_eq_true hle2; have hu2 : u.length = 2 := Nat.le_antisymm hle2p h2
    have hr_mem : MemL (L2URule.pair (.orig (nthOr d u 0)) (.orig (nthOr d u 1))
        (.orig (nthOr d v 0)) (.orig (nthOr d v 1))) G'.rules :=
      hsub _ (by unfold b2PairRules; rw [ite_eq_left hle2p]; exact List.mem_cons_self ..)
    have hpair : forall xs : List M, xs.length = 2 ->
        xs.map fO = [.nt (.orig (nthOr d xs 0)), .nt (.orig (nthOr d xs 1))] :=
      fun xs h => by rw [<- pair_eq_of_len2 d xs h]; rfl
    rw [hpair u hu2, hpair v (by rw [<- heq, hu2])]; exact RedStar.single (by
      simpa only [L2URule.toGRule, List.nil_append, List.append_nil] using
        l2u_step_of _ ([] : List (GSym (B2NT M) T)) [] hr_mem)
  | false =>
    have hgt2 := of_decide_eq_false hle2; have h3 : 3 <= u.length := Nat.lt_of_not_ge hgt2
    cases nat_ge3_decomp h3 with | intro k hlen =>
    have hsub3 : forall r, MemL r (b2Step0 d u v :: (List.range (u.length - 3)).map (b2Fwd d u v) ++
        [b2Turn d u v] ++ (List.range (u.length - 3)).map (b2Bwd d u v) ++ [b2Fin d u v]) -> MemL r G'.rules :=
      fun r hr => hsub r (by unfold b2PairRules; rw [ite_eq_right hgt2]; exact hr)
    have hsplit2 : forall xs : List M, 3 <= xs.length ->
        xs.map fO = [.nt (.orig (nthOr d xs 0)), .nt (.orig (nthOr d xs 1))] ++ ((xs.drop 2).map fO) := fun xs hx => by
      have h0 := list_drop_succ_cons d xs 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hx)
      rw [List.drop_zero, list_drop_succ_cons d xs 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hx)] at h0
      simpa only [List.map_cons, List.cons_append, List.nil_append] using congrArg (List.map fO) h0
    let midF : List (GSym (B2NT M) T) := b2PrefixP (u, v) (u.length - 2) ++
      [.nt (.sweepQ .fwd (u, v) (u.length - 2)), .nt (.orig (nthOr d u (u.length - 1)))]
    let midB : List (GSym (B2NT M) T) := b2PrefixP (u, v) (u.length - 2) ++
      [.nt (.sweepQ .bwd (u, v) (u.length - 2)), .nt (.orig (nthOr d v (u.length - 1)))]
    have hp1 : b2PrefixP (u, v) 1 = ([.nt (.fwdP (u, v) 0)] : List (GSym (B2NT M) T)) := by
      simp only [b2PrefixP, List.range_one, List.map_cons, List.map_nil]
    refine RedStar.head (by
      rw [hsplit2 u h3]
      simpa only [b2Step0, L2URule.toGRule, hp1, List.nil_append, List.cons_append] using l2u_step_of
        (b2Step0 d u v) ([] : List (GSym (B2NT M) T)) ((u.drop 2).map fO) (hsub3 _ (List.mem_cons_self ..)))
      (RedStar.trans (by
        have hd := b2_fwd_sweep_derives d G' u v h3 hsub (u.length - 3) (Nat.le_refl _)
        rw [(by rw [hlen.2.1, hlen.2.2.1] : u.length - 3 + 1 = u.length - 2),
          (by rw [hlen.2.1, hlen.2.2.2] : u.length - 3 + 2 = u.length - 1),
          list_drop_eq_singleton_nthOr d u (u.length - 1) (by rw [hlen.1]; rfl), List.map_cons, List.map_nil, hp1] at hd
        simpa only [midF, List.append_assoc, List.cons_append, List.nil_append] using hd)
      (RedStar.head (by
        have ht := hsub3 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_self ..)))))
        simpa only [midF, midB, b2Turn, L2URule.toGRule, List.append_assoc, List.append_nil] using
          l2u_step_of (b2Turn d u v) (b2PrefixP (u, v) (u.length - 2)) ([] : List (GSym (B2NT M) T)) ht)
      (RedStar.trans (by
        have hd := b2_bwd_sweep_derives d G' u v h3 heq hsub (u.length - 2)
          (by rw [hlen.2.2.1]; exact Nat.le_add_left 1 k) (by rw [hlen.2.2.1, hlen.1]; exact Nat.le_refl _)
        rw [(by rw [hlen.2.2.1, hlen.2.2.2] : u.length - 2 + 1 = u.length - 1),
          list_drop_eq_singleton_nthOr d v (u.length - 1) (by rw [<- heq, hlen.1]; rfl),
          List.map_cons, List.map_nil] at hd
        simpa only [midB, List.append_assoc, List.cons_append, List.nil_append] using hd)
      (RedStar.single (by
        have hf := hsub3 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
        rw [hsplit2 v (by rw [<- heq]; exact h3)]
        simpa only [b2Fin, L2URule.toGRule, hp1, List.nil_append, List.cons_append] using
          l2u_step_of (b2Fin d u v) ([] : List (GSym (B2NT M) T)) ((v.drop 2).map fO) hf)))))

/-- Case-splits membership in `b2PairRules d u v` when `3 <= u.length`. -/
theorem b2PairRules_cases {M T : Type} {d : M} {u v : List M} (h3 : 3 <= u.length)
    {r : L2URule (B2NT M) T} (hr : MemL r (b2PairRules d u v)) {P : Prop}
    (h0 : r = b2Step0 d u v -> P) (hf : forall k0, k0 < u.length - 3 -> r = b2Fwd d u v k0 -> P)
    (ht : r = b2Turn d u v -> P) (hb : forall k0, k0 < u.length - 3 -> r = b2Bwd d u v k0 -> P)
    (hfi : r = b2Fin d u v -> P) : P := by
  unfold b2PairRules at hr; rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3))] at hr
  cases List.mem_append.mp hr with
  | inr e => exact hfi (List.mem_singleton.mp e)
  | inl hr1 => cases List.mem_append.mp hr1 with
    | inr hb0 => cases List.mem_map.mp hb0 with | intro k0 hk => exact hb k0 (List.mem_range.mp hk.1) hk.2.symm
    | inl hr2 => cases List.mem_append.mp hr2 with
      | inr e => exact ht (List.mem_singleton.mp e)
      | inl hr3 => cases List.mem_cons.mp hr3 with
        | inl e => exact h0 e
        | inr hf0 => cases List.mem_map.mp hf0 with | intro k0 hk => exact hf k0 (List.mem_range.mp hk.1) hk.2.symm

/-- Backward step soundness helper for `b2PairRules`. -/
theorem b2PairRules_step_sound {N T : Type} [DecidableEq N] {G : TIsoGrammar N T}
    {d : BinNT N} {u v : List (BinNT N)} {u0 v0 : List N} (htr : MemL (.nonterm u0 v0) G.rules)
    (hudec : (u.map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = u0.map GSym.nt)
    (hvdec : (v.map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = v0.map GSym.nt)
    (h2 : 2 <= u.length) (heq : u.length = v.length)
    {l2r : L2URule (B2NT (BinNT N)) T} (hl2r : MemL l2r (b2PairRules d u v))
    {bs : List (B2Block N T)} {pre suf : List (GSym (B2NT (BinNT N)) T)}
    (hy : bs.flatMap B2Block.toList = pre ++ l2r.toGRule.lhs ++ suf)
    (hder : G.toGrammar.Derives [.nt G.start] (bs.flatMap B2Block.decode)) :
    Exists fun bs' : List (B2Block N T) =>
      pre ++ l2r.toGRule.rhs ++ suf = bs'.flatMap B2Block.toList /\
        G.toGrammar.Derives [.nt G.start] (bs'.flatMap B2Block.decode) := by
  have hdec_step : forall (xs : List (BinNT N)) m, m < xs.length ->
      ((xs.take (m + 1)).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym =
        ((xs.take m).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym ++
          decBinSym (.nt (nthOr d xs m)) := fun xs m hm => by
    rw [list_take_succ_nthOr d xs m hm, List.map_append, List.flatMap_append, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hdec_take2 : forall (xs : List (BinNT N)), 2 <= xs.length ->
      ([B2Block.atom (.nt (nthOr d xs 0)), .atom (.nt (nthOr d xs 1))] : List (B2Block N T)).flatMap B2Block.decode =
        ((xs.take 2).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym := fun xs hx => by
    rw [hdec_step xs 1 (Nat.lt_of_lt_of_le (by decide : 1 < 2) hx),
      hdec_step xs 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hx)]
    simp only [List.take_zero, List.map_nil, List.flatMap_nil, List.nil_append, B2Block.decode,
      List.flatMap_cons, List.append_nil]
  have mk_stutter : forall bs1 m1 m2 bs2, bs = bs1 ++ m1 ++ bs2 ->
      pre ++ l2r.toGRule.rhs ++ suf = (bs1 ++ m2 ++ bs2).flatMap B2Block.toList ->
      m2.flatMap B2Block.decode = m1.flatMap B2Block.decode -> Exists fun bs' : List (B2Block N T) =>
        pre ++ l2r.toGRule.rhs ++ suf = bs'.flatMap B2Block.toList /\
          G.toGrammar.Derives [.nt G.start] (bs'.flatMap B2Block.decode) := fun bs1 _ m2 bs2 hbs hr hmd =>
    Exists.intro (bs1 ++ m2 ++ bs2) (And.intro hr (by
      rw [(by rw [hbs]; simp only [List.flatMap_append, hmd] :
        (bs1 ++ m2 ++ bs2).flatMap B2Block.decode = bs.flatMap B2Block.decode)]; exact hder))
  cases hle2 : decide (u.length <= 2) with
  | true =>
    have hle2p := of_decide_eq_true hle2; unfold b2PairRules at hl2r; rw [ite_eq_left hle2p] at hl2r
    simp only [List.mem_singleton] at hl2r; subst hl2r
    have hu2 : u.length = 2 := Nat.le_antisymm hle2p h2; have hv2 : v.length = 2 := by rw [<- heq, hu2]
    cases b2_split_pair_orig hy with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
      let m2 : List (B2Block N T) := [.atom (.nt (nthOr d v 0)), .atom (.nt (nthOr d v 1))]
      refine Exists.intro (bs1 ++ m2 ++ bs2) (And.intro (by simp only [m2, hsp2.2.1, hsp2.2.2, List.flatMap_append,
        List.flatMap_cons, B2Block.toList, liftB2Sym, L2URule.toGRule, List.cons_append, List.nil_append,
        List.append_assoc]) ?_)
      have hdp : forall (xs : List (BinNT N)) (xs0 : List N), xs.length = 2 ->
          (xs.map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = xs0.map GSym.nt ->
          (decBinSym (.nt (nthOr d xs 0)) : List (GSym N T)) ++ decBinSym (.nt (nthOr d xs 1)) = xs0.map GSym.nt :=
        fun xs xs0 hl2 hx => by rw [<- pair_eq_of_len2 d xs hl2] at hx; simpa only [List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] using hx
      exact RedStar.tail hder (by
        rw [hsp2.1]; simp only [m2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, B2Block.decode, hdp u u0 hu2 hudec, hdp v v0 hv2 hvdec]
        exact tiso_step_of _ (bs1.flatMap B2Block.decode) (bs2.flatMap B2Block.decode) htr)
  | false =>
    have hgt2 := of_decide_eq_false hle2; have h3 : 3 <= u.length := Nat.lt_of_not_ge hgt2
    cases nat_ge3_decomp h3 with | intro k hlen =>
      refine b2PairRules_cases h3 hl2r (fun h => ?_) (fun k0 hlt h => ?_)
          (fun h => ?_) (fun k0 hlt h => ?_) (fun h => ?_)
      . subst h; cases b2_split_pair_orig hy with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
        exact mk_stutter bs1 [.atom (.nt (nthOr d u 0)), .atom (.nt (nthOr d u 1))] [.sweep .fwd u v 1] bs2 hsp2.1
          (by simp only [hsp2.2.1, hsp2.2.2, List.flatMap_append, List.flatMap_cons, B2Block.toList, b2PrefixP,
            List.range_one, List.map_cons, List.map_nil, b2Step0, L2URule.toGRule, List.singleton_append,
            List.append_assoc]) (by
            simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, B2Block.decode] using
              (hdec_take2 u h2).symm)
      . subst h; cases b2_split_sweep_orig hy with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
        have hbd : k0 + 2 < u.length := by
          rw [hlen.2.1] at hlt; rw [hlen.1]; exact Nat.lt_succ_of_lt (Nat.add_lt_add_right hlt 2)
        exact mk_stutter bs1 [.sweep .fwd u v (k0 + 1), .atom (.nt (nthOr d u (k0 + 2)))] [.sweep .fwd u v (k0 + 2)]
          bs2 hsp2.1 (by simp only [List.flatMap_append, List.flatMap_cons, B2Block.toList, b2PrefixP_succ, hsp2.2.1,
            hsp2.2.2, b2Fwd, L2URule.toGRule, List.append_assoc, List.cons_append, List.nil_append]) (by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, B2Block.decode]
            exact hdec_step u (k0 + 2) hbd)
      . subst h; cases b2_split_sweep_orig hy with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
        let m2 : List (B2Block N T) := [.sweep .bwd u v (u.length - 2), .atom (.nt (nthOr d v (u.length - 1)))]
        have hdec1 : forall (xs : List (BinNT N)) (xs0 : List N), xs.length = u.length ->
            (xs.map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = xs0.map GSym.nt ->
            ((xs.take (u.length - 2 + 1)).map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym ++
              decBinSym (.nt (nthOr d xs (u.length - 1))) = xs0.map GSym.nt := fun xs xs0 hxl hx => by
          rw [(by rw [hlen.2.2.1, hlen.1]; rfl : u.length - 2 + 1 = u.length - 1),
            <- hdec_step xs (u.length - 1) (by rw [hxl, hlen.1]; exact Nat.lt_succ_self _),
            ((by rw [hlen.1]; rfl) : u.length - 1 + 1 = u.length), <- hxl, List.take_length, hx]
        refine Exists.intro (bs1 ++ m2 ++ bs2) (And.intro (by simp only [m2, List.flatMap_append, List.flatMap_cons,
          B2Block.toList, liftB2Sym, hsp2.2.1, hsp2.2.2, b2Turn, L2URule.toGRule, List.append_assoc, List.cons_append,
          List.nil_append]) (RedStar.tail hder (by
            rw [hsp2.1]; simp only [m2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              B2Block.decode, hdec1 u u0 rfl hudec, hdec1 v v0 heq.symm hvdec]
            exact tiso_step_of _ (bs1.flatMap B2Block.decode) (bs2.flatMap B2Block.decode) htr)))
      . subst h; have hy' : bs.flatMap B2Block.toList =
            (pre ++ [.nt (.fwdP (u, v) (k0 + 1))]) ++ [.nt (.sweepQ .bwd (u, v) (k0 + 2))] ++ suf := by
          simpa only [b2Bwd, L2URule.toGRule, List.append_assoc, List.cons_append, List.nil_append] using hy
        cases b2_split_sweepQ hy' with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
          have hpre_p : pre = bs1.flatMap B2Block.toList ++ b2PrefixP (u, v) (k0 + 1) :=
            list_append_cancel_right pre _ _ (by
              have hp := hsp2.2.1; rw [b2PrefixP_succ, <- List.append_assoc] at hp; exact hp)
          have hbd : k0 + 2 < v.length := by
            rw [hlen.2.1] at hlt; rw [<- heq, hlen.1]; exact Nat.lt_succ_of_lt (Nat.add_lt_add_right hlt 2)
          exact mk_stutter bs1 [.sweep .bwd u v (k0 + 2)] [.sweep .bwd u v (k0 + 1), .atom (.nt (nthOr d v (k0 + 2)))]
            bs2 hsp2.1 (by simp only [List.flatMap_append, List.flatMap_cons, B2Block.toList, liftB2Sym, hpre_p,
              hsp2.2.2, b2Bwd, L2URule.toGRule, List.append_assoc, List.cons_append, List.nil_append]) (by
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, B2Block.decode]
              rw [Nat.add_assoc k0 1 1]; exact (hdec_step v (k0 + 2) hbd).symm)
      . subst h; have hy' : bs.flatMap B2Block.toList =
            (pre ++ [.nt (.fwdP (u, v) 0)]) ++ [.nt (.sweepQ .bwd (u, v) 1)] ++ suf := by
          simpa only [b2Fin, L2URule.toGRule, List.append_assoc, List.cons_append, List.nil_append] using hy
        cases b2_split_sweepQ hy' with | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
          have hpre_p : pre = bs1.flatMap B2Block.toList := list_append_cancel_right pre _ _ (by
            simpa only [b2PrefixP, List.range_one, List.map_cons, List.map_nil, List.append_nil] using hsp2.2.1)
          exact mk_stutter bs1 [.sweep .bwd u v 1] [.atom (.nt (nthOr d v 0)), .atom (.nt (nthOr d v 1))]
            bs2 hsp2.1 (by simp only [List.flatMap_append, List.flatMap_cons, B2Block.toList, liftB2Sym, hpre_p,
              hsp2.2.2, b2Fin, L2URule.toGRule, List.cons_append, List.nil_append, List.append_assoc]) (by
              simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, B2Block.decode] using
                hdec_take2 v (by rw [<- heq]; exact h2))

/-- Backward single-step simulation helper for `termIsoToL2U`. -/
theorem termIsoToL2U_step_sound {N T : Type} [DecidableEq N] {G : TIsoGrammar N T} (hnc : G.IsNC)
    {bs : List (B2Block N T)} {y z : List (GSym (B2NT (BinNT N)) T)} (hy : y = bs.flatMap B2Block.toList)
    (hder : G.toGrammar.Derives [.nt G.start] (bs.flatMap B2Block.decode)) (hs : (termIsoToL2U G).toGrammar.Step y z) :
    Exists fun bs' : List (B2Block N T) =>
      z = bs'.flatMap B2Block.toList /\ G.toGrammar.Derives [.nt G.start] (bs'.flatMap B2Block.decode) := by
  refine step_cases hs (fun gr pre suf hgr hy_eq hz_eq => ?_); subst hz_eq; rw [hy_eq] at hy
  refine mem_map_elim hgr (fun l2r hl2r_in hl2r_eq => ?_); subst hl2r_eq
  refine mem_flatMap_elim hl2r_in (fun tr htr_mem hl2r_m => ?_); have htr_nc := hnc tr htr_mem
  have mk_atom : forall (B : BinNT N) (m2 : List (B2Block N T)),
      l2r.toGRule.lhs = [.nt (.orig B)] -> l2r.toGRule.rhs = m2.flatMap B2Block.toList ->
      (decBinSym (.nt B) = m2.flatMap B2Block.decode \/
        (decBinSym (.nt B) = tr.toGRule.lhs /\ m2.flatMap B2Block.decode = tr.toGRule.rhs)) ->
      Exists fun bs' : List (B2Block N T) => pre ++ l2r.toGRule.rhs ++ suf = bs'.flatMap B2Block.toList /\
        G.toGrammar.Derives [.nt G.start] (bs'.flatMap B2Block.decode) := fun B m2 hlhs hrhs hd_or => by
    cases b2_split_orig (by rw [<- hy, hlhs] : bs.flatMap B2Block.toList = pre ++ [.nt (.orig B)] ++ suf) with
    | intro bs1 h1 => cases h1 with | intro bs2 hsp2 =>
      refine Exists.intro (bs1 ++ m2 ++ bs2) (And.intro (by
        simp only [hsp2.2.1, hsp2.2.2, List.flatMap_append, hrhs]) ?_)
      cases hd_or with
      | inl hst => rw [(by rw [hsp2.1]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, B2Block.decode, hst] : (bs1 ++ m2 ++ bs2).flatMap B2Block.decode =
          bs.flatMap B2Block.decode)]; exact hder
      | inr hact => exact RedStar.tail hder (by
        rw [hsp2.1]; simp only [List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, B2Block.decode, hact.1, hact.2]
        exact tiso_step_of _ (bs1.flatMap B2Block.decode) (bs2.flatMap B2Block.decode) htr_mem)
  cases tr with
  | term A a =>
    simp only [l2uRulesFor, List.mem_singleton] at hl2r_m; subst hl2r_m
    exact mk_atom (.orig A) [.atom (.tm a)] rfl rfl (Or.inr (And.intro rfl rfl))
  | nonterm u0 v0 => cases u0 with | nil => cases htr_nc.1 | cons A us => cases us with
    | nil => cases v0 with | nil => cases htr_nc.2 | cons B bs0 => cases bs0 with
      | nil =>
        simp only [l2uRulesFor, List.mem_singleton] at hl2r_m; subst hl2r_m
        exact mk_atom (.orig A) [.atom (.nt (.orig B))] rfl rfl (Or.inr (And.intro rfl rfl))
      | cons C cs => cases cs with
        | nil =>
          simp only [l2uRulesFor, List.mem_singleton] at hl2r_m; subst hl2r_m
          exact mk_atom (.orig A) [.atom (.nt (.orig B)), .atom (.nt (.orig C))] rfl rfl (Or.inr (And.intro rfl (by
            simp only [List.flatMap_cons, List.flatMap_nil, B2Block.decode, decBinSym, List.append_nil,
              TIsoRule.toGRule, List.map_cons, List.map_nil, List.cons_append, List.nil_append])))
        | cons D rest =>
          unfold l2uRulesFor at hl2r_m
          exact match binChainL2U_dec (.orig A) (B :: C :: D :: rest) l2r hl2r_m with
          | Exists.intro B0 (Exists.intro m2 hm2) => mk_atom B0 m2 hm2.1 hm2.2.1
            (hm2.2.2.elim Or.inl fun hact => Or.inr (And.intro hact.1 (by rw [hact.2]; rfl)))
    | cons A2 us2 =>
      unfold l2uRulesFor at hl2r_m; dsimp only at hl2r_m
      have hge2 : 2 <= (A :: A2 :: us2).length := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      cases hdec : ((A :: A2 :: us2).length == v0.length) with
      | true =>
        rw [hdec] at hl2r_m; simp only [ite_true] at hl2r_m; exact b2PairRules_step_sound htr_mem
          (flatMap_decBinSym_orig _) (flatMap_decBinSym_orig _) (by simpa only [List.length_map] using hge2)
          (by simpa only [List.length_map] using beq_iff_eq.mp hdec) hl2r_m hy.symm hder
      | false =>
        have hne_b : Not (((A :: A2 :: us2).length == v0.length) = true) := by rw [hdec]; intro h; cases h
        rw [ite_eq_right hne_b] at hl2r_m; dsimp only [MemL] at hl2r_m; simp only [List.mem_append] at hl2r_m
        let tail := v0.drop ((A :: A2 :: us2).length - 1)
        cases hl2r_m with
        | inl hbp =>
          have hple : (A :: A2 :: us2).length - 1 <= v0.length := Nat.le_trans (Nat.sub_le _ _)
            (Nat.le_of_lt (Nat.lt_of_le_of_ne htr_nc.2 (fun e => hne_b (beq_iff_eq.mpr e))))
          let vp := (v0.take ((A :: A2 :: us2).length - 1)).map BinNT.orig ++ [BinNT.binY tail]
          have hlen_eq : ((A :: A2 :: us2).map BinNT.orig).length = vp.length := by
            simp only [vp, List.length_map, List.length_append, List.length_take, List.length_singleton,
              Nat.min_eq_left hple]
            exact (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hge2)).symm
          have hvdec : (vp.map (GSym.nt : BinNT N -> GSym (BinNT N) T)).flatMap decBinSym = v0.map GSym.nt := by
            simp only [vp, tail, List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, decBinSym, List.append_nil, flatMap_decBinSym_orig]
            rw [<- List.map_append, List.take_append_drop]
          exact b2PairRules_step_sound htr_mem (flatMap_decBinSym_orig _) hvdec
            (by simpa only [List.length_map] using hge2) hlen_eq hbp hy.symm hder
        | inr hbc_m => exact match binChainL2U_dec (.binY tail) tail l2r hbc_m with
          | Exists.intro B0 (Exists.intro m2 hm2) =>
            mk_atom B0 m2 hm2.1 hm2.2.1 (hm2.2.2.elim Or.inl fun hact => Or.inl (by rw [hact.2, hact.1]))

/-- Forward single-step simulation helper for `termIsoToL2U`. -/
theorem termIsoToL2U_step_enc {N T : Type} {G : TIsoGrammar N T} (hnc : G.IsNC)
    {x y : List (GSym N T)} (hs : G.toGrammar.Step x y) :
    (termIsoToL2U G).toGrammar.Derives (x.map liftIsoToL2USym) (y.map liftIsoToL2USym) := by
  refine step_cases hs (fun gr pre suf hgr hx hy => ?_); subst hx hy; simp only [List.map_append]
  refine Grammar.Derives.frame (pre.map liftIsoToL2USym) (suf.map liftIsoToL2USym) ?_
  refine mem_map_elim hgr (fun tr htr_mem htr_eq => ?_); subst htr_eq; have htr_nc := hnc tr htr_mem
  have hmap_nt : forall (xs : List N),
      (xs.map (GSym.nt : N -> GSym N T)).map liftIsoToL2USym = (xs.map BinNT.orig).map (fun x => .nt (.orig x)) :=
    fun xs => by simp only [List.map_map]; rfl
  have hsingle : forall r0 : L2URule (B2NT (BinNT N)) T, MemL r0 (l2uRulesFor (.orig G.start) tr) ->
      r0.toGRule.lhs = tr.toGRule.lhs.map liftIsoToL2USym -> r0.toGRule.rhs = tr.toGRule.rhs.map liftIsoToL2USym ->
      (termIsoToL2U G).toGrammar.Derives (tr.toGRule.lhs.map liftIsoToL2USym) (tr.toGRule.rhs.map liftIsoToL2USym) :=
    fun r0 hr0 hl hr => by rw [<- hl, <- hr]; exact RedStar.single (by
      simpa only [List.nil_append, List.append_nil] using
        l2u_step_of r0 [] [] (mem_flatMap_iff.mpr (Exists.intro tr (And.intro htr_mem hr0))))
  cases tr with
  | term A a => exact hsingle _ (List.mem_cons_self ..) rfl rfl
  | nonterm u0 v0 => cases u0 with | nil => cases htr_nc.1 | cons A us => cases us with
    | nil => cases v0 with | nil => cases htr_nc.2 | cons B bs => cases bs with
      | nil => exact hsingle _ (List.mem_cons_self ..) rfl rfl
      | cons C cs => cases cs with
        | nil => exact hsingle _ (List.mem_cons_self ..) rfl rfl
        | cons D rest =>
          simpa only [TIsoRule.toGRule, hmap_nt, List.map_cons, List.map_nil, liftIsoToL2USym] using
            binChainL2U_derives (termIsoToL2U G) (.orig A) (B :: C :: D :: rest) (fun h => by cases h)
              (fun r hr => mem_flatMap_iff.mpr (Exists.intro _ (And.intro htr_mem hr)))
    | cons A2 us2 =>
      have hge2 : 2 <= (A :: A2 :: us2).length := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      cases hdec : ((A :: A2 :: us2).length == v0.length) with
      | true =>
        simpa only [TIsoRule.toGRule, hmap_nt] using b2PairRules_derives (.orig G.start) (termIsoToL2U G)
          ((A :: A2 :: us2).map BinNT.orig) (v0.map BinNT.orig) (by simpa only [List.length_map] using hge2)
          (by simpa only [List.length_map] using beq_iff_eq.mp hdec) (fun r hr => mem_flatMap_iff.mpr
            (Exists.intro _ (And.intro htr_mem (by unfold l2uRulesFor; dsimp only; rw [hdec]; exact hr))))
      | false =>
        have hne_b : Not (((A :: A2 :: us2).length == v0.length) = true) := by rw [hdec]; intro h; cases h
        have hlt : (A :: A2 :: us2).length < v0.length := Nat.lt_of_le_of_ne htr_nc.2
          (fun e => hne_b (beq_iff_eq.mpr e))
        let plen := (A :: A2 :: us2).length - 1; let tail := v0.drop plen
        have ht_ne : Ne tail [] := fun he => absurd (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)) (by
          have hl := congrArg List.length he; rw [List.length_drop, List.length_nil] at hl
          rw [hl]; exact Nat.lt_irrefl 0)
        have hple : plen <= v0.length := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hlt)
        have hlen_eq : ((A :: A2 :: us2).map BinNT.orig).length =
            ((v0.take plen).map BinNT.orig ++ [BinNT.binY tail]).length := by
          simp only [List.length_map, List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left hple]
          exact (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hge2)).symm
        have hrule_f : forall r, MemL r (b2PairRules (.orig G.start) ((A :: A2 :: us2).map BinNT.orig)
              ((v0.take plen).map BinNT.orig ++ [.binY tail]) ++ binChainL2U (.binY tail) tail) ->
            MemL r (termIsoToL2U G).rules := fun r hr => mem_flatMap_iff.mpr
          (Exists.intro _ (And.intro htr_mem (by unfold l2uRulesFor; dsimp only; rw [ite_eq_right hne_b]; exact hr)))
        have hd1 := b2PairRules_derives (.orig G.start) (termIsoToL2U G) ((A :: A2 :: us2).map BinNT.orig)
          ((v0.take plen).map BinNT.orig ++ [BinNT.binY tail]) (by simpa only [List.length_map] using hge2)
          hlen_eq (fun r hr => hrule_f r (List.mem_append_left _ hr))
        have hd2 := Grammar.Derives.frame ((v0.take plen).map BinNT.orig |>.map (fun x => .nt (.orig x))) []
          (binChainL2U_derives (termIsoToL2U G) (BinNT.binY tail) tail ht_ne
            (fun r hr => hrule_f r (List.mem_append_right _ hr)))
        simp only [List.append_nil] at hd2
        rw [(by simp only [<- List.map_append, tail, List.take_append_drop] :
          ((v0.take plen).map BinNT.orig).map (fun x => (GSym.nt (.orig x) : GSym (B2NT (BinNT N)) T)) ++
            (tail.map BinNT.orig).map (fun x => .nt (.orig x)) =
          (v0.map BinNT.orig).map (fun x => .nt (.orig x)))] at hd2
        simpa only [TIsoRule.toGRule, hmap_nt] using
          RedStar.trans hd1 (by simpa only [List.map_append, List.map_cons, List.map_nil] using hd2)

/-- Language equivalence `L((termIsoToL2U G).toGrammar) = L(G.toGrammar)` whenever `G.IsNC`. -/
theorem termIsoToL2U_lang {N T : Type} [DecidableEq N] {G : TIsoGrammar N T} (hnc : G.IsNC)
    (w : List T) : (termIsoToL2U G).toGrammar.Lang w <-> G.toGrammar.Lang w := by
  constructor
  . intro h; suffices forall s, (termIsoToL2U G).toGrammar.Derives [.nt (.orig (.orig G.start))] s ->
        Exists fun bs : List (B2Block N T) =>
          s = bs.flatMap B2Block.toList /\ G.toGrammar.Derives [.nt G.start] (bs.flatMap B2Block.decode) by
      cases this (w.map GSym.tm) h with | intro bs hinfo =>
        unfold Grammar.Lang; rw [<- b2_decode_tm bs w hinfo.1.symm]; exact hinfo.2
    intro s hs; induction hs with
    | refl => exact Exists.intro [.atom (.nt (.orig G.start))] (And.intro rfl (RedStar.refl _))
    | tail _ hstep ih => cases ih with | intro bs hinfo => exact termIsoToL2U_step_sound hnc hinfo.1 hinfo.2 hstep
  . intro h; suffices forall x y, G.toGrammar.Derives x y ->
        (termIsoToL2U G).toGrammar.Derives (x.map liftIsoToL2USym) (y.map liftIsoToL2USym) by
      have h1 := this _ _ h; have hmap : (w.map (GSym.tm : T -> GSym N T)).map liftIsoToL2USym = w.map GSym.tm := by
        simp only [List.map_map]; apply List.map_congr_left; intro a _; rfl
      dsimp only [Grammar.Lang, L2UGrammar.toGrammar, termIsoToL2U, TIsoGrammar.toGrammar] at h1 |-
      simp only [List.map_cons, List.map_nil, liftIsoToL2USym, hmap] at h1; exact h1
    intro x y hxy; induction hxy with
    | refl => exact RedStar.refl _ | tail _ hstep ih => exact RedStar.trans ih (termIsoToL2U_step_enc hnc hstep)

/-! ## Section 2: Stage C - Constructive Unit-Rule Elimination (`L2UGrammar -> KNFGrammar`) -/

/-- One-step unit reachability relation `A ->_unit B` in an `L2UGrammar`. -/
def L2UUnitStep {N T : Type} (G : L2UGrammar N T) : N -> N -> Prop := fun A B => MemL (.unit A B) G.rules

/-- Reflexive-transitive unit reachability `A ->*_unit B`. -/
abbrev L2UUnitStar {N T : Type} (G : L2UGrammar N T) : N -> N -> Prop := RedStar (L2UUnitStep G)

/-- One BFS-style expansion step over unit productions in `G`. -/
def unitStepList {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (xs : List N) : List N :=
  dedup (xs ++ xs.flatMap (fun X => G.rules.filterMap (fun r =>
    match r with | .unit A B => if A = X then some B else none | _ => none)))

/-- `k`-step unit expansion starting from `[A]`. -/
def unitExpand {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) : Nat -> List N
  | 0 => [A] | k + 1 => unitStepList G (unitExpand G A k)

/-- Finite list of all nonterminals reachable from `A` via unit rules of `G`. -/
def unitReachList {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) : List N :=
  unitExpand G A (G.toGrammar.usedNTs.length + 1)

/-- If `MemL (.unit A B) G.rules`, then `A` and `B` lie in `G.toGrammar.usedNTs`. -/
theorem mem_usedNTs_of_unit {N T : Type} [DecidableEq N] {G : L2UGrammar N T} {A B : N}
    (hu : MemL (.unit A B) G.rules) : MemL A G.toGrammar.usedNTs /\ MemL B G.toGrammar.usedNTs := by
  have hgr : MemL (L2URule.unit A B : L2URule N T).toGRule G.toGrammar.rules :=
    List.mem_map.mpr (Exists.intro _ (And.intro hu rfl)); refine And.intro ?_ ?_
  . exact mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro _ (And.intro hgr
      (List.mem_append_left _ (by simp only [L2URule.toGRule, collectNTs]; exact List.mem_cons_self ..))))))
  . exact mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro _ (And.intro hgr
      (List.mem_append_right _ (by simp only [L2URule.toGRule, collectNTs]; exact List.mem_cons_self ..))))))

/-- Every `unitExpand G A k` is duplicate-free (`NoDup`). -/
theorem unitExpand_noDup {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) :
    forall k, NoDup (unitExpand G A k)
  | 0 => NoDup.cons (fun hm => by cases hm) NoDup.nil | _ + 1 => noDup_dedup _

/-- Every member of `unitExpand G A k` lies in `A :: G.toGrammar.usedNTs`. -/
theorem unitExpand_subset {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) :
    forall k x, MemL x (unitExpand G A k) -> MemL x (A :: G.toGrammar.usedNTs)
  | 0, x, hx => by simp only [unitExpand, List.mem_singleton] at hx; subst hx; exact List.mem_cons_self ..
  | k + 1, x, hx => by
    simp only [unitExpand, unitStepList, mem_dedup, List.mem_append, mem_flatMap_iff, List.mem_filterMap] at hx
    cases hx with
    | inl h1 => exact unitExpand_subset G A k x h1
    | inr h2 => cases h2 with | intro X hX => cases hX.2 with | intro r hr => cases r with
      | term _ _ | split _ _ _ | pair _ _ _ _ => cases hr.2
      | unit _ V =>
        dsimp only at hr
        exact List.mem_cons_of_mem _ (by rw [<- (ite_some_eq hr.2).2]; exact (mem_usedNTs_of_unit hr.1).2)

/-- Soundness of `unitExpand`: every element of `unitExpand G A k` satisfies `L2UUnitStar G A x`. -/
theorem unitExpand_sound {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) :
    forall k x, MemL x (unitExpand G A k) -> L2UUnitStar G A x
  | 0, x, hx => by simp only [unitExpand, List.mem_singleton] at hx; rw [hx]; exact RedStar.refl A
  | k + 1, x, hx => by
    simp only [unitExpand, unitStepList, mem_dedup, List.mem_append, mem_flatMap_iff, List.mem_filterMap] at hx
    cases hx with
    | inl h1 => exact unitExpand_sound G A k x h1
    | inr h2 => cases h2 with | intro X hX =>
      have hAX := unitExpand_sound G A k X hX.1
      cases hX.2 with | intro r hr => cases r with
      | term _ _ | split _ _ _ | pair _ _ _ _ => cases hr.2
      | unit U V => dsimp only at hr; cases ite_some_eq hr.2 with
        | intro hux hvx => subst hux hvx; exact RedStar.tail hAX hr.1

/-- Monotonicity of `unitExpand G A` in step count. -/
theorem unitExpand_mono {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) :
    forall {j k : Nat}, j <= k -> forall x, MemL x (unitExpand G A j) -> MemL x (unitExpand G A k)
  | _, _, hjk, _, hx => by
    induction hjk with | refl => exact hx | step _ ih => exact mem_dedup.mpr (List.mem_append_left _ ih)

/-- Either `unitExpand G A k` reaches a fixed point before step `n`, or its length grows by at least `n`. -/
theorem unitExpand_dichotomy {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (A : N) :
    forall n, (Exists fun j => j <= n /\
        forall X Y, MemL X (unitExpand G A j) -> MemL (.unit X Y) G.rules -> MemL Y (unitExpand G A j)) \/
      1 + n <= (unitExpand G A n).length
  | 0 => Or.inr (Nat.le_refl 1)
  | n + 1 => by
    cases unitExpand_dichotomy G A n with
    | inl h => exact match h with
      | Exists.intro j hj => Or.inl (Exists.intro j (And.intro (Nat.le_trans hj.1 (Nat.le_succ n)) hj.2))
    | inr hlen =>
      cases (inferInstance : Decidable (forall X, MemL X (unitExpand G A (n + 1)) -> MemL X (unitExpand G A n))) with
      | isTrue hclosed =>
        refine Or.inl (Exists.intro n (And.intro (Nat.le_succ n) (fun X Y hx hxy => hclosed Y ?_)))
        exact mem_dedup.mpr (List.mem_append_right _ (mem_flatMap_iff.mpr (Exists.intro X (And.intro hx
          (List.mem_filterMap.mpr (Exists.intro (.unit X Y) (And.intro hxy (by dsimp only; rw [ite_eq_left rfl]))))))))
      | isFalse hnot =>
        have hfind : forall (xs : List N), Not (forall w, MemL w xs -> MemL w (unitExpand G A n)) ->
            Exists fun w => MemL w xs /\ NotMemL w (unitExpand G A n) := fun xs hnx => by
          induction xs with | nil => exact absurd (fun _ h => by cases h) hnx | cons x xs ih =>
            cases (inferInstance : Decidable (MemL x (unitExpand G A n))) with
            | isFalse hxn => exact Exists.intro x (And.intro (List.mem_cons_self ..) hxn)
            | isTrue hxn => cases ih (fun hall => hnx (fun w hw =>
                (List.mem_cons.mp hw).elim (fun e => by rw [e]; exact hxn) (hall w))) with
              | intro w hw => exact Exists.intro w (And.intro (List.mem_cons_of_mem x hw.1) hw.2)
        cases hfind (unitExpand G A (n + 1)) hnot with
        | intro w hw => exact Or.inr (Nat.le_trans (Nat.succ_le_succ hlen) (noDup_length_le_subset
            (NoDup.cons hw.2 (unitExpand_noDup G A n)) fun z hz => (List.mem_cons.mp hz).elim
              (fun e => by rw [e]; exact hw.1) (unitExpand_mono G A (Nat.le_succ n) z)))

/-- Completeness of `unitReachList`: `L2UUnitStar G A B -> MemL B (unitReachList G A)`. -/
theorem unitReachList_complete {N T : Type} [DecidableEq N] {G : L2UGrammar N T} {A B : N}
    (h : L2UUnitStar G A B) : MemL B (unitReachList G A) := by
  let M := G.toGrammar.usedNTs.length + 1; have hbound : (unitExpand G A M).length <= M :=
    noDup_length_le_subset (unitExpand_noDup G A M) (unitExpand_subset G A M)
  cases unitExpand_dichotomy G A M with
  | inr hgrow =>
    rw [Nat.add_comm 1 M] at hgrow; exact absurd (Nat.le_trans hgrow hbound) (Nat.not_le_of_gt (Nat.lt_succ_self M))
  | inl hex => cases hex with | intro j hj =>
    have hmem_j : MemL B (unitExpand G A j) := by induction h with
      | refl => exact unitExpand_mono G A (Nat.zero_le j) A (List.mem_cons_self ..)
      | tail _ hstep ih => exact hj.2 _ _ ih hstep
    exact unitExpand_mono G A hj.1 B hmem_j

/-- Soundness of `unitReachList`: `MemL B (unitReachList G A) -> L2UUnitStar G A B`. -/
theorem unitReachList_sound {N T : Type} [DecidableEq N] {G : L2UGrammar N T} {A B : N}
    (h : MemL B (unitReachList G A)) : L2UUnitStar G A B := unitExpand_sound G A _ B h

/-- Stage C: eliminates unit rules constructively from an `L2UGrammar` into a `KNFGrammar`. -/
def len2UnitToKNF {N T : Type} [DecidableEq N] (G : L2UGrammar N T) : KNFGrammar N T where
  start := G.start; rules := G.toGrammar.usedNTs.flatMap (fun A => (unitReachList G A).flatMap (fun B =>
    G.rules.filterMap (fun r => match r with
      | .term B' a => if B' = B then some (.term A a) else none
      | .split B' C D => if B' = B then some (.split A C D) else none | _ => none))) ++
    G.rules.flatMap (fun r => match r with
      | .pair X Y C D => G.toGrammar.usedNTs.flatMap (fun A => if MemL X (unitReachList G A) then
          G.toGrammar.usedNTs.flatMap (fun B => if MemL Y (unitReachList G B) then [.binary A B C D] else []) else [])
      | _ => [])

/-- Lifting `L2UUnitStar G A B` into `G.toGrammar.Derives [.nt A] [.nt B]`. -/
theorem l2u_derives_of_unitStar {N T : Type} {G : L2UGrammar N T} {A B : N}
    (h : L2UUnitStar G A B) : G.toGrammar.Derives [.nt A] [.nt B] := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (l2u_step_of _ [] [] hs)

/-- Symbol-level unit-expansion relation for Stage C completeness. -/
def SymUnit {N T : Type} [DecidableEq N] (G : L2UGrammar N T) : GSym N T -> GSym N T -> Prop
  | .tm a, .tm b => a = b | .nt A, .nt B => MemL A G.toGrammar.usedNTs /\ L2UUnitStar G A B | _, _ => False

/-- Word-level unit-expansion relation for Stage C completeness. -/
inductive WordUnit {N T : Type} [DecidableEq N] (G : L2UGrammar N T) :
    List (GSym N T) -> List (GSym N T) -> Prop where
  | nil : WordUnit G [] []
  | cons {s t : GSym N T} {us vs : List (GSym N T)} :
      SymUnit G s t -> WordUnit G us vs -> WordUnit G (s :: us) (t :: vs)

/-- Concatenation preserves `WordUnit`. -/
theorem WordUnit.append {N T : Type} [DecidableEq N] {G : L2UGrammar N T}
    {u1 u2 v1 v2 : List (GSym N T)} (h1 : WordUnit G u1 v1) (h2 : WordUnit G u2 v2) :
    WordUnit G (u1 ++ u2) (v1 ++ v2) := by
  induction h1 with | nil => exact h2 | cons hs _ ih => exact WordUnit.cons hs ih

/-- Splits `WordUnit G u (v1 ++ v2)` along `v1` and `v2`. -/
theorem WordUnit.split_append {N T : Type} [DecidableEq N] {G : L2UGrammar N T} :
    forall {u v1 v2 : List (GSym N T)}, WordUnit G u (v1 ++ v2) ->
      Exists fun u1 => Exists fun u2 => u = u1 ++ u2 /\ WordUnit G u1 v1 /\ WordUnit G u2 v2
  | u, [], _, h => Exists.intro [] (Exists.intro u (And.intro rfl (And.intro WordUnit.nil h)))
  | _ :: _, _ :: _, _, WordUnit.cons hs ht => by
    cases WordUnit.split_append ht with | intro u1 h1 => cases h1 with | intro u2 h2 =>
      exact Exists.intro (_ :: u1) (Exists.intro u2
        (And.intro (by rw [h2.1]; rfl) (And.intro (WordUnit.cons hs h2.2.1) h2.2.2)))

/-- `WordUnit G u (w.map GSym.tm)` forces `u = w.map GSym.tm`. -/
theorem WordUnit.eq_tm {N T : Type} [DecidableEq N] {G : L2UGrammar N T} :
    forall {u : List (GSym N T)} {w : List T}, WordUnit G u (w.map GSym.tm) -> u = w.map GSym.tm
  | [], [], _ => rfl | .nt _ :: _, _ :: _, WordUnit.cons hs _ => by cases hs
  | .tm a :: _, _ :: _, WordUnit.cons hs ht => by
    dsimp only [SymUnit] at hs; subst hs; exact congrArg (List.cons (.tm a)) (WordUnit.eq_tm ht)

/-- Soundness single-step helper for `len2UnitToKNF`. -/
theorem len2UnitToKNF_step_sound {N T : Type} [DecidableEq N] {G : L2UGrammar N T}
    {u v : List (GSym N T)} (hs : (len2UnitToKNF G).toGrammar.Step u v) : G.toGrammar.Derives u v := by
  refine step_cases hs (fun gr pre suf hgr hu hv => ?_); subst hu hv; refine Grammar.Derives.frame pre suf ?_
  refine mem_map_elim hgr (fun kr hmem_kr hkr_eq => ?_); subst hkr_eq
  simp only [len2UnitToKNF, List.mem_append] at hmem_kr
  cases hmem_kr with
  | inl hts =>
    refine mem_flatMap_elim hts (fun A _ hA => mem_flatMap_elim hA (fun B hB1 hB2 => ?_))
    cases List.mem_filterMap.mp hB2 with | intro r hr =>
      have h1 := l2u_derives_of_unitStar (unitReachList_sound hB1)
      cases r with
      | unit _ _ => cases hr.2 | pair _ _ _ _ => cases hr.2
      | term B' a => dsimp only at hr; cases ite_some_eq hr.2 with
        | intro _ h => subst B'; subst h; exact RedStar.tail h1 (l2u_step_of _ [] [] hr.1)
      | split B' C D => dsimp only at hr; cases ite_some_eq hr.2 with
        | intro _ h => subst B'; subst h; exact RedStar.tail h1 (l2u_step_of _ [] [] hr.1)
  | inr hbin =>
    refine mem_flatMap_elim hbin (fun r hrm hr2 => ?_)
    cases r with
    | term _ _ => cases hr2 | unit _ _ => cases hr2 | split _ _ _ => cases hr2
    | pair X Y C D =>
      dsimp only at hr2; refine mem_flatMap_elim hr2 (fun A _ hA => ?_)
      cases ite_mem_iff hA with
      | intro hxa hA2 =>
        refine mem_flatMap_elim hA2 (fun B _ hB => ?_)
        cases ite_mem_iff hB with
        | intro hyb hB2 =>
          simp only [List.mem_singleton] at hB2; subst hB2
          have ha := Grammar.Derives.frame [] [.nt B] (l2u_derives_of_unitStar (unitReachList_sound hxa))
          have hb := Grammar.Derives.frame [.nt X] [] (l2u_derives_of_unitStar (unitReachList_sound hyb))
          simp only [List.nil_append, List.append_nil] at ha hb
          exact RedStar.tail (RedStar.trans ha hb) (l2u_step_of _ [] [] hrm)

/-- Completeness single-step helper for `len2UnitToKNF`. -/
theorem len2UnitToKNF_step_complete {N T : Type} [DecidableEq N] {G : L2UGrammar N T}
    {u y v : List (GSym N T)} (hwu : WordUnit G u y) (hs : G.toGrammar.Step y v) :
    Exists fun u' => (len2UnitToKNF G).toGrammar.Derives u u' /\ WordUnit G u' v := by
  refine step_cases hs (fun gr pre' suf' hgr hy hv => ?_); subst hv; rw [hy] at hwu
  cases WordUnit.split_append hwu with | intro _ hsp1 => cases hsp1 with | intro suf hsp2 =>
    cases WordUnit.split_append hsp2.2.1 with | intro pre hsp3 => cases hsp3 with | intro w_lhs hlhs =>
      have hpre_wu := hlhs.2.1; have hlhs_wu := hlhs.2.2; have hsuf_wu := hsp2.2.2
      have hu_eq : u = pre ++ w_lhs ++ suf := by rw [hsp2.1, hlhs.1]
      refine mem_map_elim hgr (fun r hr_mem hr_eq => ?_); subst hr_eq
      have hmem_rhs : forall (r0 : L2URule N T) (C D : N), MemL r0 G.rules ->
          r0.toGRule.rhs = [.nt C, .nt D] -> MemL C G.toGrammar.usedNTs /\ MemL D G.toGrammar.usedNTs :=
        fun r0 C D hr0 hreq => by
          have hgr0 : MemL r0.toGRule G.toGrammar.rules := List.mem_map.mpr (Exists.intro _ (And.intro hr0 rfl))
          exact And.intro (mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro _
            (And.intro hgr0 (List.mem_append_right _ (by rw [hreq]; exact List.mem_cons_self ..)))))))
            (mem_dedup.mpr (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro _ (And.intro hgr0
              (List.mem_append_right _ (by rw [hreq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
      have hwu2 : forall (C D : N), MemL C G.toGrammar.usedNTs /\ MemL D G.toGrammar.usedNTs ->
          WordUnit G (pre ++ [.nt C, .nt D] ++ suf) (pre' ++ [.nt C, .nt D] ++ suf') := fun C D hCD =>
        WordUnit.append (WordUnit.append hpre_wu
          (WordUnit.cons (by dsimp only [SymUnit]; exact And.intro hCD.1 (RedStar.refl C))
            (WordUnit.cons (by dsimp only [SymUnit]; exact And.intro hCD.2 (RedStar.refl D)) WordUnit.nil))) hsuf_wu
      have mk_ts : forall (r0 : L2URule N T) (A X : N) (kr0 : KRule N T), MemL r0 G.rules ->
          MemL A G.toGrammar.usedNTs -> L2UUnitStar G A X -> (match r0 with
            | .term B' a => if B' = X then some (.term A a) else none
            | .split B' C D => if B' = X then some (.split A C D) else none | _ => none) = some kr0 ->
          MemL kr0 (len2UnitToKNF G).rules := fun r0 A X kr0 hr0 hA hAX hmt => List.mem_append_left _
        (mem_flatMap_iff.mpr (Exists.intro A (And.intro hA (mem_flatMap_iff.mpr (Exists.intro X
          (And.intro (unitReachList_complete hAX) (List.mem_filterMap.mpr (Exists.intro r0 (And.intro hr0 hmt)))))))))
      cases r with
      | term X a => cases hlhs_wu with | cons hsym hnil =>
        cases hnil; rename_i sa; cases sa with
        | tm _ => cases hsym
        | nt A =>
          exact Exists.intro (pre ++ [.tm a] ++ suf) (And.intro (RedStar.single (by
            rw [hu_eq]; exact knf_step_of _ pre suf
              (mk_ts (.term X a) A X _ hr_mem hsym.1 hsym.2 (by dsimp only; rw [ite_eq_left rfl]))))
            (WordUnit.append (WordUnit.append hpre_wu (WordUnit.cons (by dsimp only [SymUnit]) WordUnit.nil)) hsuf_wu))
      | unit X Y => cases hlhs_wu with | cons hsym hnil =>
        cases hnil; rename_i sa; cases sa with
        | tm _ => cases hsym
        | nt _ =>
          exact Exists.intro u (And.intro (RedStar.refl _) (by
            rw [hu_eq]; exact WordUnit.append (WordUnit.append hpre_wu (WordUnit.cons (by
              dsimp only [SymUnit]; exact And.intro hsym.1 (RedStar.tail hsym.2 hr_mem)) WordUnit.nil)) hsuf_wu))
      | split X C D => cases hlhs_wu with | cons hsym hnil =>
        cases hnil; rename_i sa; cases sa with
        | tm _ => cases hsym
        | nt A =>
          exact Exists.intro (pre ++ [.nt C, .nt D] ++ suf) (And.intro (RedStar.single (by
            rw [hu_eq]; exact knf_step_of _ pre suf
              (mk_ts (.split X C D) A X _ hr_mem hsym.1 hsym.2 (by dsimp only; rw [ite_eq_left rfl]))))
            (hwu2 C D (hmem_rhs (.split X C D) C D hr_mem rfl)))
      | pair X Y C D => cases hlhs_wu with | cons hsym1 htail => cases htail with | cons hsym2 hnil =>
        cases hnil; rename_i sa sb
        cases sa with | tm _ => cases hsym1 | nt A => cases sb with | tm _ => cases hsym2 | nt B =>
          have hkr : MemL (KRule.binary A B C D) (len2UnitToKNF G).rules := List.mem_append_right _ (mem_flatMap_iff.mpr
            (Exists.intro (.pair X Y C D) (And.intro hr_mem (mem_flatMap_iff.mpr (Exists.intro A (And.intro hsym1.1
              (by rw [ite_eq_left (unitReachList_complete hsym1.2)]; exact mem_flatMap_iff.mpr (Exists.intro B
                (And.intro hsym2.1 (by
                  rw [ite_eq_left (unitReachList_complete hsym2.2)]; exact List.mem_cons_self ..))))))))))
          exact Exists.intro (pre ++ [.nt C, .nt D] ++ suf) (And.intro
            (RedStar.single (by rw [hu_eq]; exact knf_step_of _ pre suf hkr))
            (hwu2 C D (hmem_rhs (.pair X Y C D) C D hr_mem rfl)))

/-- Language equivalence `L((len2UnitToKNF G).toGrammar) = L(G.toGrammar)`. -/
theorem len2UnitToKNF_lang {N T : Type} [DecidableEq N] (G : L2UGrammar N T) (w : List T) :
    (len2UnitToKNF G).toGrammar.Lang w <-> G.toGrammar.Lang w := by
  constructor
  . intro h; suffices forall x y, (len2UnitToKNF G).toGrammar.Derives x y -> G.toGrammar.Derives x y from this _ _ h
    intro x y hxy; induction hxy with
    | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.trans ih (len2UnitToKNF_step_sound hs)
  . intro h; suffices forall v, G.toGrammar.Derives [.nt G.start] v ->
        Exists fun u => (len2UnitToKNF G).toGrammar.Derives [.nt G.start] u /\ WordUnit G u v by
      cases this (w.map GSym.tm) h with | intro u hu => rw [WordUnit.eq_tm hu.2] at hu; exact hu.1
    intro v hv; induction hv with
    | refl => exact Exists.intro [.nt G.start] (And.intro (RedStar.refl _)
        (WordUnit.cons (And.intro G.toGrammar.start_mem_usedNTs (RedStar.refl G.start)) WordUnit.nil))
    | tail _ hstep ih => cases ih with | intro u hu => cases len2UnitToKNF_step_complete hu.2 hstep with
      | intro u' hu' => exact Exists.intro u' (And.intro (RedStar.trans hu.1 hu'.1) hu'.2)

/-- Helper: `pre ++ [x, y] ++ suf = [z]` is impossible. -/
theorem list_app_pair_ne_singleton {alpha : Type} {pre suf : List alpha} {x y z : alpha}
    (h : pre ++ [x, y] ++ suf = [z]) : False := by
  cases pre with | nil => cases h | cons _ t => injection h with _ h2; cases t <;> cases h2

/-- Helper: if `pre ++ [x] ++ suf = [z]`, then `pre = []`, `suf = []`, and `x = z`. -/
theorem list_app_singleton_eq {alpha : Type} {pre suf : List alpha} {x z : alpha}
    (h : pre ++ [x] ++ suf = [z]) : pre = [] /\ suf = [] /\ x = z := by
  cases pre with
  | cons _ t => injection h with _ h2; cases t <;> cases h2
  | nil => cases suf with
    | cons _ _ => injection h with _ h2; cases h2
    | nil => simp only [List.nil_append, List.append_nil, List.cons.injEq] at h; exact And.intro rfl (And.intro rfl h.1)

/-- Every `KNFGrammar` derivation ending at `[.nt A]` must start at `[.nt A]`. -/
theorem knf_derives_nt_eq {N T : Type} {G : KNFGrammar N T} {u : List (GSym N T)} {A : N}
    (h : G.toGrammar.Derives u [.nt A]) : u = [.nt A] := by
  suffices forall z, G.toGrammar.Derives u z -> z = [.nt A] -> u = [.nt A] from this [.nt A] h rfl
  intro z hz heq; induction hz with | refl => exact heq | tail _ hstep _ =>
    subst heq; refine step_cases hstep (fun r pre suf hr _ he => mem_map_elim hr (fun kr _ hkr_eq => ?_))
    rw [<- hkr_eq] at he; cases kr with
    | binary _ _ _ _ | split _ _ _ => exact absurd he.symm list_app_pair_ne_singleton
    | term _ _ => cases (list_app_singleton_eq he.symm).2.2

/-- Decidable characterization of length-1 terminal words in a `KNFGrammar`. -/
theorem knf_singleton_mem_iff {N T : Type} (G : KNFGrammar N T) (a : T) :
    G.toGrammar.Lang [a] <-> MemL (.term G.start a) G.rules := by
  constructor
  . intro h; cases h with | @tail y _ hy hstep =>
      refine step_cases hstep (fun r pre suf hr hy_eq he => mem_map_elim hr (fun kr hkr_mem hkr_eq => ?_))
      rw [<- hkr_eq] at hy_eq he; cases kr with
      | binary _ _ _ _ | split _ _ _ => exact absurd he.symm list_app_pair_ne_singleton
      | term A b =>
        have hsp := list_app_singleton_eq he.symm; injection hsp.2.2 with hba; subst hba
        rw [(by rw [hy_eq, hsp.1, hsp.2.1]; rfl : y = [.nt A])] at hy
        have hs := knf_derives_nt_eq hy; injection hs with hs1; injection hs1 with hSA
        dsimp only [KNFGrammar.toGrammar] at hSA; subst hSA; exact hkr_mem
  . intro hm; exact RedStar.single (knf_step_of _ [] [] hm)

/-- Decidable characterization of 2-symbol first steps from `[.nt G.start]` in a `KNFGrammar`. -/
theorem knf_len2_step_iff {N T : Type} (G : KNFGrammar N T) (x y : GSym N T) :
    G.toGrammar.Step [.nt G.start] [x, y] <->
      Exists fun B => Exists fun C => x = .nt B /\ y = .nt C /\ MemL (.split G.start B C) G.rules := by
  constructor
  . intro h; refine step_cases h (fun r pre suf hr hlhs hrhs => mem_map_elim hr (fun kr hkr_mem hkr_eq => ?_))
    rw [<- hkr_eq] at hlhs hrhs; cases kr with
    | binary _ _ _ _ => exact absurd hlhs.symm list_app_pair_ne_singleton
    | term _ _ => have hsp := list_app_singleton_eq hlhs.symm; rw [hsp.1, hsp.2.1] at hrhs; cases hrhs
    | split A B C =>
      have hsp := list_app_singleton_eq hlhs.symm; injection hsp.2.2 with hSA; subst hSA
      rw [hsp.1, hsp.2.1] at hrhs; injection hrhs with h1 h2; injection h2 with h2' _
      exact Exists.intro B (Exists.intro C (And.intro h1 (And.intro h2' hkr_mem)))
  . intro hex; cases hex with | intro B h1 => cases h1 with | intro C h2 =>
      have hxb := h2.1; have hyc := h2.2.1; subst hxb hyc; exact knf_step_of _ [] [] h2.2.2

/-! ## Section 3: Kuroda-to-CSG Back-Translation (`KNFGrammar -> IsCSG`) and Lemma 1 -/

/-- Nonterminals for the 4-rule context-sensitive simulation of `AB -> CD`. -/
inductive CSym (N : Type) : Type where
  | orig : N -> CSym N | mid1 : N -> N -> N -> N -> CSym N | mid2 : N -> N -> N -> N -> CSym N
  deriving DecidableEq, Repr

/-- Translates one `KRule` into context-sensitive `GRule`s over `CSym N`. -/
def csgRulesFor {N T : Type} : KRule N T -> List (GRule (CSym N) T)
  | .term A a => [{ lhs := [.nt (.orig A)], rhs := [.tm a] }]
  | .split A B C => [{ lhs := [.nt (.orig A)], rhs := [.nt (.orig B), .nt (.orig C)] }]
  | .binary A B C D =>
    [ { lhs := [.nt (.orig A), .nt (.orig B)], rhs := [.nt (.mid1 A B C D), .nt (.orig B)] },
      { lhs := [.nt (.mid1 A B C D), .nt (.orig B)], rhs := [.nt (.mid1 A B C D), .nt (.mid2 A B C D)] },
      { lhs := [.nt (.mid1 A B C D), .nt (.mid2 A B C D)], rhs := [.nt (.orig C), .nt (.mid2 A B C D)] },
      { lhs := [.nt (.orig C), .nt (.mid2 A B C D)], rhs := [.nt (.orig C), .nt (.orig D)] } ]

/-- Converts a `KNFGrammar` into an equivalent context-sensitive `Grammar`. -/
def knfToCSG {N T : Type} (G : KNFGrammar N T) : Grammar (CSym N) T where
  start := .orig G.start; rules := G.rules.flatMap csgRulesFor

/-- Every rule emitted by `knfToCSG G` satisfies `GRule.IsCS`. -/
theorem knfToCSG_isCSG {N T : Type} (G : KNFGrammar N T) : (knfToCSG G).IsCSG := by
  intro r hr; refine mem_flatMap_elim hr (fun kr _ hmem => ?_)
  have mk_cs : forall u v (A : CSym N) (y : List (GSym (CSym N) T)), Ne y [] ->
      r = { lhs := u ++ [.nt A] ++ v, rhs := u ++ y ++ v } -> r.IsCS := fun u v A y hne he => by
    subst he
    exact Exists.intro u (Exists.intro A (Exists.intro v (Exists.intro y (And.intro hne (And.intro rfl rfl)))))
  cases kr with
  | term A a =>
    simp only [csgRulesFor, List.mem_singleton] at hmem; exact mk_cs [] [] (.orig A) [.tm a] (fun h => by cases h) hmem
  | split A B C =>
    simp only [csgRulesFor, List.mem_singleton] at hmem
    exact mk_cs [] [] (.orig A) [.nt (.orig B), .nt (.orig C)] (fun h => by cases h) hmem
  | binary A B C D => dsimp only [MemL, csgRulesFor] at hmem; cases hmem with
    | head => exact mk_cs [] [.nt (.orig B)] (.orig A) [.nt (.mid1 A B C D)] (fun h => by cases h) rfl
    | tail _ h2 => cases h2 with
      | head => exact mk_cs [.nt (.mid1 A B C D)] [] (.orig B) [.nt (.mid2 A B C D)] (fun h => by cases h) rfl
      | tail _ h3 => cases h3 with
        | head => exact mk_cs [] [.nt (.mid2 A B C D)] (.mid1 A B C D) [.nt (.orig C)] (fun h => by cases h) rfl
        | tail _ h4 => cases h4 with
          | head => exact mk_cs [.nt (.orig C)] [] (.mid2 A B C D) [.nt (.orig D)] (fun h => by cases h) rfl
          | tail _ h5 => cases h5

/-- Symbol-level fallback decoder for `GSym (CSym N) T`. -/
def decCSym {N T : Type} : GSym (CSym N) T -> GSym N T
  | .nt (.orig A) => .nt A | .nt (.mid1 A _ _ _) => .nt A | .nt (.mid2 _ _ _ D) => .nt D | .tm a => .tm a

/-- Local 2-symbol window decoder decoding adjacent `(mid1 p, mid2 p)` to `[nt C, nt D]`. -/
def decCWin {N T : Type} [DecidableEq N] : List (GSym (CSym N) T) -> List (GSym N T)
  | [] => []
  | .nt (.mid1 A B C D) :: .nt (.mid2 A' B' C' D') :: rest =>
    if (A, B, C, D) = (A', B', C', D') then .nt C :: .nt D :: decCWin rest
    else .nt A :: decCWin (.nt (.mid2 A' B' C' D') :: rest)
  | s :: rest => decCSym s :: decCWin rest

/-- Predicate saying `ys` does not start with a `CSym.mid2` symbol. -/
def NotStartsMid2 {N T : Type} (ys : List (GSym (CSym N) T)) : Prop :=
  forall q A B C D, ys = .nt (.mid2 A B C D) :: q -> False

/-- Predicate saying `xs` does not end with a `CSym.mid1` symbol. -/
def NotEndsMid1 {N T : Type} (xs : List (GSym (CSym N) T)) : Prop :=
  forall p A B C D, xs = p ++ [.nt (.mid1 A B C D)] -> False

/-- `decCWin` distributes over `xs ++ ys` whenever `NotStartsMid2 ys` or `NotEndsMid1 xs`. -/
theorem decCWin_append {N T : Type} [DecidableEq N] :
    forall (xs ys : List (GSym (CSym N) T)), (NotStartsMid2 ys \/ NotEndsMid1 xs) ->
      decCWin (xs ++ ys) = decCWin xs ++ decCWin ys
  | [], _, _ => rfl
  | [x], ys, h => by
    cases x with | tm _ => rfl | nt s => cases s with | orig _ => rfl | mid2 _ _ _ _ => rfl | mid1 A B C D =>
      cases h with | inr hxs => exact absurd rfl (hxs [] A B C D) | inl hys =>
        cases ys with | nil => rfl | cons y ys' => cases y with | tm _ => rfl | nt sy => cases sy with
          | orig _ => rfl | mid1 _ _ _ _ => rfl | mid2 A' B' C' D' => exact absurd rfl (hys ys' A' B' C' D')
  | x1 :: x2 :: xs', ys, h => by
    have ih1 := decCWin_append (x2 :: xs') ys
      (h.elim Or.inl (fun hxs => Or.inr (fun p A B C D he => hxs (x1 :: p) A B C D (by rw [he]; rfl))))
    have ih0 := decCWin_append xs' ys
      (h.elim Or.inl (fun hxs => Or.inr (fun p A B C D he => hxs (x1 :: x2 :: p) A B C D (by rw [he]; rfl))))
    cases x1 with
    | tm _ => simp only [List.cons_append, decCWin]; exact congrArg (List.cons _) ih1
    | nt s1 => cases s1 with
      | orig _ | mid2 _ _ _ _ => simp only [List.cons_append, decCWin]; exact congrArg (List.cons _) ih1
      | mid1 A B C D => cases x2 with
        | tm _ => simp only [List.cons_append, decCWin]; exact congrArg (List.cons _) ih1
        | nt s2 => cases s2 with
          | orig _ | mid1 _ _ _ _ => simp only [List.cons_append, decCWin]; exact congrArg (List.cons _) ih1
          | mid2 A' B' C' D' => simp only [List.cons_append, decCWin]; cases
              (inferInstance : Decidable ((A, B, C, D) = (A', B', C', D'))) with
            | isTrue he => rw [ite_eq_left he, ite_eq_left he, ih0]; simp only [List.cons_append]
            | isFalse he =>
              rw [ite_eq_right he, ite_eq_right he]
              simpa only [decCWin, List.cons_append] using congrArg (List.cons (GSym.nt A)) ih1
termination_by xs _ _ => xs.length

/-- Helper: distributes `decCWin` across `pre ++ l ++ suf` when `l` and `r'` do not boundary-merge. -/
theorem knfToCSG_step_dec {N T : Type} [DecidableEq N] {G : KNFGrammar N T}
    {pre l r' suf : List (GSym (CSym N) T)} (hl_ne : Ne l []) (hr_ne : Ne r' [])
    (hns1 : NotStartsMid2 l) (hne1 : NotEndsMid1 l) (hns2 : NotStartsMid2 r') (hne2 : NotEndsMid1 r')
    (hact : decCWin l = decCWin r' \/ G.toGrammar.Step (decCWin l) (decCWin r')) :
    G.toGrammar.Derives (decCWin (pre ++ l ++ suf)) (decCWin (pre ++ r' ++ suf)) := by
  have hns_l : NotStartsMid2 (l ++ suf) := fun q A B C D he => by
    cases l with | nil => exact absurd rfl hl_ne | cons _ _ =>
      rw [List.cons_append] at he; injection he with hz _; exact hns1 _ A B C D (by rw [hz])
  have hns_r : NotStartsMid2 (r' ++ suf) := fun q A B C D he => by
    cases r' with | nil => exact absurd rfl hr_ne | cons _ _ =>
      rw [List.cons_append] at he; injection he with hz _; exact hns2 _ A B C D (by rw [hz])
  rw [List.append_assoc pre l suf, decCWin_append pre (l ++ suf) (Or.inl hns_l),
    decCWin_append l suf (Or.inr hne1), <- List.append_assoc, List.append_assoc pre r' suf,
    decCWin_append pre (r' ++ suf) (Or.inl hns_r), decCWin_append r' suf (Or.inr hne2), <- List.append_assoc]
  cases hact with
  | inl heq => rw [heq]; exact RedStar.refl _
  | inr hs => exact RedStar.single (Grammar.Step.frame (decCWin pre) (decCWin suf) hs)

/-- Lifts a 2-symbol CSG step through `decCWin` when `mid1`/`mid2` boundary collisions are impossible. -/
private theorem knfToCSG_step2 {N T : Type} [DecidableEq N] {G : KNFGrammar N T}
    {pre suf : List (GSym (CSym N) T)} {x1 x2 y1 y2 : GSym (CSym N) T}
    (hact : decCWin [x1, x2] = decCWin [y1, y2] \/ G.toGrammar.Step (decCWin [x1, x2]) (decCWin [y1, y2]))
    (hx1 : forall a b c d, x1 = .nt (.mid2 a b c d) -> False := by intro _ _ _ _ e; cases e)
    (hx2 : forall a b c d, x2 = .nt (.mid1 a b c d) -> False := by intro _ _ _ _ e; cases e)
    (hy1 : forall a b c d, y1 = .nt (.mid2 a b c d) -> False := by intro _ _ _ _ e; cases e)
    (hy2 : forall a b c d, y2 = .nt (.mid1 a b c d) -> False := by intro _ _ _ _ e; cases e) :
    G.toGrammar.Derives (decCWin (pre ++ [x1, x2] ++ suf)) (decCWin (pre ++ [y1, y2] ++ suf)) := by
  have hns : forall {a b : GSym (CSym N) T},
      (forall x y z w, a = .nt (.mid2 x y z w) -> False) -> NotStartsMid2 [a, b] :=
    fun h _ _ _ _ _ e => h _ _ _ _ (by injection e)
  have hne : forall {a b : GSym (CSym N) T},
      (forall x y z w, b = .nt (.mid1 x y z w) -> False) -> NotEndsMid1 [a, b] :=
    fun h p _ _ _ _ e => by cases p with | nil => cases e | cons _ p' =>
      cases p' with | nil => injection e with _ e2; exact h _ _ _ _ (by injection e2) | cons _ q => cases q <;> cases e
  exact knfToCSG_step_dec (by intro e; cases e) (by intro e; cases e) (hns hx1) (hne hx2) (hns hy1) (hne hy2) hact

/-- Language equivalence `L(knfToCSG G) = L(G.toGrammar)`. -/
theorem knfToCSG_lang {N T : Type} [DecidableEq N] (G : KNFGrammar N T) (w : List T) :
    (knfToCSG G).Lang w <-> G.toGrammar.Lang w := by
  constructor
  . intro h; suffices forall u v, (knfToCSG G).Derives u v -> G.toGrammar.Derives (decCWin u) (decCWin v) by
      have h1 := this _ _ h
      have htm : forall ws : List T, decCWin (ws.map (GSym.tm : T -> GSym (CSym N) T)) = ws.map GSym.tm := fun ws => by
        induction ws with | nil => rfl | cons _ _ ih => simp only [List.map_cons, decCWin, decCSym, ih]
      dsimp only [Grammar.Lang, knfToCSG, KNFGrammar.toGrammar] at h1 |-
      simp only [decCWin, decCSym, htm w] at h1; exact h1
    intro u v huv; induction huv with | refl => exact RedStar.refl _ | tail _ hstep ih =>
      refine step_cases hstep (fun r pre suf hr hu hv => ?_); subst hu hv
      refine mem_flatMap_elim hr (fun kr hkr_m hmem => ?_)
      have hcs1 : forall (A : N) (ys : List (GSym (CSym N) T)),
          r = { lhs := [.nt (.orig A)], rhs := ys } -> Ne ys [] -> NotEndsMid1 ys -> NotStartsMid2 ys ->
          G.toGrammar.Step (decCWin [.nt (.orig A)]) (decCWin ys) ->
          G.toGrammar.Derives (decCWin (pre ++ r.lhs ++ suf)) (decCWin (pre ++ r.rhs ++ suf)) :=
        fun A ys he hys hne_y hns_y hs => by
          subst he; exact knfToCSG_step_dec (fun e => by cases e) hys (fun _ _ _ _ _ eq => by cases eq)
            (fun p _ _ _ _ ep => by cases p with | nil => cases ep | cons _ q => cases q <;> cases ep)
            hns_y hne_y (Or.inr hs)
      cases kr with
      | term A a =>
        simp only [csgRulesFor, List.mem_singleton] at hmem; exact RedStar.trans ih (hcs1 A [.tm a] hmem
          (fun e => by cases e)
          (fun p _ _ _ _ ep => by cases p with | nil => cases ep | cons _ q => cases q <;> cases ep)
          (fun _ _ _ _ _ e => by cases e) (knf_step_of _ [] [] hkr_m))
      | split A B C =>
        simp only [csgRulesFor, List.mem_singleton] at hmem; exact RedStar.trans ih (hcs1 A
          [.nt (.orig B), .nt (.orig C)] hmem (fun e => by cases e) (fun p _ _ _ _ ep => by cases p with
            | nil => cases ep | cons _ q => cases q with | nil => cases ep | cons _ r => cases r <;> cases ep)
          (fun _ _ _ _ _ e => by cases e) (knf_step_of _ [] [] hkr_m))
      | binary A B C D =>
        have hs_bin : G.toGrammar.Step (decCWin [.nt (.mid1 A B C D), .nt (.orig B)])
            (decCWin [.nt (.mid1 A B C D), .nt (.mid2 A B C D)]) := by
          have hs := knf_step_of (.binary A B C D) ([] : List (GSym N T)) [] hkr_m
          simp only [KRule.toGRule, List.nil_append, List.append_nil] at hs; dsimp only [decCWin]
          rw [ite_eq_left rfl]; exact hs
        dsimp only [MemL, csgRulesFor] at hmem; cases hmem with
        | head => exact RedStar.trans ih (knfToCSG_step2 (Or.inl rfl))
        | tail _ h2 => cases h2 with
          | head => exact RedStar.trans ih (knfToCSG_step2 (Or.inr hs_bin))
          | tail _ h3 => cases h3 with
            | head =>
              exact RedStar.trans ih (knfToCSG_step2
                (Or.inl (by dsimp only [decCWin]; rw [ite_eq_left rfl]; rfl)))
            | tail _ h4 => cases h4 with
              | head => exact RedStar.trans ih (knfToCSG_step2 (Or.inl rfl)) | tail _ h5 => cases h5
  . intro h; let liftC : GSym N T -> GSym (CSym N) T := fun | .nt x => .nt (.orig x) | .tm a => .tm a
    suffices forall u v, G.toGrammar.Derives u v -> (knfToCSG G).Derives (u.map liftC) (v.map liftC) by
      have h1 := this _ _ h; have htm : (w.map (GSym.tm : T -> GSym N T)).map liftC = w.map GSym.tm := by
        simp only [List.map_map]; apply List.map_congr_left; intro a _; rfl
      dsimp only [Grammar.Lang, knfToCSG, KNFGrammar.toGrammar] at h1 |-
      simp only [List.map_cons, List.map_nil, liftC, htm] at h1; exact h1
    intro u v huv; induction huv with | refl => exact RedStar.refl _ | tail _ hstep ih =>
      refine step_cases hstep (fun gr pre suf hr hu hv => ?_); subst hu hv; simp only [List.map_append] at ih |-
      refine RedStar.trans ih (Grammar.Derives.frame (pre.map liftC) (suf.map liftC) ?_)
      refine mem_map_elim hr (fun kr hm hkr_eq => ?_); subst hkr_eq
      have cs : forall gr0 : GRule (CSym N) T, MemL gr0 (csgRulesFor kr) -> (knfToCSG G).Step gr0.lhs gr0.rhs :=
        fun gr0 h0 => Exists.intro gr0 (Exists.intro [] (Exists.intro [] (And.intro (mem_flatMap_iff.mpr
          (Exists.intro kr (And.intro hm h0))) (And.intro (by simp only [List.nil_append, List.append_nil])
            (by simp only [List.nil_append, List.append_nil])))))
      cases kr with
      | term _ _ => exact RedStar.single (cs _ (List.mem_cons_self ..))
      | split _ _ _ => exact RedStar.single (cs _ (List.mem_cons_self ..))
      | binary _ _ _ _ => exact RedStar.head (cs _ (List.mem_cons_self ..)) (RedStar.head
          (cs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (RedStar.head (cs _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (RedStar.single (cs _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))

/-- Every `KNFGrammar` is automatically a noncontracting grammar (`IsNCG`). -/
theorem knf_isNCG {N T : Type} (G : KNFGrammar N T) : G.toGrammar.IsNCG := by
  intro r hr; refine mem_map_elim hr (fun kr _ hkr_eq => ?_); rw [<- hkr_eq]; cases kr with
  | binary A _ _ _ =>
    exact And.intro (Exists.intro A (List.mem_cons_self ..)) (And.intro (Nat.le_succ 1) (Nat.le_refl 2))
  | split A _ _ =>
    exact And.intro (Exists.intro A (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) (Nat.le_succ 1))
  | term A _ => exact And.intro (Exists.intro A (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) (Nat.le_refl 1))

/-- Every noncontracting grammar has an equivalent strict Kuroda normal form grammar. -/
def ncgToKNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : Grammar N T) :
    KNFGrammar (B2NT (BinNT (IsoNT N T))) T := len2UnitToKNF (termIsoToL2U (ncgToTermIso G))

/-- Language equivalence `L((ncgToKNF G).toGrammar) = L(G)` whenever `G.IsNCG`. -/
theorem ncgToKNF_lang {N T : Type} [DecidableEq N] [DecidableEq T] {G : Grammar N T} (hnc : G.IsNCG) (w : List T) :
    (ncgToKNF G).toGrammar.Lang w <-> G.Lang w :=
  Iff.trans (len2UnitToKNF_lang (termIsoToL2U (ncgToTermIso G)) w)
    (Iff.trans (termIsoToL2U_lang (ncgToTermIso_isNC hnc) w) (ncgToTermIso_lang G w))

end PNP.MasopustT08
