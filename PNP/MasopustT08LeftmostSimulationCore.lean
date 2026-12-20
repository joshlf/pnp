/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MasopustT08LeftmostCompletenessCore

/-!
# Leftmost Propagating Scattered Context Soundness (Masopust-Techet 2008)

Formalizes the soundness direction `(masopustPSCG G).langLM w -> G.toGrammar.Lang w` and full
language equivalence `masopustPSCG_lang` for the Masopust and Techet (2008) Theorem 1 construction.

## Main Components

1. **Reachable State Invariant:** `SimInv`, `dead_of_no_markers`, `dead_of_hat_before_sep`.
2. **Step Preservation & Soundness:** `SimInv_step`, `masopustPSCG_sound`, and `masopustPSCG_lang`.
-/

set_option autoImplicit false

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

/-! ## Section 3: Soundness (`(masopustPSCG G).langLM w -> G.toGrammar.Lang w`) -/

/-- Encodes mixed Phase-4 symbols (`Sum.inl (n1)` or `Sum.inr c`) into `GSym (BarNT N T) T`. -/
def encMixed {N T : Type} : Sum (N1Sym N T) T -> GSym (BarNT N T) T
  | .inl x => .nt (.n1 x) | .inr c => .tm c

/-- Decodes mixed Phase-4 symbols back into `GSym N T`. -/
def decMixed {N T : Type} : Sum (N1Sym N T) T -> GSym N T
  | .inl (.nt A) => .nt A | .inl (.bar c) => .tm c | .inr c => .tm c

/-- Converts `GSym N T` into a wrapped `Sum (N1Sym N T) T` entry. -/
def mixedOfSym {N T : Type} (s : GSym N T) : Sum (N1Sym N T) T := .inl (alphaSym s)

/-- Splits `xs.map encMixed = g1 ++ [.nt (.n1 y)] ++ g2` into `xs = xs1 ++ [.inl y] ++ xs2`. -/
theorem split_encMixed_n1 {N T : Type} {xs : List (Sum (N1Sym N T) T)} {g1 g2 : List (GSym (BarNT N T) T)}
    {y : N1Sym N T} (h : xs.map encMixed = g1 ++ [.nt (.n1 y)] ++ g2) :
    Exists fun xs1 => Exists fun xs2 =>
      xs = xs1 ++ [.inl y] ++ xs2 /\ g1 = xs1.map encMixed /\ g2 = xs2.map encMixed := by
  cases split_map_eq encMixed h with
  | intro xs1 h1 => cases h1 with | intro a h2 => cases h2 with | intro xs2 h3 =>
    cases a with
    | inr _ => cases h3.2.2.1
    | inl z =>
      injection h3.2.2.1 with e1; injection e1 with e2; subst e2
      exact Exists.intro xs1 (Exists.intro xs2 (And.intro h3.1 (And.intro h3.2.1 h3.2.2.2)))

/-- `mixed.map (decMixed . mixedOfSym)` equals the original list, and `encMixed . mixedOfSym = alphaG`. -/
theorem map_mixedOfSym_spec {N T : Type} : forall (xs : List (GSym N T)),
    (xs.map mixedOfSym).map decMixed = xs /\ (xs.map mixedOfSym).map encMixed = xs.map alphaG
  | [] => And.intro rfl rfl
  | x :: xs => by
    have ih := map_mixedOfSym_spec xs
    have hd1 : decMixed (mixedOfSym x) = x := by cases x <;> rfl
    have hd2 : encMixed (mixedOfSym x) = alphaG x := by cases x <;> rfl
    exact And.intro (by simp only [List.map_cons, hd1, ih.1]) (by simp only [List.map_cons, hd2, ih.2])

/-- Either every element of `xs : List (Sum A B)` is `Sum.inr`, or some element is `Sum.inl`. -/
theorem sum_list_all_inr_or_exists_inl {A B : Type} :
    forall (xs : List (Sum A B)),
      (Exists fun bs : List B => xs = bs.map Sum.inr) \/ (Exists fun a => MemL (Sum.inl a) xs)
  | [] => Or.inl (Exists.intro [] rfl)
  | .inl a :: _ => Or.inr (Exists.intro a (List.mem_cons_self ..))
  | .inr b :: xs => match sum_list_all_inr_or_exists_inl xs with
    | Or.inl h => match h with | Exists.intro bs hbs => Or.inl (Exists.intro (b :: bs) (by rw [hbs]; rfl))
    | Or.inr h => match h with | Exists.intro a ha => Or.inr (Exists.intro a (List.mem_cons_of_mem _ ha))

/-- Structural invariant for every reachable sentential form of `masopustPSCG G` under `lmStep`. -/
inductive SimInv {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T) :
    List (GSym (BarNT N T) T) -> Prop where
  | init : SimInv G [.nt .start]
  | done (w : List T) : G.toGrammar.Lang w -> SimInv G (w.map GSym.tm)
  | dead (s : List (GSym (BarNT N T) T)) :
      IsNormalForm (masopustPSCG G).lmStep s -> (Exists fun x => MemL (GSym.nt x) s) -> SimInv G s
  | phase0Mid (pre : List (GSym N T)) (cur : GSym N T) (mid : List (GSym N T)) (x y : GSym N T) :
      G.toGrammar.Derives [.nt G.start] (pre ++ [cur] ++ mid ++ [x, y]) -> SimInv G (encMid pre cur mid x y)
  | phase0Pen (pre : List (GSym N T)) (x y : GSym N T) :
      G.toGrammar.Derives [.nt G.start] (pre ++ [x, y]) -> SimInv G (encPen pre x y)
  | phase4 (mixed : List (Sum (N1Sym N T) T)) (a b : T) :
      G.toGrammar.Derives [.nt G.start] (mixed.map decMixed ++ [.tm a, .tm b]) ->
      SimInv G (mixed.map encMixed ++ [.nt (.m4 a b), .nt .endX])
  | phase5MidP1 (pre : List (GSym N T)) (A B : N) (mid1 mid2 : List (GSym N T)) (x y : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j < idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ mid2 ++ [x, y]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))])
  | phase5MidP2Mid (pre : List (GSym N T)) (A B : N) (mid1 m2a : List (GSym N T)) (s0 : GSym N T)
      (m2b : List (GSym N T)) (x y : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> alphaSym s0 = n1At G idx ->
      (forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym)) -> NotMemL (n1At G idx) (m2a.map alphaSym) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ (m2a ++ [s0] ++ m2b) ++ [x, y]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++ m2b.map alphaG ++
        [.nt (.pair3 x y), .nt (.n1 (n1At G idx))])
  | phase5MidP2Tail (pre : List (GSym N T)) (A B : N) (mid1 mid2 : List (GSym N T)) (x y : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      NotMemL (n1At G idx) (mid2.map alphaSym) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ mid2 ++ [x, y]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.hat (n1At G idx))])
  | phase5MidP3 (pre : List (GSym N T)) (A B : N) (mid1 mid2 : List (GSym N T)) (x y : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ mid2 ++ [x, y]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))])
  | phase5PenP1 (pre : List (GSym N T)) (A B : N) (mid1 : List (GSym N T)) (a : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j < idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B, a]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
        [.nt (.pair4p B a), .nt (.n1 (n1At G idx))])
  | phase5PenP2 (pre : List (GSym N T)) (A B : N) (mid1 : List (GSym N T)) (a : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B, a]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
        [.nt (.pair4p B a), .nt (.hat (n1At G idx))])
  | phase5PenP3 (pre : List (GSym N T)) (A B : N) (mid1 : List (GSym N T)) (a : GSym N T) (idx : Nat) :
      idx < (kUsedN1 G).length -> (forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym)) ->
      G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B, a]) ->
      SimInv G (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
        [.nt (.pair4p B a), .nt (.n1 (n1At G idx))])

/-- Any `mid1` missing `n1At G j` for all `j < (kUsedN1 G).length` must be empty when derived in `G`. -/
theorem mid1_empty_of_exhausted {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 suf : List (GSym N T)} (hder : G.toGrammar.Derives [.nt G.start] (pre ++ mid1 ++ suf))
    (hnone : forall j, j <= (kUsedN1 G).length - 1 -> NotMemL (n1At G j) (mid1.map alphaSym)) : mid1 = [] := by
  cases mid1 with
  | nil => rfl
  | cons z zs =>
    have hmem : MemL z (pre ++ (z :: zs) ++ suf) :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
    cases exists_n1At_of_mem_usedV (knf_mem_usedV_of_derives hder hmem) with | intro j hj =>
      exact absurd (by rw [hj.2]; exact List.mem_map.mpr (Exists.intro z (And.intro (List.mem_cons_self ..) rfl)))
        (hnone j (Nat.le_sub_of_add_le hj.1))

/-- Helper: `NotMemL (.nt s) (mixed.map encMixed)` whenever `s` is not of form `.n1 _`. -/
theorem notMem_map_encMixed {N T : Type} (mixed : List (Sum (N1Sym N T) T)) (s : BarNT N T)
    (hs : forall a, s = .n1 a -> False) : NotMemL (.nt s) (mixed.map encMixed) := by
  intro hm; cases List.mem_map.mp hm with | intro x hx =>
    cases x with
    | inr _ => cases hx.2
    | inl a => injection hx.2 with h1; exact hs a h1.symm

/-- Every `RuleShape G r` matching `u` places every nonterminal of `r.lhs` into `u`. -/
theorem masopust_lhs_mem {N T : Type} {r : PSCRule (BarNT N T) T} {u v : List (GSym (BarNT N T) T)}
    (hap : r.Applies .leftmost u v) : forall A, MemL A r.lhs -> MemL (.nt A) u := by
  intro A hA; cases hap with | intro _ h1 => cases h1 with | intro gaps h2 =>
    rw [h2.2.1]
    have hind : forall (gs : List (List (GSym (BarNT N T) T))) (ls : List (BarNT N T)),
        gs.length = ls.length + 1 -> MemL A ls ->
        MemL (GSym.nt A) (interleave gs (ls.map (fun X => [GSym.nt X]))) := by
      intro gs ls; induction ls generalizing gs with
      | nil => intro _ hm; cases hm
      | cons X ls' ih =>
        cases gs with
        | nil => intro hg; cases hg
        | cons g gs' =>
          intro hg hm; cases gs' with
          | nil => simp only [List.length_cons, List.length_nil] at hg; cases hg
          | cons g2 gs2 =>
            simp only [List.map_cons, interleave, List.mem_append, List.mem_singleton]
            cases List.mem_cons.mp hm with
            | inl hAX => rw [hAX]; exact Or.inl (Or.inr rfl)
            | inr hm' => exact Or.inr (ih (g2 :: gs2) (Nat.succ.inj hg) hm')
    exact hind gaps r.lhs h2.1 hA

/-- Unpacks `MatchTailLM [A1] [w1] u v`. -/
theorem matchTail_1 {N T : Type} {A1 : N} {w1 u v : List (GSym N T)} (h : MatchTailLM [A1] [w1] u v) :
    Exists fun g0 => Exists fun suf => NotMemL (.nt A1) g0 /\ u = g0 ++ [.nt A1] ++ suf /\ v = g0 ++ w1 ++ suf := by
  cases h with | @cons _ _ _ _ g0 _ _ h0 ht => cases ht with
    | nil _ => exact Exists.intro g0 (Exists.intro _ (And.intro h0 (And.intro rfl rfl)))

/-- Unpacks `MatchTailLM [A1, A2] [w1, w2] u v`. -/
theorem matchTail_2 {N T : Type} {A1 A2 : N} {w1 w2 u v : List (GSym N T)}
    (h : MatchTailLM [A1, A2] [w1, w2] u v) :
    Exists fun g0 => Exists fun g1 => Exists fun suf => NotMemL (.nt A1) g0 /\ NotMemL (.nt A2) g1 /\
      u = g0 ++ [.nt A1] ++ g1 ++ [.nt A2] ++ suf /\ v = g0 ++ w1 ++ g1 ++ w2 ++ suf := by
  cases h with | @cons _ _ _ _ g0 _ _ h0 ht1 => cases ht1 with | @cons _ _ _ _ g1 u_end _ h1 ht2 =>
    cases ht2 with | nil => exact Exists.intro g0 (Exists.intro g1 (Exists.intro u_end (And.intro h0 (And.intro h1
      (And.intro (by simp only [List.append_assoc]) (by simp only [List.append_assoc]))))))

/-- Unpacks `MatchTailLM [A1, A2, A3] [w1, w2, w3] u v`. -/
theorem matchTail_3 {N T : Type} {A1 A2 A3 : N} {w1 w2 w3 u v : List (GSym N T)}
    (h : MatchTailLM [A1, A2, A3] [w1, w2, w3] u v) :
    Exists fun g0 => Exists fun g1 => Exists fun g2 => Exists fun suf =>
      NotMemL (.nt A1) g0 /\ NotMemL (.nt A2) g1 /\ NotMemL (.nt A3) g2 /\
      u = g0 ++ [.nt A1] ++ g1 ++ [.nt A2] ++ g2 ++ [.nt A3] ++ suf /\ v = g0 ++ w1 ++ g1 ++ w2 ++ g2 ++ w3 ++ suf := by
  cases h with | @cons _ _ _ _ g0 _ _ h0 ht1 => cases ht1 with | @cons _ _ _ _ g1 _ _ h1 ht2 =>
    cases ht2 with | @cons _ _ _ _ g2 u_end _ h2 ht3 => cases ht3 with | nil =>
      exact Exists.intro g0 (Exists.intro g1 (Exists.intro g2 (Exists.intro u_end (And.intro h0 (And.intro h1
        (And.intro h2 (And.intro (by simp only [List.append_assoc]) (by simp only [List.append_assoc]))))))))

/-- Unpacks `MatchTailLM [A1, A2, A3, A4] [w1, w2, w3, w4] u v`. -/
theorem matchTail_4 {N T : Type} {A1 A2 A3 A4 : N} {w1 w2 w3 w4 u v : List (GSym N T)}
    (h : MatchTailLM [A1, A2, A3, A4] [w1, w2, w3, w4] u v) :
    Exists fun g0 => Exists fun g1 => Exists fun g2 => Exists fun g3 => Exists fun suf =>
      NotMemL (.nt A1) g0 /\ NotMemL (.nt A2) g1 /\ NotMemL (.nt A3) g2 /\ NotMemL (.nt A4) g3 /\
      u = g0 ++ [.nt A1] ++ g1 ++ [.nt A2] ++ g2 ++ [.nt A3] ++ g3 ++ [.nt A4] ++ suf /\
      v = g0 ++ w1 ++ g1 ++ w2 ++ g2 ++ w3 ++ g3 ++ w4 ++ suf := by
  cases h with | @cons _ _ _ _ g0 _ _ h0 ht1 => cases ht1 with | @cons _ _ _ _ g1 _ _ h1 ht2 =>
    cases ht2 with | @cons _ _ _ _ g2 _ _ h2 ht3 => cases ht3 with | @cons _ _ _ _ g3 u_end _ h3 ht4 =>
      cases ht4 with | nil => exact Exists.intro g0 (Exists.intro g1 (Exists.intro g2 (Exists.intro g3
        (Exists.intro u_end (And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3
          (And.intro (by simp only [List.append_assoc]) (by simp only [List.append_assoc]))))))))))

/-- Uniquely splits a single `.m0_1` marker in `pre.map alphaG ++ [.nt (.m0_1 cur)] ++ rest`. -/
private theorem split_m0_1_unique {N T : Type} {pre : List (GSym N T)} {cur a : GSym N T}
    {rest g0 suf : List (GSym (BarNT N T) T)} (hrest : forall c, NotMemL (.nt (.m0_1 c)) rest)
    (heq : pre.map alphaG ++ [.nt (.m0_1 cur)] ++ rest = g0 ++ [.nt (.m0_1 a)] ++ suf) :
    a = cur /\ g0 = pre.map alphaG /\ suf = rest := by
  let P : GSym (BarNT N T) T -> Prop := fun z => Exists fun c => z = .nt (.m0_1 c)
  have h := split_unique_pred P (Exists.intro cur rfl) (Exists.intro a rfl) heq
    (fun _ hz => by cases hz with | intro _ e => rw [e]; exact notMem_map_alphaG pre _ (fun _ h => by cases h))
    (fun _ hz => by cases hz with | intro c e => rw [e]; exact hrest c)
  injection h.1.symm with e1; injection e1 with e2; exact And.intro e2 (And.intro h.2.1 h.2.2)

/-- Uniquely splits a single `.m0_2` marker in `pre.map alphaG ++ [.nt (.m0_2 x y)] ++ rest`. -/
private theorem split_m0_2_unique {N T : Type} {pre : List (GSym N T)} {x y a b : GSym N T}
    {rest g0 suf : List (GSym (BarNT N T) T)} (hrest : forall c d, NotMemL (.nt (.m0_2 c d)) rest)
    (heq : pre.map alphaG ++ [.nt (.m0_2 x y)] ++ rest = g0 ++ [.nt (.m0_2 a b)] ++ suf) :
    a = x /\ b = y /\ g0 = pre.map alphaG /\ suf = rest := by
  let P : GSym (BarNT N T) T -> Prop := fun z => Exists fun c => Exists fun d => z = .nt (.m0_2 c d)
  have h := split_unique_pred P (Exists.intro x (Exists.intro y rfl)) (Exists.intro a (Exists.intro b rfl)) heq
    (fun _ hz => by
      cases hz with | intro _ h1 => cases h1 with | intro _ e =>
        rw [e]; exact notMem_map_alphaG pre _ (fun _ h => by cases h))
    (fun _ hz => by cases hz with | intro c h1 => cases h1 with | intro d e => rw [e]; exact hrest c d)
  injection h.1.symm with e1; injection e1 with ea eb
  exact And.intro ea (And.intro eb (And.intro h.2.1 h.2.2))

/-- Uniquely splits a single `.m4` marker in `mixed.map encMixed ++ [.nt (.m4 a b)] ++ rest`. -/
private theorem split_m4_unique {N T : Type} {mixed : List (Sum (N1Sym N T) T)} {a b c d : T}
    {rest g0 suf : List (GSym (BarNT N T) T)} (hrest : forall p q, NotMemL (.nt (.m4 p q)) rest)
    (heq : mixed.map encMixed ++ [.nt (.m4 a b)] ++ rest = g0 ++ [.nt (.m4 c d)] ++ suf) :
    c = a /\ d = b /\ g0 = mixed.map encMixed /\ suf = rest := by
  let P : GSym (BarNT N T) T -> Prop := fun z => Exists fun p => Exists fun q => z = .nt (.m4 p q)
  have h := split_unique_pred P (Exists.intro a (Exists.intro b rfl)) (Exists.intro c (Exists.intro d rfl)) heq
    (fun _ hz => by
      cases hz with | intro _ h1 => cases h1 with | intro _ e =>
        rw [e]; exact notMem_map_encMixed mixed _ (fun _ h => by cases h))
    (fun _ hz => by cases hz with | intro p h1 => cases h1 with | intro q e => rw [e]; exact hrest p q)
  injection h.1.symm with e1; injection e1 with ec ed
  exact And.intro ec (And.intro ed (And.intro h.2.1 h.2.2))

/-- Uniquely splits a single `.m5` marker in `pre.map alphaG ++ [.nt (.m5 A st idx)] ++ rest`. -/
private theorem split_m5_unique {N T : Type} {pre : List (GSym N T)} {A A' : N} {st st' : M5Stage}
    {idx i : Nat} {rest g0 suf : List (GSym (BarNT N T) T)}
    (hrest : forall X s j, NotMemL (.nt (.m5 X s j)) rest)
    (heq : pre.map alphaG ++ [.nt (.m5 A st idx)] ++ rest = g0 ++ [.nt (.m5 A' st' i)] ++ suf) :
    A' = A /\ st' = st /\ i = idx /\ g0 = pre.map alphaG /\ suf = rest := by
  let P : GSym (BarNT N T) T -> Prop := fun z =>
    Exists fun X => Exists fun s => Exists fun j => z = .nt (.m5 X s j)
  have h := split_unique_pred P (Exists.intro A (Exists.intro st (Exists.intro idx rfl)))
    (Exists.intro A' (Exists.intro st' (Exists.intro i rfl))) heq
    (fun _ hz => by
      cases hz with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ e =>
        rw [e]; exact notMem_map_alphaG pre _ (fun _ h => by cases h))
    (fun _ hz => by
      cases hz with | intro X h1 => cases h1 with | intro s h2 => cases h2 with | intro j e =>
        rw [e]; exact hrest X s j)
  injection h.1.symm with e1; injection e1 with eA es ei
  exact And.intro eA (And.intro es (And.intro ei (And.intro h.2.1 h.2.2)))

/-- Normal-form lemma for words lacking `.start`, `.m0_1`, `.m0_2`, `.m5`, and `.m4`. -/
theorem dead_of_no_markers {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {u : List (GSym (BarNT N T) T)} (h1 : NotMemL (.nt .start) u) (h2 : forall a, NotMemL (.nt (.m0_1 a)) u)
    (h3 : forall a b, NotMemL (.nt (.m0_2 a b)) u) (h4 : forall A st j, NotMemL (.nt (.m5 A st j)) u)
    (h5 : forall a b, NotMemL (.nt (.m4 a b)) u) : IsNormalForm (masopustPSCG G).lmStep u := by
  intro v hstep; cases hstep with | intro r hr =>
    have ht := masopust_lhs_mem hr.2; cases masopust_rule_classify hr.1 with
    | r1a | r1b => exact h1 (ht _ (List.mem_cons_self ..))
    | r2a | r2c | r3a | r4a | r5b1 | r5b2 => exact h2 _ (ht _ (List.mem_cons_self ..))
    | r2b => exact h2 _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r2d => exact h3 _ _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r3b | r3c | r4b | r4c | r5a | r6a => exact h3 _ _ (ht _ (List.mem_cons_self ..))
    | r5c1 | r5c2 | r5c3 | r5d1 | r5d2 => exact h4 _ _ _ (ht _ (List.mem_cons_self ..))
    | r6b => exact h5 _ _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r6c => exact h5 _ _ (ht _ (List.mem_cons_self ..))

/-- Normal-form lemma when `.m5 A .p2 idx` is active and the unique `.hat` precedes `F'`. -/
theorem dead_of_hat_before_sep {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1a mid1b tail : List (GSym (BarNT N T) T)} {A B_s : N} {idx : Nat} {x : N1Sym N T} {sep : BarNT N T}
    (hpre : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) pre)
    (hm1a : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) mid1a)
    (hm1b : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) mid1b)
    (hsep : sep = .prime B_s \/ Exists fun a => sep = .pair4p B_s a)
    (htail : forall s : BarNT N T, (forall y, s = .n1 y -> False) ->
      (forall a b, s = .pair3 a b -> False) -> (s = .endX -> False) -> NotMemL (.nt s) tail) :
    IsNormalForm (masopustPSCG G).lmStep
      (pre ++ [.nt (.m5 A .p2 idx)] ++ mid1a ++ [.nt (.hat x)] ++ mid1b ++ [.nt sep] ++ tail) := by
  let midAll := mid1a ++ [.nt (.hat x)] ++ mid1b ++ [.nt sep] ++ tail
  let u := pre ++ [.nt (.m5 A .p2 idx)] ++ midAll
  have hsep_p : (sep = .start -> False) /\ (forall a, sep = .m0_1 a -> False) /\
      (forall a b, sep = .m0_2 a b -> False) /\ (forall a b, sep = .m4 a b -> False) /\
      (forall X st j, sep = .m5 X st j -> False) := by
    cases hsep with
    | inl e =>
      subst e; exact And.intro (fun h => by cases h) (And.intro (fun _ h => by cases h)
        (And.intro (fun _ _ h => by cases h) (And.intro (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))))
    | inr ha =>
      cases ha with | intro a e =>
        subst e; exact And.intro (fun h => by cases h) (And.intro (fun _ h => by cases h)
          (And.intro (fun _ _ h => by cases h) (And.intro (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))))
  have hno : forall (s : BarNT N T), (forall y, s = .n1 y -> False) -> (forall y, s = .hat y -> False) ->
      (forall a b, s = .pair3 a b -> False) -> (s = .endX -> False) -> (s = sep -> False) ->
      (s = .m5 A .p2 idx -> False) -> NotMemL (.nt s) u := fun s hn1 hhat hp3 hex hsp hm5 hm => by
    have hm1 : MemL (.nt s) ((pre ++ [.nt (.m5 A .p2 idx)]) ++
        (mid1a ++ [.nt (.hat x)] ++ mid1b ++ [.nt sep] ++ tail)) := by
      simpa only [u, midAll, List.append_assoc] using hm
    cases List.mem_append.mp hm1 with
    | inl hL =>
      cases List.mem_append.mp hL with
      | inl hp => exact hpre s hn1 hp
      | inr he => injection List.mem_singleton.mp he with e; exact hm5 e
    | inr hR =>
      simp only [List.mem_append, List.mem_singleton] at hR
      rcases hR with (((ha | hx) | hb) | hs) | ht
      . exact hm1a s hn1 ha
      . injection hx with e; exact hhat x e
      . exact hm1b s hn1 hb
      . injection hs with e; exact hsp e
      . exact htail s hn1 hp3 hex ht
  intro v hstep; cases hstep with | intro r hr =>
    have ht : forall Z, MemL Z r.lhs -> MemL (.nt Z) u :=
      masopust_lhs_mem (by simpa only [u, midAll, List.append_assoc] using hr.2 : r.Applies .leftmost u v)
    have hno_s : NotMemL (.nt .start) u := hno _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun h => by cases h) (fun h => hsep_p.1 h.symm) (fun h => by cases h)
    have hno_1 : forall a, NotMemL (.nt (.m0_1 a)) u := fun a => hno _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) (fun h => hsep_p.2.1 a h.symm)
      (fun h => by cases h)
    have hno_2 : forall a b, NotMemL (.nt (.m0_2 a b)) u := fun a b => hno _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) (fun h => hsep_p.2.2.1 a b h.symm)
      (fun h => by cases h)
    have hno_4 : forall a b, NotMemL (.nt (.m4 a b)) u := fun a b => hno _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) (fun h => hsep_p.2.2.2.1 a b h.symm)
      (fun h => by cases h)
    have hno_51 : forall X j, NotMemL (.nt (.m5 X .p1 j)) u := fun X j => hno _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun h => hsep_p.2.2.2.2 X .p1 j h.symm) (fun h => by cases h)
    have hno_53 : forall X j, NotMemL (.nt (.m5 X .p3 j)) u := fun X j => hno _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun h => hsep_p.2.2.2.2 X .p3 j h.symm) (fun h => by cases h)
    cases masopust_rule_classify hr.1 with
    | r1a | r1b => exact hno_s (ht _ (List.mem_cons_self ..))
    | r2a | r2c | r3a | r4a | r5b1 | r5b2 => exact hno_1 _ (ht _ (List.mem_cons_self ..))
    | r2b => exact hno_1 _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r2d => exact hno_2 _ _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r3b | r3c | r4b | r4c | r5a | r6a => exact hno_2 _ _ (ht _ (List.mem_cons_self ..))
    | r5c1 => exact hno_51 _ _ (ht _ (List.mem_cons_self ..))
    | r5c3 | r5d1 | r5d2 => exact hno_53 _ _ (ht _ (List.mem_cons_self ..))
    | r6b => exact hno_4 _ _ (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | r6c => exact hno_4 _ _ (ht _ (List.mem_cons_self ..))
    | r5c2 A' B' C' D' i F' _ _ hF =>
      cases matchTail_3 (applies_lm_iff_matchTailLM.mp hr.2) with | intro g0 h1 => cases h1 with
      | intro g1 h2 => cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      let Pm5 : GSym (BarNT N T) T -> Prop := fun z => Exists fun X => Exists fun st => Exists fun j =>
        z = .nt (.m5 X st j)
      have hm5 : pre ++ [.nt (.m5 A .p2 idx)] ++ midAll = g0 ++ [.nt (.m5 A' .p2 i)] ++
          (g1 ++ [.nt F'] ++ g2 ++ [.nt (.hat (n1At G i))] ++ suf) := by
        simpa only [u, midAll, List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1
      have hsp1 := split_unique_pred Pm5 (Exists.intro A (Exists.intro .p2 (Exists.intro idx rfl)))
        (Exists.intro A' (Exists.intro .p2 (Exists.intro i rfl))) hm5
        (fun _ hz => by
          cases hz with | intro _ h => cases h with | intro _ h => cases h with | intro _ e =>
            rw [e]; exact hpre _ (fun _ h => by cases h))
        (fun _ hz hm => by
          cases hz with | intro X h => cases h with | intro st h => cases h with | intro j e =>
            rw [e] at hm; simp only [midAll, List.mem_append, List.mem_singleton] at hm
            rcases hm with (((hm1 | hhat) | hm2) | hs) | htl
            . exact hm1a _ (fun _ h => by cases h) hm1
            . cases hhat
            . exact hm1b _ (fun _ h => by cases h) hm2
            . injection hs with hs'; exact hsep_p.2.2.2.2 X st j hs'.symm
            . exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) htl)
      let Psep : GSym (BarNT N T) T -> Prop := fun z =>
        Exists fun B0 => z = .nt (.prime B0) \/ Exists fun a0 => z = .nt (.pair4p B0 a0)
      have hPsep : Psep (.nt sep) := Exists.intro B_s (hsep.elim (fun e => Or.inl (congrArg GSym.nt e))
        (fun ha => Or.inr (ha.elim (fun a e => Exists.intro a (congrArg GSym.nt e)))))
      have hPF : Psep (.nt F') := Exists.intro B' (hF.elim (fun e => Or.inl (congrArg GSym.nt e))
        (fun ha => Or.inr (ha.elim (fun a e => Exists.intro a (congrArg GSym.nt e)))))
      have hmid_eq : (mid1a ++ [.nt (.hat x)] ++ mid1b) ++ [.nt sep] ++ tail =
          g1 ++ [.nt F'] ++ (g2 ++ [.nt (.hat (n1At G i))] ++ suf) := by
        simpa only [midAll, List.append_assoc, List.cons_append, List.nil_append] using hsp1.2.2.symm
      have hsp2 := split_unique_pred Psep hPsep hPF hmid_eq
        (fun _ hz hm => by
          cases hz with | intro _ h => cases h with
          | inl e =>
            rw [e] at hm; simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with (hm1 | hhat) | hm2
            . exact hm1a _ (fun _ h => by cases h) hm1
            . cases hhat
            . exact hm1b _ (fun _ h => by cases h) hm2
          | inr ha =>
            cases ha with | intro _ e =>
              rw [e] at hm; simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with (hm1 | hhat) | hm2
              . exact hm1a _ (fun _ h => by cases h) hm1
              . cases hhat
              . exact hm1b _ (fun _ h => by cases h) hm2)
        (fun _ hz hm => by
          match hz with
          | Exists.intro _ (Or.inl e) =>
            rw [e] at hm; exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) hm
          | Exists.intro _ (Or.inr (Exists.intro _ e)) =>
            rw [e] at hm; exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h) hm)
      exact htail (.hat (n1At G i)) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
        (by rw [<- hsp2.2.2]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

private theorem notMem_map_alphaG_nt_of {N T : Type} (xs : List (GSym N T)) (a : N1Sym N T)
    (h : NotMemL (.nt (.n1 a)) (xs.map alphaG)) : NotMemL a (xs.map alphaSym) := by
  intro hm; cases List.mem_map.mp hm with | intro s hs =>
    exact h (List.mem_map.mpr (Exists.intro s (And.intro hs.1 (by unfold alphaG; rw [hs.2]))))

private theorem list_split_notMem_tail_eq {alpha : Type} {x : alpha} {l1 l2 g1 suf : List alpha}
    (heq : l1 ++ [x] ++ l2 = g1 ++ [x] ++ suf) (hl1 : NotMemL x l1) (hg1 : NotMemL x g1) :
    g1 = l1 /\ suf = l2 := by
  have h := split_first_unique heq hl1 hg1; exact And.intro h.1.symm h.2.symm

private theorem list_split_single_tail {alpha : Type} {x : alpha} {l1 g1 suf : List alpha}
    (heq : l1 ++ [x] = g1 ++ [x] ++ suf) (hl1 : NotMemL x l1) (hg1 : NotMemL x g1) :
    g1 = l1 /\ suf = [] := by
  have h := split_first_unique (by simpa only [List.append_nil] using heq : l1 ++ [x] ++ [] = g1 ++ [x] ++ suf)
    hl1 hg1
  exact And.intro h.1.symm h.2.symm

private theorem mem_encMid_cases {N T : Type} {pre mid : List (GSym N T)} {cur x y : GSym N T} {Z : BarNT N T}
    (hm : MemL (.nt Z) (encMid pre cur mid x y)) :
    (Exists fun a => Z = .n1 a) \/ Z = .m0_1 cur \/ Z = .pair3 x y \/ Z = .endX := by
  simp only [encMid, MemL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((hp | hc) | hmd) | hs
  . cases List.mem_map.mp hp with
    | intro s hs => unfold alphaG at hs; injection hs.2 with e; exact Or.inl (Exists.intro _ e.symm)
  . injection hc with e; exact Or.inr (Or.inl e)
  . cases List.mem_map.mp hmd with
    | intro s hs => unfold alphaG at hs; injection hs.2 with e; exact Or.inl (Exists.intro _ e.symm)
  . cases hs with
    | inl e => injection e with e1; exact Or.inr (Or.inr (Or.inl e1))
    | inr e => injection e with e1; exact Or.inr (Or.inr (Or.inr e1))

private theorem mem_encPen_cases {N T : Type} {pre : List (GSym N T)} {x y : GSym N T} {Z : BarNT N T}
    (hm : MemL (.nt Z) (encPen pre x y)) : (Exists fun a => Z = .n1 a) \/ Z = .m0_2 x y \/ Z = .endX := by
  simp only [encPen, MemL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  cases hm with
  | inl hp =>
    cases List.mem_map.mp hp with
    | intro s hs => unfold alphaG at hs; injection hs.2 with e; exact Or.inl (Exists.intro _ e.symm)
  | inr hs =>
    cases hs with
    | inl e => injection e with e1; exact Or.inr (Or.inl e1)
    | inr e => injection e with e1; exact Or.inr (Or.inr e1)

private theorem mem_phase4_cases {N T : Type} {mixed : List (Sum (N1Sym N T) T)} {a b : T} {Z : BarNT N T}
    (hm : MemL (.nt Z) (mixed.map encMixed ++ [.nt (.m4 a b), .nt .endX])) :
    (Exists fun y => Z = .n1 y) \/ Z = .m4 a b \/ Z = .endX := by
  simp only [MemL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  cases hm with
  | inl hmx =>
    cases List.mem_map.mp hmx with
    | intro w hw =>
      cases w with
      | inr _ => cases hw.2
      | inl y => injection hw.2 with e; exact Or.inl (Exists.intro y e.symm)
  | inr hs =>
    cases hs with
    | inl e => injection e with e1; exact Or.inr (Or.inl e1)
    | inr e => injection e with e1; exact Or.inr (Or.inr e1)

private theorem sim_step_phase0Mid {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid : List (GSym N T)} {cur x y : GSym N T} {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [cur] ++ mid ++ [x, y]))
    (hr : MemL r (masopustPSCG G).rules) (hap : r.Applies .leftmost (encMid pre cur mid x y) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hrest_m01 : forall c, NotMemL (.nt (.m0_1 c)) (mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX]) :=
    fun c hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hmd | h1 | h2
      . exact notMem_map_alphaG mid _ (fun _ e => by cases e) hmd
      . cases h1
      . cases h2
  have kill0 : forall {Z : BarNT N T}, MemL Z r.lhs -> (forall a, Z = .n1 a -> False) ->
      (forall a, Z = .m0_1 a -> False) -> (forall a b, Z = .pair3 a b -> False) -> (Z = .endX -> False) -> False :=
    fun {Z} hZ h1 h2 h3 h4 => match mem_encMid_cases (ht Z hZ) with
      | Or.inl (Exists.intro _ e) => h1 _ e
      | Or.inr (Or.inl e) => h2 _ e
      | Or.inr (Or.inr (Or.inl e)) => h3 _ _ e
      | Or.inr (Or.inr (Or.inr e)) => h4 e
  cases masopust_rule_classify hr with
  | r1a | r1b | r3b | r3c | r4b | r4c | r5a | r5c1 | r5c2 | r5c3 | r5d1 | r5d2 | r6a | r6c =>
    exact absurd (List.mem_cons_self ..) (fun h => kill0 h (fun _ e => by cases e) (fun _ e => by cases e)
      (fun _ _ e => by cases e) (fun e => by cases e))
  | r2d | r6b =>
    exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun h => kill0 h (fun _ e => by cases e)
      (fun _ e => by cases e) (fun _ _ e => by cases e) (fun e => by cases e))
  | r2a a b =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h3.2.2.1)
      have ha : a = cur := hm.1
      rw [ha] at h3
      have hmid : mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX] = g1 ++ [.nt (.n1 (alphaSym b))] ++ suf := by
        simpa only [List.append_assoc] using hm.2.2.symm
      cases split_left_of_notMem_tail hmid (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        cases h with | inl e => cases e | inr e => cases e) with
      | intro L2 hL2 =>
        cases split_alphaG_eq hL2.1 with | intro mid1 h4 => cases h4 with | intro b' h5 => cases h5 with
        | intro mid2 h6 =>
          have hbb : b' = b := alphaSym_inj h6.2.2.1
          rw [hbb] at h6
          have hv : v = encMid (pre ++ [cur] ++ mid1) b mid2 x y := by
            rw [h3.2.2.2, hm.2.1, h6.2.1, hL2.2, h6.2.2.2]
            simp only [encMid, List.map_append, List.map_cons, alphaG, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [hv]; exact SimInv.phase0Mid (pre ++ [cur] ++ mid1) b mid2 x y (by
            simpa only [h6.1, List.append_assoc, List.cons_append, List.nil_append] using hder)
  | r2b a b =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m0_1_unique hrest_m01 (by
        simpa only [encMid, List.append_assoc] using h3.2.2.1 :
        pre.map alphaG ++ [.nt (.m0_1 cur)] ++ (mid.map alphaG ++ [.nt (.pair3 x y), .nt .endX]) =
          (g0 ++ [.nt (.n1 (alphaSym a))] ++ g1) ++ [.nt (.m0_1 b)] ++ suf)
      have hb : b = cur := hm.1
      rw [hb] at h3
      cases split_alphaG_eq hm.2.1.symm with | intro pre1 h4 => cases h4 with | intro a' h5 => cases h5 with
      | intro pre2 h6 =>
        have haa : a' = a := alphaSym_inj h6.2.2.1
        rw [haa] at h6
        have hv : v = encMid pre1 a (pre2 ++ [cur] ++ mid) x y := by
          rw [h3.2.2.2, h6.2.1, h6.2.2.2, hm.2.2]
          simp only [encMid, List.map_append, List.map_cons, alphaG, List.append_assoc,
            List.cons_append, List.nil_append]
        rw [hv]; exact SimInv.phase0Mid pre1 a (pre2 ++ [cur] ++ mid) x y (by
          simpa only [h6.1, List.append_assoc, List.cons_append, List.nil_append] using hder)
  | r2c a b c =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h3.2.2.1)
      let P3 : GSym (BarNT N T) T -> Prop := fun z => Exists fun p => Exists fun q => z = .nt (.pair3 p q)
      have hsp := split_unique_pred P3 (Exists.intro x (Exists.intro y rfl)) (Exists.intro b (Exists.intro c rfl))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hm.2.2.symm :
          mid.map alphaG ++ [.nt (.pair3 x y)] ++ [.nt .endX] = g1 ++ [.nt (.pair3 b c)] ++ suf)
        (fun _ hz => by
          cases hz with | intro _ h => cases h with | intro _ e =>
            rw [e]; exact notMem_map_alphaG mid _ (fun _ h => by cases h))
        (fun _ hz hm2 => by
          cases hz with | intro _ h => cases h with | intro _ e =>
            rw [e] at hm2; cases List.mem_singleton.mp hm2)
      injection hsp.1.symm with e1; injection e1 with eb ec
      rw [hm.1, eb, ec] at h3
      have hv : v = encPen (pre ++ [cur] ++ mid) x y := by
        rw [h3.2.2.2, hm.2.1, hsp.2.1, hsp.2.2]
        simp only [encPen, List.map_append, List.map_cons, alphaG, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen (pre ++ [cur] ++ mid) x y (by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hder)
  | r3a A t hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h2.2.1)
      have hcur' : cur = .nt A := by cases hm.1; rfl
      rw [hcur'] at hder
      have hv : v = encMid pre (.tm t) mid x y := by
        rw [h2.2.2, hm.2.1, hm.2.2]; simp only [encMid, List.append_assoc]
      rw [hv]; exact SimInv.phase0Mid pre (.tm t) mid x y (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ pre (mid ++ [x, y]) hkr))
  | r4a A B C hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h2.2.1)
      have hcur' : cur = .nt A := by cases hm.1; rfl
      rw [hcur'] at hder
      have hv : v = encMid (pre ++ [.nt B]) (.nt C) mid x y := by
        rw [h2.2.2, hm.2.1, hm.2.2]
        simp only [encMid, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Mid (pre ++ [.nt B]) (.nt C) mid x y (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ pre (mid ++ [x, y]) hkr))
  | r5b1 A B C D hkr =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h4.2.2.2.1)
      have hcur' : cur = .nt A := by cases hm.1; rfl
      rw [hcur'] at hder
      have hxe := split_unique_pred (fun z => z = (.nt .endX : GSym (BarNT N T) T)) rfl rfl
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hm.2.2.symm :
          (mid.map alphaG ++ [.nt (.pair3 x y)]) ++ [.nt .endX] ++ [] =
            (g1 ++ [.nt (.n1 (.nt B))] ++ g2) ++ [.nt .endX] ++ suf)
        (fun _ hz hm2 => by
          rw [hz] at hm2; simp only [List.mem_append, List.mem_singleton] at hm2
          cases hm2 with | inl h => exact notMem_map_alphaG mid _ (fun _ e => by cases e) h | inr h => cases h)
        (fun _ _ hm2 => by cases hm2)
      cases split_left_of_notMem_tail (by simpa only [List.append_assoc] using hxe.2.1.symm :
          mid.map alphaG ++ [.nt (.pair3 x y)] = g1 ++ [.nt (.n1 (.nt B))] ++ g2)
          (fun h => by cases List.mem_singleton.mp h) with | intro L2 hL2 =>
        cases split_alphaG_eq hL2.1 with | intro mid1 h5 => cases h5 with | intro b' h6 => cases h6 with
        | intro mid2 h7 =>
          have hb' : b' = .nt B := alphaSym_inj h7.2.2.1
          rw [hb'] at h7
          have hv : v = pre.map alphaG ++ [.nt (.m5 A .p1 0)] ++ mid1.map alphaG ++ [.nt (.prime B)] ++
              mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G 0))] := by
            rw [h4.2.2.2.2, hm.2.1, h7.2.1, hL2.2, h7.2.2.2, hxe.2.2]
            simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
          rw [hv]; exact SimInv.phase5MidP1 pre A B mid1 mid2 x y 0 (kUsedN1_pos G) (fun j hj => by cases hj) (by
            simpa only [h7.1, List.append_assoc, List.cons_append, List.nil_append] using hder)
  | r5b2 A B C D a hkr =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hm := split_m0_1_unique hrest_m01 (by simpa only [encMid, List.append_assoc] using h4.2.2.2.1)
      have hcur' : cur = .nt A := by cases hm.1; rfl
      rw [hcur'] at hder
      have hxe := split_unique_pred (fun z => z = (.nt .endX : GSym (BarNT N T) T)) rfl rfl
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hm.2.2.symm :
          (mid.map alphaG ++ [.nt (.pair3 x y)]) ++ [.nt .endX] ++ [] =
            (g1 ++ [.nt (.pair3 (.nt B) a)] ++ g2) ++ [.nt .endX] ++ suf)
        (fun _ hz hm2 => by
          rw [hz] at hm2; simp only [List.mem_append, List.mem_singleton] at hm2
          cases hm2 with | inl h => exact notMem_map_alphaG mid _ (fun _ e => by cases e) h | inr h => cases h)
        (fun _ _ hm2 => by cases hm2)
      let P3 : GSym (BarNT N T) T -> Prop := fun z => Exists fun p => Exists fun q => z = .nt (.pair3 p q)
      have hsp := split_unique_pred P3 (Exists.intro x (Exists.intro y rfl))
        (Exists.intro (.nt B) (Exists.intro a rfl))
        (by simpa only [List.append_nil, List.append_assoc] using hxe.2.1.symm :
          mid.map alphaG ++ [.nt (.pair3 x y)] ++ [] = g1 ++ [.nt (.pair3 (.nt B) a)] ++ g2)
        (fun _ hz => by
          cases hz with | intro _ h => cases h with | intro _ e =>
            rw [e]; exact notMem_map_alphaG mid _ (fun _ h => by cases h))
        (fun _ _ hm2 => by cases hm2)
      injection hsp.1.symm with e1; injection e1 with ex ey
      rw [<- ex, <- ey] at hder
      have hv : v = pre.map alphaG ++ [.nt (.m5 A .p1 0)] ++ mid.map alphaG ++
          [.nt (.pair4p B a), .nt (.n1 (n1At G 0))] := by
        rw [h4.2.2.2.2, hm.2.1, hsp.2.1, hsp.2.2, hxe.2.2]
        simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase5PenP1 pre A B mid a 0 (kUsedN1_pos G) (fun j hj => by cases hj) hder

private theorem sim_step_phase0Pen {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre : List (GSym N T)} {x y : GSym N T} {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [x, y]))
    (hr : MemL r (masopustPSCG G).rules) (hap : r.Applies .leftmost (encPen pre x y) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hrest_m02 : forall c d,
      NotMemL (GSym.nt (.m0_2 c d) : GSym (BarNT N T) T) [.nt .endX] := fun _ _ hm => by
    cases List.mem_singleton.mp hm
  have kill0 : forall {Z : BarNT N T}, MemL Z r.lhs -> (forall a, Z = .n1 a -> False) ->
      (forall a b, Z = .m0_2 a b -> False) -> (Z = .endX -> False) -> False :=
    fun {Z} hZ h1 h2 h3 => match mem_encPen_cases (ht Z hZ) with
      | Or.inl (Exists.intro _ e) => h1 _ e
      | Or.inr (Or.inl e) => h2 _ _ e
      | Or.inr (Or.inr e) => h3 e
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r4a | r5b1 | r5b2 | r5c1 | r5c2 | r5c3 | r5d1 | r5d2 | r6c =>
    exact absurd (List.mem_cons_self ..) (fun h => kill0 h (fun _ e => by cases e)
      (fun _ _ e => by cases e) (fun e => by cases e))
  | r2b | r6b =>
    exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun h => kill0 h (fun _ e => by cases e)
      (fun _ _ e => by cases e) (fun e => by cases e))
  | r2d a b c =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m0_2_unique hrest_m02 (by
        simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h3.2.2.1 :
        pre.map alphaG ++ [.nt (.m0_2 x y)] ++ [.nt .endX] =
          (g0 ++ [.nt (.n1 (alphaSym a))] ++ g1) ++ [.nt (.m0_2 b c)] ++ suf)
      rw [hm.1, hm.2.1] at h3
      cases split_alphaG_eq hm.2.2.1.symm with | intro pre1 h4 => cases h4 with | intro a' h5 => cases h5 with
      | intro pre2 h6 =>
        have haa : a' = a := alphaSym_inj h6.2.2.1
        rw [haa] at h6
        have hv : v = encMid pre1 a pre2 x y := by
          rw [h3.2.2.2, h6.2.1, h6.2.2.2, hm.2.2.2]
          simp only [encMid, List.append_assoc, List.cons_append, List.nil_append]
        rw [hv]; exact SimInv.phase0Mid pre1 a pre2 x y (by
          simpa only [h6.1, List.append_assoc, List.cons_append, List.nil_append] using hder)
  | r3b A t b hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hx : x = .nt A := by cases hm.1; rfl
      rw [hx] at hder; rw [hm.2.1] at h2
      have hv : v = encPen pre (.tm t) y := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2]; simp only [encPen, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen pre (.tm t) y (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ pre [y] hkr))
  | r3c A t b hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hy : y = .nt A := by cases hm.2.1; rfl
      rw [hy] at hder; rw [hm.1] at h2
      have hv : v = encPen pre x (.tm t) := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2]; simp only [encPen, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen pre x (.tm t) (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ (pre ++ [x]) [] hkr))
  | r4b A B C a hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hx : x = .nt A := by cases hm.1; rfl
      rw [hx] at hder; rw [hm.2.1] at h2
      have hv : v = encPen (pre ++ [.nt B]) (.nt C) y := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2]
        simp only [encPen, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen (pre ++ [.nt B]) (.nt C) y (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ pre [y] hkr))
  | r4c A B C a hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hy : y = .nt A := by cases hm.2.1; rfl
      rw [hy] at hder; rw [hm.1] at h2
      have hv : v = encPen (pre ++ [x]) (.nt B) (.nt C) := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2]
        simp only [encPen, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen (pre ++ [x]) (.nt B) (.nt C) (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ (pre ++ [x]) [] hkr))
  | r5a A B C D hkr =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hx : x = .nt A := by cases hm.1; rfl
      have hy : y = .nt B := by cases hm.2.1; rfl
      rw [hx, hy] at hder
      have hv : v = encPen pre (.nt C) (.nt D) := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2]; simp only [encPen, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Pen pre (.nt C) (.nt D) (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.append_assoc, List.cons_append, List.nil_append]
          using knf_step_of _ pre [] hkr))
  | r6a a b =>
    cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hm := split_m0_2_unique hrest_m02
        (by simpa only [encPen, List.append_assoc, List.cons_append, List.nil_append] using h2.2.1)
      have hx : x = .tm a := by cases hm.1; rfl
      have hy : y = .tm b := by cases hm.2.1; rfl
      rw [hx, hy] at hder
      have hmx := map_mixedOfSym_spec pre
      have hv : v = (pre.map mixedOfSym).map encMixed ++ [.nt (.m4 a b), .nt .endX] := by
        rw [h2.2.2, hm.2.2.1, hm.2.2.2, hmx.2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase4 (pre.map mixedOfSym) a b (by rw [hmx.1]; exact hder)

private theorem sim_step_phase4 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {mixed : List (Sum (N1Sym N T) T)} {a b : T} {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hder : G.toGrammar.Derives [.nt G.start] (mixed.map decMixed ++ [.tm a, .tm b]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (mixed.map encMixed ++ [.nt (.m4 a b), .nt .endX]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hrest_m4 : forall p q,
      NotMemL (GSym.nt (.m4 p q) : GSym (BarNT N T) T) [.nt .endX] := fun _ _ hm => by
    cases List.mem_singleton.mp hm
  have kill0 : forall {Z : BarNT N T}, MemL Z r.lhs -> (forall y, Z = .n1 y -> False) ->
      (forall p q, Z = .m4 p q -> False) -> (Z = .endX -> False) -> False :=
    fun {Z} hZ h1 h2 h3 => match mem_phase4_cases (ht Z hZ) with
      | Or.inl (Exists.intro _ e) => h1 _ e
      | Or.inr (Or.inl e) => h2 _ _ e
      | Or.inr (Or.inr e) => h3 e
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c1 | r5c2 | r5c3 | r5d1 | r5d2
  | r6a =>
    exact absurd (List.mem_cons_self ..) (fun h => kill0 h (fun _ e => by cases e)
      (fun _ _ e => by cases e) (fun e => by cases e))
  | r2b | r2d =>
    exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun h => kill0 h (fun _ e => by cases e)
      (fun _ _ e => by cases e) (fun e => by cases e))
  | r6b p q c =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m4_unique hrest_m4 (by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3.2.2.1 :
        mixed.map encMixed ++ [.nt (.m4 a b)] ++ [.nt .endX] =
          (g0 ++ [.nt (.n1 (.bar c))] ++ g1) ++ [.nt (.m4 p q)] ++ suf)
      rw [hm.1, hm.2.1] at h3
      cases split_encMixed_n1 hm.2.2.1.symm with | intro m1 h4 => cases h4 with | intro m2 h5 =>
        have hdec_eq : (m1 ++ [Sum.inr c] ++ m2).map decMixed = mixed.map decMixed := by
          rw [h5.1]; simp only [List.map_append, List.map_cons, decMixed]
        have hv : v = (m1 ++ [Sum.inr c] ++ m2).map encMixed ++ [.nt (.m4 a b), .nt .endX] := by
          rw [h3.2.2.2, h5.2.1, h5.2.2, hm.2.2.2]
          simp only [List.map_append, List.map_cons, encMixed, List.append_assoc,
            List.cons_append, List.nil_append]
        rw [hv]; exact SimInv.phase4 (m1 ++ [Sum.inr c] ++ m2) a b (by rw [hdec_eq]; exact hder)
  | r6c p q =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hm := split_m4_unique hrest_m4
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3.2.2.1)
      rw [hm.1, hm.2.1] at h3
      have hxe := list_split_single_tail
        (by simpa only [List.nil_append, List.cons_append, List.append_assoc] using hm.2.2.2.symm :
          [] ++ [.nt .endX] = g1 ++ [.nt .endX] ++ suf) (fun h => by cases h) h3.2.1
      have hv : v = mixed.map encMixed ++ [.tm a, .tm b] := by
        rw [h3.2.2.2, hm.2.2.1, hxe.1, hxe.2]
        simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
      cases sum_list_all_inr_or_exists_inl mixed with
      | inl hbs =>
        cases hbs with | intro bs hbs =>
          have hveq : v = (bs ++ [a, b]).map GSym.tm := by
            rw [hv, hbs]; simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]; rfl
          have hlang : G.toGrammar.Lang (bs ++ [a, b]) := by
            unfold Grammar.Lang; rw [hbs] at hder
            have hmap : (bs ++ [a, b]).map (GSym.tm : T -> GSym N T) =
                (bs.map Sum.inr).map decMixed ++ [.tm a, .tm b] := by
              simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]; rfl
            rw [hmap]; exact hder
          rw [hveq]; exact SimInv.done (bs ++ [a, b]) hlang
      | inr hinl =>
        cases hinl with | intro z hz =>
          have hmem_z : MemL (.nt (.n1 z)) v := by
            rw [hv]; exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro (.inl z) (And.intro hz rfl)))
          have hno : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) v := fun s hs h => by
            rw [hv] at h; cases List.mem_append.mp h with
            | inl hmx => exact notMem_map_encMixed mixed s hs hmx
            | inr htm =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
              cases htm with | inl e => cases e | inr e => cases e
          exact SimInv.dead v (dead_of_no_markers (hno _ (fun _ e => by cases e))
            (fun _ => hno _ (fun _ e => by cases e)) (fun _ _ => hno _ (fun _ e => by cases e))
            (fun _ _ _ => hno _ (fun _ e => by cases e)) (fun _ _ => hno _ (fun _ e => by cases e)))
            (Exists.intro (.n1 z) hmem_z)

private theorem sim_step_phase5MidP1 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 mid2 : List (GSym N T)} {A B : N} {x y : GSym N T} {idx : Nat}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hidx : idx < (kUsedN1 G).length) (hnone : forall j, j < idx -> NotMemL (n1At G j) (mid1.map alphaSym))
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ mid2 ++ [x, y]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
      [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p1 idx -> False) ->
      (Z = .prime B -> False) -> (Z = .pair3 x y -> False) ->
      NotMemL (GSym.nt Z) (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
    fun Z hn1 hm5 hpr hp3 hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (((((hp | h5) | hm1) | hpr') | hm2) | htl)
      . exact notMem_map_alphaG pre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact notMem_map_alphaG mid1 Z hn1 hm1
      . injection hpr' with e; exact hpr e
      . exact notMem_map_alphaG mid2 Z hn1 hm2
      . cases htl with | inl e => injection e with e'; exact hp3 e' | inr e => injection e with e'; exact hn1 _ e'
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c2 | r5c3 | r5d1 | r5d2
  | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e))
  | r2b | r2d | r6b =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e))
  | r5c1 A' B' C' D' i _ _ =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hrest_m5 : forall X s j, NotMemL (GSym.nt (.m5 X s j))
          (mid1.map alphaG ++ [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
        fun X s j hm2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with (((hm1 | hpr) | hm2') | htl)
          . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
          . cases hpr
          . exact notMem_map_alphaG mid2 _ (fun _ e => by cases e) hm2'
          . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3.2.2.1)
      have hA' := hm.1; have hi' := hm.2.2.1; have hrest_eq := hm.2.2.2.2
      rw [hA', hi'] at h3
      rw [hi'] at hrest_eq
      let tok : GSym (BarNT N T) T := .nt (.n1 (n1At G idx))
      cases hsp1 : splitFirst? tok (mid1.map alphaG) with
      | some p1 =>
        have hp1 := splitFirst?_some_spec tok hsp1
        have hsp_u := list_split_notMem_tail_eq (by
          rw [hp1.1] at hrest_eq
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          p1.1 ++ [tok] ++ (p1.2 ++ [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), tok]) =
            g1 ++ [tok] ++ suf) hp1.2 h3.2.1
        have hv : v = pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ p1.1 ++ [.nt (.hat (n1At G idx))] ++ p1.2 ++
            [.nt (.prime B)] ++ (mid2.map alphaG ++ [.nt (.pair3 x y), tok]) := by
          rw [h3.2.2.2, hm.2.2.2.1, hsp_u.1, hsp_u.2]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hp_n1 : forall (zs : List (GSym (BarNT N T) T)), (forall z, MemL z zs -> MemL z (mid1.map alphaG)) ->
            forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) zs := fun zs hzs s hs h =>
          notMem_map_alphaG mid1 s hs (hzs _ h)
        have hnf := dead_of_hat_before_sep (G := G) (A := A) (idx := idx) (x := n1At G idx) (B_s := B)
          (pre := pre.map alphaG) (mid1a := p1.1) (mid1b := p1.2) (sep := .prime B)
          (tail := mid2.map alphaG ++ [.nt (.pair3 x y), tok]) (fun s hs => notMem_map_alphaG pre s hs)
          (hp_n1 p1.1 (fun z hz => by rw [hp1.1]; exact List.mem_append_left _ hz))
          (hp_n1 p1.2 (fun z hz => by rw [hp1.1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
          (Or.inl rfl) (fun s hn1 hp3 _ hm2 => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
            rcases hm2 with hmd | htl
            . exact notMem_map_alphaG mid2 s hn1 hmd
            . cases htl with
              | inl e => injection e with e'; exact hp3 _ _ e'
              | inr e => injection e with e'; exact hn1 _ e')
        rw [hv]; exact SimInv.dead _ hnf (Exists.intro (.m5 A .p2 idx)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))))))))
      | none =>
        have hnm1 : NotMemL tok (mid1.map alphaG) := (splitFirst?_none_iff tok _).mp hsp1
        have hnone' : forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym) := fun j hj =>
          (Nat.lt_or_eq_of_le hj).elim (hnone j) (fun e => by rw [e]; exact notMem_map_alphaG_nt_of mid1 _ hnm1)
        cases list_split_of_notMem (by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
            (mid1.map alphaG ++ [.nt (.prime B)]) ++ (mid2.map alphaG ++ [.nt (.pair3 x y), tok]) =
              g1 ++ [tok] ++ suf) (fun hm2 => by
            simp only [List.mem_append, List.mem_singleton] at hm2
            cases hm2 with | inl h => exact hnm1 h | inr h => dsimp only [tok] at h; cases h) with
        | intro rest hr_sp =>
          have hnrest : NotMemL tok rest := fun hm2 =>
            h3.2.1 (by rw [hr_sp.1]; exact List.mem_append_right _ hm2)
          cases hsp2 : splitFirst? tok (mid2.map alphaG) with
          | some p2 =>
            have hp2 := splitFirst?_some_spec tok hsp2
            have hsp_u := list_split_notMem_tail_eq (by
              rw [hp2.1] at hr_sp; simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr_sp.2 :
              p2.1 ++ [tok] ++ (p2.2 ++ [.nt (.pair3 x y), tok]) = rest ++ [tok] ++ suf) hp2.2 hnrest
            have hp2_eq : mid2.map alphaG = p2.1 ++ [.nt (.n1 (n1At G idx))] ++ p2.2 := by
              simpa only [tok, List.append_assoc, List.cons_append, List.nil_append] using hp2.1
            cases split_alphaG_eq hp2_eq with | intro m2a h4 => cases h4 with | intro s0 h5 => cases h5 with
            | intro m2b h6 =>
              have hv : v = pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++ [.nt (.prime B)] ++
                  m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++ m2b.map alphaG ++ [.nt (.pair3 x y), tok] := by
                rw [h3.2.2.2, hm.2.2.2.1, hr_sp.1, hsp_u.1, hsp_u.2, h6.2.1, h6.2.2.2]
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [hv]; exact SimInv.phase5MidP2Mid pre A B mid1 m2a s0 m2b x y idx hidx h6.2.2.1 hnone'
                (notMem_map_alphaG_nt_of m2a _ (by rw [<- h6.2.1]; exact hp2.2))
                (by simpa only [h6.1, List.append_assoc, List.cons_append, List.nil_append] using hder)
          | none =>
            have hnm2 : NotMemL tok (mid2.map alphaG) := (splitFirst?_none_iff tok _).mp hsp2
            have hsp_u := list_split_single_tail (by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr_sp.2 :
              (mid2.map alphaG ++ [.nt (.pair3 x y)]) ++ [tok] = rest ++ [tok] ++ suf)
              (fun hm2 => by
                simp only [List.mem_append, List.mem_singleton] at hm2
                cases hm2 with | inl h => exact hnm2 h | inr h => dsimp only [tok] at h; cases h) hnrest
            have hv : v = pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++ [.nt (.prime B)] ++
                mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.hat (n1At G idx))] := by
              rw [h3.2.2.2, hm.2.2.2.1, hr_sp.1, hsp_u.1, hsp_u.2]
              simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
            rw [hv]; exact SimInv.phase5MidP2Tail pre A B mid1 mid2 x y idx hidx hnone'
              (notMem_map_alphaG_nt_of mid2 _ hnm2) hder

private theorem sim_step_phase5PenP1 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 : List (GSym N T)} {A B : N} {a : GSym N T} {idx : Nat}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hidx : idx < (kUsedN1 G).length) (hnone : forall j, j < idx -> NotMemL (n1At G j) (mid1.map alphaSym))
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B, a]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
      [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p1 idx -> False) ->
      (Z = .pair4p B a -> False) ->
      NotMemL (GSym.nt Z) (pre.map alphaG ++ [.nt (.m5 A .p1 idx)] ++ mid1.map alphaG ++
        [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) :=
    fun Z hn1 hm5 hp4 hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ((hp | h5) | hm1) | htl
      . exact notMem_map_alphaG pre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact notMem_map_alphaG mid1 Z hn1 hm1
      . cases htl with | inl e => injection e with e'; exact hp4 e' | inr e => injection e with e'; exact hn1 _ e'
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c2 | r5c3 | r5d1 | r5d2
  | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e))
  | r2b | r2d | r6b =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e))
  | r5c1 A' B' C' D' i _ _ =>
    cases matchTail_2 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro suf h3 =>
      have hrest_m5 : forall X s j, NotMemL (GSym.nt (.m5 X s j))
          (mid1.map alphaG ++ [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) := fun X s j hm2 => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with hm1 | htl
        . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
        . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3.2.2.1)
      have hA' := hm.1; have hi' := hm.2.2.1; have hrest_eq := hm.2.2.2.2
      rw [hA', hi'] at h3
      rw [hi'] at hrest_eq
      let tok : GSym (BarNT N T) T := .nt (.n1 (n1At G idx))
      cases hsp1 : splitFirst? tok (mid1.map alphaG) with
      | some p1 =>
        have hp1 := splitFirst?_some_spec tok hsp1
        have hsp_u := list_split_notMem_tail_eq (by
          rw [hp1.1] at hrest_eq
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          p1.1 ++ [tok] ++ (p1.2 ++ [.nt (.pair4p B a), tok]) = g1 ++ [tok] ++ suf) hp1.2 h3.2.1
        have hv : v = pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ p1.1 ++ [.nt (.hat (n1At G idx))] ++ p1.2 ++
            [.nt (.pair4p B a)] ++ [tok] := by
          rw [h3.2.2.2, hm.2.2.2.1, hsp_u.1, hsp_u.2]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hp_n1 : forall (zs : List (GSym (BarNT N T) T)), (forall z, MemL z zs -> MemL z (mid1.map alphaG)) ->
            forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) zs := fun zs hzs s hs h =>
          notMem_map_alphaG mid1 s hs (hzs _ h)
        have hnf := dead_of_hat_before_sep (G := G) (A := A) (idx := idx) (x := n1At G idx) (B_s := B)
          (pre := pre.map alphaG) (mid1a := p1.1) (mid1b := p1.2) (sep := .pair4p B a) (tail := [tok])
          (fun s hs => notMem_map_alphaG pre s hs)
          (hp_n1 p1.1 (fun z hz => by rw [hp1.1]; exact List.mem_append_left _ hz))
          (hp_n1 p1.2 (fun z hz => by rw [hp1.1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
          (Or.inr (Exists.intro a rfl))
          (fun s hn1 _ _ hm2 => by injection List.mem_singleton.mp hm2 with e; exact hn1 _ e)
        rw [hv]; exact SimInv.dead _ hnf (Exists.intro (.m5 A .p2 idx)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))))))))
      | none =>
        have hnm1 : NotMemL tok (mid1.map alphaG) := (splitFirst?_none_iff tok _).mp hsp1
        have hnone' : forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym) := fun j hj =>
          (Nat.lt_or_eq_of_le hj).elim (hnone j) (fun e => by rw [e]; exact notMem_map_alphaG_nt_of mid1 _ hnm1)
        have hsp_u := list_split_single_tail (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          (mid1.map alphaG ++ [.nt (.pair4p B a)]) ++ [tok] = g1 ++ [tok] ++ suf)
          (fun hm2 => by
            simp only [List.mem_append, List.mem_singleton] at hm2
            cases hm2 with | inl h => exact hnm1 h | inr h => dsimp only [tok] at h; cases h) h3.2.1
        have hv : v = pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
            [.nt (.pair4p B a), .nt (.hat (n1At G idx))] := by
          rw [h3.2.2.2, hm.2.2.2.1, hsp_u.1, hsp_u.2]
          simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
        rw [hv]; exact SimInv.phase5PenP2 pre A B mid1 a idx hidx hnone' hder

private theorem sim_step_phase5MidP2Mid {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 m2a m2b : List (GSym N T)} {A B : N} {s0 x y : GSym N T} {idx : Nat}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hidx : idx < (kUsedN1 G).length) (hs0 : alphaSym s0 = n1At G idx)
    (hnone : forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym))
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ (m2a ++ [s0] ++ m2b) ++ [x, y]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
      [.nt (.prime B)] ++ m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++ m2b.map alphaG ++
      [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p2 idx -> False) ->
      (Z = .prime B -> False) -> (Z = .hat (n1At G idx) -> False) -> (Z = .pair3 x y -> False) ->
      NotMemL (GSym.nt Z) (pre.map alphaG ++ [.nt (.m5 A .p2 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++ m2b.map alphaG ++
        [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
    fun Z hn1 hm5 hpr hht hp3 hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (((((((hp | h5) | hm1) | hpr') | hm2a) | hh) | hm2b) | htl)
      . exact notMem_map_alphaG pre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact notMem_map_alphaG mid1 Z hn1 hm1
      . injection hpr' with e; exact hpr e
      . exact notMem_map_alphaG m2a Z hn1 hm2a
      . injection hh with e; exact hht e
      . exact notMem_map_alphaG m2b Z hn1 hm2b
      . cases htl with | inl e => injection e with e'; exact hp3 e' | inr e => injection e with e'; exact hn1 _ e'
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c1 | r5c3 | r5d1 | r5d2
  | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e))
  | r2b | r2d | r6b =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e) (fun e => by cases e))
  | r5c2 A' B' C' D' i F' _ _ hF =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hrest_m5 : forall X s j, NotMemL (GSym.nt (.m5 X s j))
          (mid1.map alphaG ++ [.nt (.prime B)] ++ m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++
            m2b.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) := fun X s j hm2 => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with (((((hm1 | hpr) | hm2a) | hh) | hm2b) | htl)
        . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
        . cases hpr
        . exact notMem_map_alphaG m2a _ (fun _ e => by cases e) hm2a
        . cases hh
        . exact notMem_map_alphaG m2b _ (fun _ e => by cases e) hm2b
        . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1)
      have hA' := hm.1; have hi' := hm.2.2.1; have hrest_eq := hm.2.2.2.2
      rw [hA', hi'] at h4
      rw [hi'] at hrest_eq
      let Psep : GSym (BarNT N T) T -> Prop := fun z =>
        Exists fun B0 => z = .nt (.prime B0) \/ Exists fun a0 => z = .nt (.pair4p B0 a0)
      have hPF : Psep (.nt F') := Exists.intro B' (hF.elim (fun e => Or.inl (congrArg GSym.nt e))
        (fun ha => Or.inr (ha.elim (fun a e => Exists.intro a (congrArg GSym.nt e)))))
      have hsep := split_unique_pred Psep (Exists.intro B (Or.inl rfl)) hPF
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          mid1.map alphaG ++ [.nt (.prime B)] ++ (m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++
            m2b.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) =
            g1 ++ [.nt F'] ++ (g2 ++ [.nt (.hat (n1At G idx))] ++ suf))
        (fun _ hz => by
          cases hz with | intro _ h => cases h with
          | inl e => rw [e]; exact notMem_map_alphaG mid1 _ (fun _ h => by cases h)
          | inr ha => cases ha with | intro _ e => rw [e]; exact notMem_map_alphaG mid1 _ (fun _ h => by cases h))
        (fun _ hz hm2 => by
          have hk : forall W : BarNT N T, (forall z, W = .n1 z -> False) -> (forall z, W = .hat z -> False) ->
              (forall a b, W = .pair3 a b -> False) ->
              NotMemL (GSym.nt W) (m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++ m2b.map alphaG ++
                [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) := fun W h1 h2 h3 hm3 => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm3
            rcases hm3 with (((hm2a | hh) | hm2b) | htl)
            . exact notMem_map_alphaG m2a W h1 hm2a
            . injection hh with e; exact h2 _ e
            . exact notMem_map_alphaG m2b W h1 hm2b
            . cases htl with
              | inl e => injection e with e'; exact h3 _ _ e'
              | inr e => injection e with e'; exact h1 _ e'
          cases hz with | intro _ h => cases h with
          | inl e =>
            rw [e] at hm2
            exact hk _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) hm2
          | inr ha =>
            cases ha with | intro _ e =>
              rw [e] at hm2
              exact hk _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) hm2)
      have hF_eq : F' = .prime B := by injection hsep.1.symm
      rw [hF_eq] at h4
      have hhat := split_unique_pred (fun z => z = (.nt (.hat (n1At G idx)) : GSym (BarNT N T) T)) rfl rfl
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsep.2.2.symm :
          m2a.map alphaG ++ [.nt (.hat (n1At G idx))] ++
            (m2b.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) =
            g2 ++ [.nt (.hat (n1At G idx))] ++ suf)
        (fun _ hz => by rw [hz]; exact notMem_map_alphaG m2a _ (fun _ h => by cases h))
        (fun _ hz hm2 => by
          rw [hz] at hm2; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
          cases hm2 with
          | inl hm2b => exact notMem_map_alphaG m2b _ (fun _ h => by cases h) hm2b
          | inr htl => cases htl with | inl e => cases e | inr e => cases e)
      have hv : v = pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++ [.nt (.prime B)] ++
          (m2a ++ [s0] ++ m2b).map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))] := by
        rw [h4.2.2.2.2, hm.2.2.2.1, hsep.2.1, hhat.2.1, hhat.2.2]
        simp only [List.map_append, List.map_cons, alphaG, hs0, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase5MidP3 pre A B mid1 (m2a ++ [s0] ++ m2b) x y idx hidx hnone hder

private theorem sim_step_phase5TailP2 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 tail : List (GSym (BarNT N T) T)} {A B_s : N} {idx : Nat} {sep : BarNT N T}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (hpre : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) pre)
    (hm1 : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> NotMemL (.nt s) mid1)
    (hsep : sep = .prime B_s \/ Exists fun a => sep = .pair4p B_s a)
    (htail : forall s : BarNT N T, (forall y, s = .n1 y -> False) -> (forall a b, s = .pair3 a b -> False) ->
      NotMemL (.nt s) tail)
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre ++ [.nt (.m5 A .p2 idx)] ++ mid1 ++ [.nt sep] ++ tail ++
      [.nt (.hat (n1At G idx))]) v) :
    v = pre ++ [.nt (.m5 A .p3 idx)] ++ mid1 ++ [.nt sep] ++ tail ++ [.nt (.n1 (n1At G idx))] := by
  have ht := masopust_lhs_mem hap
  have hsep_ok : (sep = .start -> False) /\ (forall a, sep = .m0_1 a -> False) /\
      (forall a b, sep = .m0_2 a b -> False) /\ (forall a b, sep = .m4 a b -> False) /\
      (forall X st j, sep = .m5 X st j -> False) /\ (forall y, sep = .hat y -> False) /\
      (forall y, sep = .n1 y -> False) := by
    cases hsep with
    | inl e =>
      rw [e]; exact And.intro (fun h => by cases h) (And.intro (fun _ h => by cases h)
        (And.intro (fun _ _ h => by cases h) (And.intro (fun _ _ h => by cases h)
          (And.intro (fun _ _ _ h => by cases h) (And.intro (fun _ h => by cases h) (fun _ h => by cases h))))))
    | inr ha =>
      cases ha with | intro _ e =>
        rw [e]; exact And.intro (fun h => by cases h) (And.intro (fun _ h => by cases h)
          (And.intro (fun _ _ h => by cases h) (And.intro (fun _ _ h => by cases h)
            (And.intro (fun _ _ _ h => by cases h) (And.intro (fun _ h => by cases h) (fun _ h => by cases h))))))
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p2 idx -> False) ->
      (Z = .prime B_s -> False) -> (forall a, Z = .pair4p B_s a -> False) ->
      (forall a b, Z = .pair3 a b -> False) -> (Z = .hat (n1At G idx) -> False) ->
      NotMemL (GSym.nt Z) (pre ++ [.nt (.m5 A .p2 idx)] ++ mid1 ++ [.nt sep] ++ tail ++ [.nt (.hat (n1At G idx))]) :=
    fun Z hn1 hm5 hpr hp4 hp3 hht hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with ((((hp | h5) | hm1') | hs) | htl) | hh
      . exact hpre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact hm1 Z hn1 hm1'
      . injection hs with e
        exact hsep.elim (fun h => hpr (e.trans h)) (fun ha => ha.elim (fun _ h => hp4 _ (e.trans h)))
      . exact htail Z hn1 hp3 htl
      . injection hh with e; exact hht e
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c1 | r5c3 | r5d1 | r5d2
  | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e) (fun e => by cases e))
  | r2b | r2d | r6b =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
      (fun e => by cases e))
  | r5c2 A' B' C' D' i F' _ _ hF =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      let Pm5 : GSym (BarNT N T) T -> Prop := fun z => Exists fun X => Exists fun st => Exists fun j =>
        z = .nt (.m5 X st j)
      have hm := split_unique_pred Pm5 (Exists.intro A (Exists.intro .p2 (Exists.intro idx rfl)))
        (Exists.intro A' (Exists.intro .p2 (Exists.intro i rfl)))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1 :
          pre ++ [.nt (.m5 A .p2 idx)] ++ (mid1 ++ [.nt sep] ++ tail ++ [.nt (.hat (n1At G idx))]) =
            g0 ++ [.nt (.m5 A' .p2 i)] ++ (g1 ++ [.nt F'] ++ g2 ++ [.nt (.hat (n1At G i))] ++ suf))
        (fun _ hz => by
          cases hz with | intro _ h => cases h with | intro _ h => cases h with | intro _ e =>
            rw [e]; exact hpre _ (fun _ h => by cases h))
        (fun _ hz hm2 => by
          cases hz with | intro X h => cases h with | intro st h => cases h with | intro j e =>
            rw [e] at hm2; simp only [List.mem_append, List.mem_singleton] at hm2
            rcases hm2 with ((hm1' | hs) | htl) | hh
            . exact hm1 _ (fun _ h => by cases h) hm1'
            . injection hs with hs'; exact hsep_ok.2.2.2.2.1 X st j hs'.symm
            . exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) htl
            . cases hh)
      injection hm.1.symm with e1; injection e1 with eA _ ei
      rw [eA, ei] at hm h4
      let Psep : GSym (BarNT N T) T -> Prop := fun z =>
        Exists fun B0 => z = .nt (.prime B0) \/ Exists fun a0 => z = .nt (.pair4p B0 a0)
      have hPsep : Psep (.nt sep) := Exists.intro B_s (hsep.elim (fun e => Or.inl (congrArg GSym.nt e))
        (fun ha => Or.inr (ha.elim (fun a e => Exists.intro a (congrArg GSym.nt e)))))
      have hPF : Psep (.nt F') := Exists.intro B' (hF.elim (fun e => Or.inl (congrArg GSym.nt e))
        (fun ha => Or.inr (ha.elim (fun a e => Exists.intro a (congrArg GSym.nt e)))))
      have hsp := split_unique_pred Psep hPsep hPF
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hm.2.2.symm :
          mid1 ++ [.nt sep] ++ (tail ++ [.nt (.hat (n1At G idx))]) =
            g1 ++ [.nt F'] ++ (g2 ++ [.nt (.hat (n1At G idx))] ++ suf))
        (fun _ hz => by
          cases hz with | intro _ h => cases h with
          | inl e => rw [e]; exact hm1 _ (fun _ h => by cases h)
          | inr ha => cases ha with | intro _ e => rw [e]; exact hm1 _ (fun _ h => by cases h))
        (fun _ hz hm2 => by
          cases hz with | intro _ h => cases h with
          | inl e =>
            rw [e] at hm2; simp only [List.mem_append, List.mem_singleton] at hm2
            cases hm2 with
            | inl h => exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) h
            | inr h => cases h
          | inr ha =>
            cases ha with | intro _ e =>
              rw [e] at hm2; simp only [List.mem_append, List.mem_singleton] at hm2
              cases hm2 with
              | inl h => exact htail _ (fun _ h => by cases h) (fun _ _ h => by cases h) h
              | inr h => cases h)
      have hF_eq : F' = sep := by injection hsp.1.symm
      rw [hF_eq] at h4
      have hhat := list_split_single_tail (by simpa only [List.append_assoc] using hsp.2.2.symm :
          tail ++ [.nt (.hat (n1At G idx))] = g2 ++ [.nt (.hat (n1At G idx))] ++ suf)
        (htail _ (fun _ h => by cases h) (fun _ _ h => by cases h)) h4.2.2.1
      rw [h4.2.2.2.2, hm.2.1, hsp.2.1, hhat.1, hhat.2]
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem sim_step_phase5MidP3 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 mid2 : List (GSym N T)} {A B : N} {x y : GSym N T} {idx : Nat}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (_hidx : idx < (kUsedN1 G).length) (hnone : forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym))
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B] ++ mid2 ++ [x, y]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
      [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p3 idx -> False) ->
      (Z = .prime B -> False) -> (Z = .pair3 x y -> False) ->
      NotMemL (GSym.nt Z) (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
        [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
    fun Z hn1 hm5 hpr hp3 hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (((((hp | h5) | hm1) | hpr') | hm2) | htl)
      . exact notMem_map_alphaG pre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact notMem_map_alphaG mid1 Z hn1 hm1
      . injection hpr' with e; exact hpr e
      . exact notMem_map_alphaG mid2 Z hn1 hm2
      . cases htl with | inl e => injection e with e'; exact hp3 e' | inr e => injection e with e'; exact hn1 _ e'
  have hrest_n34 : forall E : BarNT N T, IsN34 E ->
      NotMemL (.nt E) (mid1.map alphaG ++ [.nt (.prime B)] ++ mid2.map alphaG) :=
    fun E hE hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm1 | hpr) | hm2
      . exact notMem_map_alphaG mid1 E (fun _ e => by rw [e] at hE; exact hE) hm1
      . injection hpr with e; rw [e] at hE; exact hE
      . exact notMem_map_alphaG mid2 E (fun _ e => by rw [e] at hE; exact hE) hm2
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c1 | r5c2 | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e))
  | r2b | r2d | r6b | r5d2 =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e))
  | r5c3 A' B' C' D' j E _ hj hEm =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hrest_m5 : forall X s k, NotMemL (GSym.nt (.m5 X s k))
          (mid1.map alphaG ++ [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
        fun X s k hm2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with (((hm1 | hpr) | hm2') | htl)
          . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
          . cases hpr
          . exact notMem_map_alphaG mid2 _ (fun _ e => by cases e) hm2'
          . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1)
      have hA' := hm.1; have hj' := hm.2.2.1; have hrest_eq := hm.2.2.2.2
      rw [hA', hj'] at h4
      rw [hj'] at hrest_eq
      let PN34 : GSym (BarNT N T) T -> Prop := fun z => Exists fun W => IsN34 W /\ z = .nt W
      have hsp := split_unique_pred PN34 (Exists.intro (.pair3 x y) (And.intro trivial rfl))
        (Exists.intro E (And.intro (mem_kUsedN34_isN34 hEm) rfl))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          (mid1.map alphaG ++ [.nt (.prime B)] ++ mid2.map alphaG) ++ [.nt (.pair3 x y)] ++ [.nt (.n1 (n1At G idx))] =
            g1 ++ [.nt E] ++ (g2 ++ [.nt (.n1 (n1At G idx))] ++ suf))
        (fun _ hz => by cases hz with | intro W h => rw [h.2]; exact hrest_n34 W h.1)
        (fun _ hz hm2 => by
          cases hz with | intro W h =>
            rw [h.2] at hm2; injection List.mem_singleton.mp hm2 with e1
            rw [e1] at h; exact h.1)
      have hE_eq : E = .pair3 x y := by injection hsp.1.symm
      rw [hE_eq] at h4
      have htail := list_split_single_tail (by simpa only [List.nil_append, List.append_assoc] using hsp.2.2.symm :
          [] ++ [.nt (.n1 (n1At G idx))] = g2 ++ [.nt (.n1 (n1At G idx))] ++ suf)
        (fun h => by cases h) h4.2.2.1
      have hv : v = pre.map alphaG ++ [.nt (.m5 A .p1 (idx + 1))] ++ mid1.map alphaG ++ [.nt (.prime B)] ++
          mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G (idx + 1)))] := by
        rw [h4.2.2.2.2, hm.2.2.2.1, hsp.2.1, htail.1, htail.2]
        simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase5MidP1 pre A B mid1 mid2 x y (idx + 1)
        (Nat.add_lt_of_lt_sub (by rw [<- hj']; exact hj))
        (fun k hk => hnone k (Nat.lt_succ_iff.mp hk)) hder
  | r5d1 A' B' C' D' E hkr hEm =>
    cases matchTail_4 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro g3 h4 => cases h4 with | intro suf h5 =>
      have hrest_m5 : forall X s k, NotMemL (GSym.nt (.m5 X s k))
          (mid1.map alphaG ++ [.nt (.prime B)] ++ mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) :=
        fun X s k hm2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with (((hm1 | hpr) | hm2') | htl)
          . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
          . cases hpr
          . exact notMem_map_alphaG mid2 _ (fun _ e => by cases e) hm2'
          . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h5.2.2.2.2.1)
      have hidx_eq : (kUsedN1 G).length - 1 = idx := hm.2.2.1
      have hm1_nil : mid1 = [] := mid1_empty_of_exhausted
        (by simpa only [List.append_assoc] using hder : G.toGrammar.Derives [.nt G.start]
          ((pre ++ [.nt A]) ++ mid1 ++ ([.nt B] ++ mid2 ++ [x, y])))
        (fun j hj => hnone j (by rw [<- hidx_eq]; exact hj))
      rw [hm.1] at h5 hkr; rw [hm1_nil] at hm hder
      have hpr := split_unique_pred (fun z => Exists fun Q => z = (.nt (.prime Q) : GSym (BarNT N T) T))
        (Exists.intro B rfl) (Exists.intro B' rfl)
        (by simpa only [List.map_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using
            hm.2.2.2.2.symm :
          [] ++ [.nt (.prime B)] ++ (mid2.map alphaG ++ [.nt (.pair3 x y), .nt (.n1 (n1At G idx))]) =
            g1 ++ [.nt (.prime B')] ++ (g2 ++ [.nt E] ++ g3 ++ [.nt (.n1 (n1At G ((kUsedN1 G).length - 1)))] ++ suf))
        (fun _ _ h => by cases h)
        (fun _ hz hm2 => by
          cases hz with | intro Q e =>
            rw [e] at hm2; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
            rcases hm2 with hm2' | htl
            . exact notMem_map_alphaG mid2 _ (fun _ h => by cases h) hm2'
            . cases htl with | inl e' => cases e' | inr e' => cases e')
      have hB : B' = B := by injection hpr.1.symm with e1; injection e1
      rw [hB] at hpr h5 hkr
      let PN34 : GSym (BarNT N T) T -> Prop := fun z => Exists fun W => IsN34 W /\ z = .nt W
      have hsp := split_unique_pred PN34 (Exists.intro (.pair3 x y) (And.intro trivial rfl))
        (Exists.intro E (And.intro (mem_kUsedN34_isN34 hEm) rfl))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpr.2.2.symm :
          mid2.map alphaG ++ [.nt (.pair3 x y)] ++ [.nt (.n1 (n1At G idx))] =
            g2 ++ [.nt E] ++ (g3 ++ [.nt (.n1 (n1At G ((kUsedN1 G).length - 1)))] ++ suf))
        (fun _ hz => by
          cases hz with | intro W h =>
            rw [h.2]; exact notMem_map_alphaG mid2 _ (fun _ h' => by rw [h'] at h; exact h.1))
        (fun _ hz hm2 => by
          cases hz with | intro W h =>
            rw [h.2] at hm2; injection List.mem_singleton.mp hm2 with e1
            rw [e1] at h; exact h.1)
      have hE_eq : E = .pair3 x y := by injection hsp.1.symm
      rw [hE_eq] at h5
      have htail := list_split_single_tail (by
          simpa only [hidx_eq, List.nil_append, List.append_assoc] using hsp.2.2.symm :
          [] ++ [.nt (.n1 (n1At G idx))] = g3 ++ [.nt (.n1 (n1At G idx))] ++ suf)
        (fun h => by cases h) (by rw [<- hidx_eq]; exact h5.2.2.2.1)
      have hv : v = encMid pre (.nt C') (.nt D' :: mid2) x y := by
        rw [h5.2.2.2.2.2, hm.2.2.2.1, hpr.2.1, hsp.2.1, htail.1, htail.2]
        simp only [encMid, List.map_cons, alphaG, alphaSym, List.append_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Mid pre (.nt C') (.nt D' :: mid2) x y (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.nil_append, List.append_assoc, List.cons_append]
          using knf_step_of _ pre (mid2 ++ [x, y]) hkr))

private theorem sim_step_phase5PenP3 {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {pre mid1 : List (GSym N T)} {A B : N} {a : GSym N T} {idx : Nat}
    {r : PSCRule (BarNT N T) T} {v : List (GSym (BarNT N T) T)}
    (_hidx : idx < (kUsedN1 G).length) (hnone : forall j, j <= idx -> NotMemL (n1At G j) (mid1.map alphaSym))
    (hder : G.toGrammar.Derives [.nt G.start] (pre ++ [.nt A] ++ mid1 ++ [.nt B, a]))
    (hr : MemL r (masopustPSCG G).rules)
    (hap : r.Applies .leftmost (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
      [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) v) : SimInv G v := by
  have ht := masopust_lhs_mem hap
  have hno_u : forall Z : BarNT N T, (forall z, Z = .n1 z -> False) -> (Z = .m5 A .p3 idx -> False) ->
      (Z = .pair4p B a -> False) ->
      NotMemL (GSym.nt Z) (pre.map alphaG ++ [.nt (.m5 A .p3 idx)] ++ mid1.map alphaG ++
        [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) :=
    fun Z hn1 hm5 hp4 hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ((hp | h5) | hm1) | htl
      . exact notMem_map_alphaG pre Z hn1 hp
      . injection h5 with e; exact hm5 e
      . exact notMem_map_alphaG mid1 Z hn1 hm1
      . cases htl with | inl e => injection e with e'; exact hp4 e' | inr e => injection e with e'; exact hn1 _ e'
  cases masopust_rule_classify hr with
  | r1a | r1b | r2a | r2c | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2 | r5c1 | r5c2 | r6a | r6c =>
    exact absurd (ht _ (List.mem_cons_self ..)) (hno_u _ (fun _ e => by cases e) (fun e => by cases e)
      (fun e => by cases e))
  | r2b | r2d | r6b | r5d1 =>
    exact absurd (ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hno_u _ (fun _ e => by cases e)
      (fun e => by cases e) (fun e => by cases e))
  | r5c3 A' B' C' D' j E _ hj hEm =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hrest_m5 : forall X s k, NotMemL (GSym.nt (.m5 X s k))
          (mid1.map alphaG ++ [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) := fun X s k hm2 => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with hm1 | htl
        . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
        . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1)
      have hA' := hm.1; have hj' := hm.2.2.1; have hrest_eq := hm.2.2.2.2
      rw [hA', hj'] at h4
      rw [hj'] at hrest_eq
      let PN34 : GSym (BarNT N T) T -> Prop := fun z => Exists fun W => IsN34 W /\ z = .nt W
      have hsp := split_unique_pred PN34 (Exists.intro (.pair4p B a) (And.intro trivial rfl))
        (Exists.intro E (And.intro (mem_kUsedN34_isN34 hEm) rfl))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest_eq.symm :
          mid1.map alphaG ++ [.nt (.pair4p B a)] ++ [.nt (.n1 (n1At G idx))] =
            g1 ++ [.nt E] ++ (g2 ++ [.nt (.n1 (n1At G idx))] ++ suf))
        (fun _ hz => by
          cases hz with | intro W h =>
            rw [h.2]; exact notMem_map_alphaG mid1 _ (fun _ h' => by rw [h'] at h; exact h.1))
        (fun _ hz hm2 => by
          cases hz with | intro W h =>
            rw [h.2] at hm2; injection List.mem_singleton.mp hm2 with e1
            rw [e1] at h; exact h.1)
      have hE_eq : E = .pair4p B a := by injection hsp.1.symm
      rw [hE_eq] at h4
      have htail := list_split_single_tail (by simpa only [List.nil_append, List.append_assoc] using hsp.2.2.symm :
          [] ++ [.nt (.n1 (n1At G idx))] = g2 ++ [.nt (.n1 (n1At G idx))] ++ suf)
        (fun h => by cases h) h4.2.2.1
      have hv : v = pre.map alphaG ++ [.nt (.m5 A .p1 (idx + 1))] ++ mid1.map alphaG ++
          [.nt (.pair4p B a), .nt (.n1 (n1At G (idx + 1)))] := by
        rw [h4.2.2.2.2, hm.2.2.2.1, hsp.2.1, htail.1, htail.2]
        simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase5PenP1 pre A B mid1 a (idx + 1)
        (Nat.add_lt_of_lt_sub (by rw [<- hj']; exact hj))
        (fun k hk => hnone k (Nat.lt_succ_iff.mp hk)) hder
  | r5d2 A' B' C' D' a' hkr =>
    cases matchTail_3 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro g1 h2 =>
    cases h2 with | intro g2 h3 => cases h3 with | intro suf h4 =>
      have hrest_m5 : forall X s k, NotMemL (GSym.nt (.m5 X s k))
          (mid1.map alphaG ++ [.nt (.pair4p B a), .nt (.n1 (n1At G idx))]) := fun X s k hm2 => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with hm1 | htl
        . exact notMem_map_alphaG mid1 _ (fun _ e => by cases e) hm1
        . cases htl with | inl e => cases e | inr e => cases e
      have hm := split_m5_unique hrest_m5
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4.2.2.2.1)
      have hidx_eq : (kUsedN1 G).length - 1 = idx := hm.2.2.1
      have hm1_nil : mid1 = [] := mid1_empty_of_exhausted
        (by simpa only [List.append_assoc] using hder : G.toGrammar.Derives [.nt G.start]
          ((pre ++ [.nt A]) ++ mid1 ++ [.nt B, a]))
        (fun j hj => hnone j (by rw [<- hidx_eq]; exact hj))
      rw [hm.1] at h4 hkr; rw [hm1_nil] at hm hder
      have hpr := split_unique_pred
        (fun z => Exists fun Q => Exists fun q => z = (.nt (.pair4p Q q) : GSym (BarNT N T) T))
        (Exists.intro B (Exists.intro a rfl)) (Exists.intro B' (Exists.intro a' rfl))
        (by simpa only [List.map_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using
            hm.2.2.2.2.symm :
          [] ++ [.nt (.pair4p B a)] ++ [.nt (.n1 (n1At G idx))] =
            g1 ++ [.nt (.pair4p B' a')] ++ (g2 ++ [.nt (.n1 (n1At G ((kUsedN1 G).length - 1)))] ++ suf))
        (fun _ _ h => by cases h)
        (fun _ hz hm2 => by
          cases hz with | intro _ h => cases h with | intro _ e =>
            rw [e] at hm2; cases List.mem_singleton.mp hm2)
      injection hpr.1.symm with e1; injection e1 with hB ha
      rw [hB, ha] at hpr h4; rw [hB] at hkr
      have htail := list_split_single_tail (by
          simpa only [hidx_eq, List.nil_append, List.append_assoc] using hpr.2.2.symm :
          [] ++ [.nt (.n1 (n1At G idx))] = g2 ++ [.nt (.n1 (n1At G idx))] ++ suf)
        (fun h => by cases h) (by rw [<- hidx_eq]; exact h4.2.2.1)
      have hv : v = encMid pre (.nt C') [] (.nt D') a := by
        rw [h4.2.2.2.2, hm.2.2.2.1, hpr.2.1, htail.1, htail.2]
        simp only [encMid, List.map_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [hv]; exact SimInv.phase0Mid pre (.nt C') [] (.nt D') a (RedStar.tail hder (by
        simpa only [KRule.toGRule, List.nil_append, List.append_assoc, List.cons_append]
          using knf_step_of _ pre [a] hkr))

/-- Single-step preservation of `SimInv G` under `(masopustPSCG G).lmStep`. -/
theorem SimInv_step {N T : Type} [DecidableEq N] [DecidableEq T] {G : KNFGrammar N T}
    {u v : List (GSym (BarNT N T) T)} (hu : SimInv G u) (hstep : (masopustPSCG G).lmStep u v) : SimInv G v := by
  cases hstep with | intro r hrh =>
  have hr := hrh.1; have hap := hrh.2
  cases hu with
  | init =>
    have ht := masopust_lhs_mem hap
    cases masopust_rule_classify hr with
    | r1a a hkr =>
      cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hsp := list_split_single_tail (by simpa only [List.nil_append] using h2.2.1 :
        [] ++ [.nt .start] = g0 ++ [.nt .start] ++ suf) (fun h => by cases h) h2.1
      rw [h2.2.2, hsp.1, hsp.2]; exact SimInv.done [a] ((knf_singleton_mem_iff G a).mpr hkr)
    | r1b B C hkr =>
      cases matchTail_1 (applies_lm_iff_matchTailLM.mp hap) with | intro g0 h1 => cases h1 with | intro suf h2 =>
      have hsp := list_split_single_tail (by simpa only [List.nil_append] using h2.2.1 :
        [] ++ [.nt .start] = g0 ++ [.nt .start] ++ suf) (fun h => by cases h) h2.1
      rw [h2.2.2, hsp.1, hsp.2]; exact SimInv.phase0Pen [] (.nt B) (.nt C) (RedStar.single (knf_step_of _ [] [] hkr))
    | r2a | r2b | r2c | r2d | r3a | r3b | r3c | r4a | r4b | r4c | r5a | r5b1 | r5b2
    | r5c1 | r5c2 | r5c3 | r5d1 | r5d2 | r6a | r6b | r6c =>
      cases List.mem_singleton.mp (ht _ (List.mem_cons_self ..))
  | done w _ =>
    have ht := masopust_lhs_mem hap
    cases hrl : r.lhs with
    | nil => exact absurd hrl (masopustPSCG_isPropagating G r hr).1
    | cons Z _ =>
      have hm := ht Z (by rw [hrl]; exact List.mem_cons_self ..)
      cases List.mem_map.mp hm with | intro _ h => cases h.2
  | dead _ hnf _ => exact absurd (Exists.intro r (And.intro hr hap)) (hnf v)
  | phase0Mid pre cur mid x y hder => exact sim_step_phase0Mid hder hr hap
  | phase0Pen pre x y hder => exact sim_step_phase0Pen hder hr hap
  | phase4 mixed a b hder => exact sim_step_phase4 hder hr hap
  | phase5MidP1 pre A B mid1 mid2 x y idx hidx hnone hder => exact sim_step_phase5MidP1 hidx hnone hder hr hap
  | phase5MidP2Mid pre A B mid1 m2a s0 m2b x y idx hidx hs0 hnone _ hder =>
    exact sim_step_phase5MidP2Mid hidx hs0 hnone hder hr hap
  | phase5MidP2Tail pre A B mid1 mid2 x y idx hidx hnone _ hder =>
    have hv := sim_step_phase5TailP2 (sep := .prime B) (tail := mid2.map alphaG ++ [.nt (.pair3 x y)])
      (fun s hn1 => notMem_map_alphaG pre s hn1) (fun s hn1 => notMem_map_alphaG mid1 s hn1) (Or.inl rfl)
      (fun s hn1 hp3 hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        cases hm with | inl h => exact notMem_map_alphaG mid2 s hn1 h | inr h => injection h with e; exact hp3 _ _ e)
      hr (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hap)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
    rw [hv]; simpa only [List.append_assoc, List.cons_append, List.nil_append]
      using SimInv.phase5MidP3 pre A B mid1 mid2 x y idx hidx hnone hder
  | phase5MidP3 pre A B mid1 mid2 x y idx hidx hnone hder => exact sim_step_phase5MidP3 hidx hnone hder hr hap
  | phase5PenP1 pre A B mid1 a idx hidx hnone hder => exact sim_step_phase5PenP1 hidx hnone hder hr hap
  | phase5PenP2 pre A B mid1 a idx hidx hnone hder =>
    have hv := sim_step_phase5TailP2 (sep := .pair4p B a) (tail := [])
      (fun s hn1 => notMem_map_alphaG pre s hn1) (fun s hn1 => notMem_map_alphaG mid1 s hn1)
      (Or.inr (Exists.intro a rfl)) (fun _ _ _ hm => by cases hm)
      hr (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hap)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
    rw [hv]; simpa only [List.append_assoc, List.cons_append, List.nil_append]
      using SimInv.phase5PenP3 pre A B mid1 a idx hidx hnone hder
  | phase5PenP3 pre A B mid1 a idx hidx hnone hder => exact sim_step_phase5PenP3 hidx hnone hder hr hap

/-- Soundness of `masopustPSCG G`: `(masopustPSCG G).langLM w -> G.toGrammar.Lang w`. -/
theorem masopustPSCG_sound {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {w : List T} (hw : (masopustPSCG G).langLM w) : G.toGrammar.Lang w := by
  have hinv : SimInv G (w.map GSym.tm) := by
    suffices forall s, RedStar (masopustPSCG G).lmStep [.nt .start] s -> SimInv G s from this (w.map GSym.tm) hw
    intro s hs; induction hs with
    | refl => exact SimInv.init
    | tail _ hstep ih => exact SimInv_step ih hstep
  have no_nt : forall {s : List (GSym (BarNT N T) T)} {x : BarNT N T},
      s = w.map GSym.tm -> MemL (.nt x) s -> False := fun heq hm => by
    rw [heq] at hm; cases List.mem_map.mp hm with | intro _ h => cases h.2
  have hind : forall (xs ys : List T), xs.map (GSym.tm : T -> GSym (BarNT N T) T) = ys.map GSym.tm -> xs = ys := by
    intro xs; induction xs with
    | nil => intro ys h; cases ys <;> cases h; rfl
    | cons _ _ ih =>
      intro ys h; cases ys with | nil => cases h | cons _ _ =>
        injection h with h1 h2; injection h1 with h1'; rw [h1', ih _ h2]
  suffices forall s, SimInv G s -> s = w.map GSym.tm -> G.toGrammar.Lang w from this (w.map GSym.tm) hinv rfl
  intro s hs heq
  cases hs with
  | init => exact absurd (List.mem_cons_self ..) (no_nt heq)
  | done w' hw' => rw [<- hind w' w heq]; exact hw'
  | dead _ _ hex => cases hex with | intro _ hx => exact absurd hx (no_nt heq)
  | phase0Mid _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase0Pen _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase4 _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5MidP1 _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5MidP2Mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5MidP2Tail _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5MidP3 _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5PenP1 _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5PenP2 _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)
  | phase5PenP3 _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (no_nt heq)

/-- Masopust-Techet (2008) Theorem 1 (`L(CS) <= L(PSC, lm)`): `L(masopustPSCG G, lm) = L(G)`. -/
theorem masopustPSCG_lang {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) (w : List T) : (masopustPSCG G).langLM w <-> G.toGrammar.Lang w :=
  Iff.intro (masopustPSCG_sound G) (masopustPSCG_complete G)

end PNP.MasopustT08
