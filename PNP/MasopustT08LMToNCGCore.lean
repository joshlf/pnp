/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MasopustT08LeftmostCompletenessCore

/-!
# Direct Propagating Leftmost SCG to Noncontracting Grammar (`pscgLMToNCG`)

Formalizes the direct linear-bounded-style noncontracting simulation `pscgLMToNCG` of any
propagating scattered context grammar under leftmost derivations (`L(PSC, lm) <= L(CS)`),
without invoking external normal-form theorems.

## Main Components

1. **Boundary-Tagged Cell Machine (`Section 1`):**
   - `LTag`, `RTag`, `HeadState`, `NCGCell`, `NCGNT`, `ChainTape`, and `expandCells`.
   - `pscgLMToNCG P`, `NCGRuleShape`, `ncg_rule_classify`, and unconditional noncontracting
     correctness `pscgLMToNCG_isNCG`.
2. **Completeness (`Section 2`):**
   - `P.langLM w -> (pscgLMToNCG P).Lang w` via left-to-right scan, match, reset, and unwrap.
3. **Soundness, Equivalence, and CSG Composition (`Section 3`):**
   - `ExactMatchTailLM`, structural invariant `SimInvNCG`, `pscgLMToNCG_sound`,
     `pscgLMToNCG_lang`, `pscgLMToCSG`, `pscgLMToCSG_isCSG`, and `pscgLMToCSG_lang`.
-/

set_option autoImplicit false

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Boundary-Tagged Cells, Rules, and `IsNCG` -/

/-- Left-boundary tag on a tape cell (`left` iff at index `0`). -/
inductive LTag : Type where
  | left
  | mid
  deriving DecidableEq, Repr

/-- Right-boundary tag on a tape cell (`right` iff at the final index). -/
inductive RTag : Type where
  | mid
  | right
  deriving DecidableEq, Repr

/-- Single-token scanner head state stored inside an `NCGCell`. -/
inductive HeadState (N T : Type) : Type where
  | plain : HeadState N T
  | idle : HeadState N T
  | scan : PSCRule N T -> Nat -> HeadState N T
  | reset : HeadState N T
  | unwrap : HeadState N T
  deriving DecidableEq, Repr

/-- Tape cell carrying boundary tags, head state, and underlying `P`-symbol. -/
structure NCGCell (N T : Type) : Type where
  -- Left-boundary tag (`left` only at the first tape cell).
  ltag : LTag
  -- Right-boundary tag (`right` only at the last tape cell).
  rtag : RTag
  -- Active head state (`plain` everywhere except at the unique head cell).
  head : HeadState N T
  -- Underlying `P`-grammar symbol stored at this cell.
  sym : GSym N T
  deriving DecidableEq, Repr

/-- Nonterminal alphabet of `pscgLMToNCG P`: initial symbol `init` or a tagged tape cell. -/
inductive NCGNT (N T : Type) : Type where
  | init : NCGNT N T
  | cell : NCGCell N T -> NCGNT N T
  deriving DecidableEq, Repr

/-- Embeds an `NCGCell` into `GSym (NCGNT N T) T`. -/
abbrev cellNT {N T : Type} (c : NCGCell N T) : GSym (NCGNT N T) T :=
  .nt (.cell c)

/-- Finite enumeration of all `GSym N T` symbols appearing in `P.start` or `P.rules`. -/
def pscUsedV {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GSym N T) :=
  P.usedNTs.map GSym.nt ++ P.usedTerms.map GSym.tm

/-- Every symbol appearing in a sentential form derived from `[.nt P.start]` lies in `pscUsedV P`. -/
theorem psc_mem_usedV_of_derives {N T : Type} [DecidableEq N] [DecidableEq T]
    {mode : MatchMode} {P : PSCG N T} {w : List (GSym N T)}
    (hd : RedStar (PSCG.Step mode P) [.nt P.start] w) {s : GSym N T} (hs : MemL s w) :
    MemL s (pscUsedV P) := by
  have hm := P.mem_used_of_derives hd s hs
  cases s with
  | nt A => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro A (And.intro hm rfl)))
  | tm a => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro a (And.intro hm rfl)))

/-- Boolean propagating check for a `PSCRule`. -/
def PSCRule.isPropB {N T : Type} (r : PSCRule N T) : Bool :=
  !r.lhs.isEmpty && (r.lhs.length == r.rhs.length) && r.rhs.all (fun x => !x.isEmpty)

/-- `r.isPropB = true` implies `r.IsPropagating`. -/
theorem PSCRule.isPropagating_of_isPropB {N T : Type} {r : PSCRule N T}
    (hb : r.isPropB = true) : r.IsPropagating := by
  unfold PSCRule.isPropB at hb
  have h12 := Bool.and_eq_true_iff.mp hb
  have h1 := Bool.and_eq_true_iff.mp h12.1
  have hne : Ne r.lhs [] := fun he => by rw [he] at h1; cases h1.1
  have hlen : r.lhs.length = r.rhs.length := beq_iff_eq.mp h1.2
  have hrhs : forall x, MemL x r.rhs -> Ne x [] := fun x hx hnil => by
    have hall := List.all_eq_true.mp h12.2 x hx
    rw [hnil] at hall; cases hall
  exact And.intro hne (And.intro hlen hrhs)

/-- `r.IsPropagating` implies `r.isPropB = true`. -/
theorem PSCRule.isPropB_of_isPropagating {N T : Type} {r : PSCRule N T}
    (hp : r.IsPropagating) : r.isPropB = true := by
  unfold PSCRule.isPropB
  have hneB : (!r.lhs.isEmpty) = true := by
    cases h : r.lhs with
    | nil => exact absurd h hp.1
    | cons _ _ => rfl
  have hlenB : (r.lhs.length == r.rhs.length) = true := beq_iff_eq.mpr hp.2.1
  have hallB : (r.rhs.all (fun x => !x.isEmpty)) = true := List.all_eq_true.mpr (fun x hx => by
    cases h : x with
    | nil => exact absurd h (hp.2.2 x hx)
    | cons _ _ => rfl)
  rw [hneB, hlenB, hallB]; rfl

/-- Boundary-consistent nonempty tape invariant `ChainTape lt rt cs`. -/
def ChainTape {N T : Type} (lt : LTag) (rt : RTag) : List (NCGCell N T) -> Prop
  | [] => False
  | [c] => c.ltag = lt /\ c.rtag = rt
  | c :: d :: cs => c.ltag = lt /\ c.rtag = .mid /\ ChainTape .mid rt (d :: cs)

/-- Predicate asserting every cell in `cs` has `head = .plain`. -/
def AllPlain {N T : Type} (cs : List (NCGCell N T)) : Prop :=
  forall c, MemL c cs -> c.head = .plain

/-- `AllPlain` splits over list concatenation. -/
theorem allPlain_append {N T : Type} {xs ys : List (NCGCell N T)} :
    AllPlain (xs ++ ys) <-> AllPlain xs /\ AllPlain ys := by
  constructor
  . intro h
    exact And.intro (fun c hc => h c (List.mem_append_left _ hc))
      (fun c hc => h c (List.mem_append_right _ hc))
  . intro h c hc
    cases List.mem_append.mp hc with
    | inl hx => exact h.1 c hx
    | inr hy => exact h.2 c hy

/-- `ChainTape lt rt (xs ++ ys)` decomposes into left `.mid` and right `.mid` chains when both nonempty. -/
theorem chainTape_append_iff {N T : Type} {lt : LTag} {rt : RTag} :
    forall {xs ys : List (NCGCell N T)}, Ne xs [] -> Ne ys [] ->
      (ChainTape lt rt (xs ++ ys) <-> ChainTape lt .mid xs /\ ChainTape .mid rt ys)
  | [], _, hx, _ => absurd rfl hx
  | [x], y :: ys, _, _ => by
    simp only [List.singleton_append, ChainTape]
    exact Iff.intro (fun h => And.intro (And.intro h.1 h.2.1) h.2.2)
      (fun h => And.intro h.1.1 (And.intro h.1.2 h.2))
  | x :: x2 :: xs', y :: ys, _, _ => by
    have ih := chainTape_append_iff (lt := .mid) (rt := rt) (xs := x2 :: xs') (ys := y :: ys)
      (fun h => by cases h) (fun h => by cases h)
    simp only [List.cons_append, ChainTape] at ih |-
    exact Iff.intro
      (fun h => let hsub := ih.mp h.2.2; And.intro (And.intro h.1 (And.intro h.2.1 hsub.1)) hsub.2)
      (fun h => And.intro h.1.1 (And.intro h.1.2.1 (ih.mpr (And.intro h.1.2.2 h.2))))
  | _, [], _, hy => absurd rfl hy

/-- Leftmost cell of a `ChainTape lt rt (pre ++ [c] ++ suf)` has `c.ltag = lt` iff `pre = []`. -/
theorem chainTape_ltag_split {N T : Type} {lt : LTag} {rt : RTag} {pre suf : List (NCGCell N T)}
    {c : NCGCell N T} (hc : ChainTape lt rt (pre ++ [c] ++ suf)) :
    (pre = [] -> c.ltag = lt) /\ (Ne pre [] -> c.ltag = .mid) := by
  constructor
  . intro hp; subst hp; cases suf with
    | nil => exact hc.1
    | cons _ _ => exact hc.1
  . intro hne
    have hc' : ChainTape lt rt (pre ++ ([c] ++ suf)) := by simpa only [List.append_assoc] using hc
    have h1 := (chainTape_append_iff (xs := pre) (ys := [c] ++ suf) hne (fun h => by cases h)).mp hc'
    cases suf with
    | nil => exact h1.2.1
    | cons _ _ => exact h1.2.1

/-- Rightmost cell of a `ChainTape lt rt (pre ++ [c] ++ suf)` has `c.rtag = rt` iff `suf = []`. -/
theorem chainTape_rtag_split {N T : Type} {lt : LTag} {rt : RTag} {pre suf : List (NCGCell N T)}
    {c : NCGCell N T} (hc : ChainTape lt rt (pre ++ [c] ++ suf)) :
    (suf = [] -> c.rtag = rt) /\ (Ne suf [] -> c.rtag = .mid) := by
  have hcm : ChainTape .mid rt ([c] ++ suf) \/ (pre = [] /\ ChainTape lt rt ([c] ++ suf)) := by
    cases pre with
    | nil => exact Or.inr (And.intro rfl (by simpa only [List.nil_append] using hc))
    | cons p ps =>
      have hc' : ChainTape lt rt ((p :: ps) ++ ([c] ++ suf)) := by
        simpa only [List.append_assoc] using hc
      exact Or.inl ((chainTape_append_iff (xs := p :: ps) (ys := [c] ++ suf)
        (fun h => by cases h) (fun h => by cases h)).mp hc').2
  constructor
  . intro hs; subst hs; cases hcm with
    | inl hm => exact hm.2
    | inr hm => exact hm.2.2
  . intro hne
    cases suf with
    | nil => exact absurd rfl hne
    | cons _ _ => cases hcm with
      | inl hm => exact hm.2.1
      | inr hm => exact hm.2.2.1

/-- Forces `pre = []` when `c.ltag = .left` in `ChainTape .left rt (pre ++ [c] ++ suf)`. -/
theorem chainTape_pre_nil_of_left {N T : Type} {rt : RTag} {pre suf : List (NCGCell N T)}
    {c : NCGCell N T} (hc : ChainTape .left rt (pre ++ [c] ++ suf)) (hl : c.ltag = .left) : pre = [] := by
  cases pre with
  | nil => rfl
  | cons _ _ =>
    have hmid := (chainTape_ltag_split hc).2 (fun h => by cases h)
    rw [hl] at hmid; cases hmid

/-- Forces `pre != []` when `c.ltag = .mid` in `ChainTape .left rt (pre ++ [c] ++ suf)`. -/
theorem chainTape_pre_ne_nil_of_mid {N T : Type} {rt : RTag} {pre suf : List (NCGCell N T)}
    {c : NCGCell N T} (hc : ChainTape .left rt (pre ++ [c] ++ suf)) (hm : c.ltag = .mid) : Ne pre [] := by
  intro hp; have hl := (chainTape_ltag_split hc).1 hp; rw [hm] at hl; cases hl

/-- Forces `suf = []` when `c.rtag = .right` in `ChainTape lt .right (pre ++ [c] ++ suf)`. -/
theorem chainTape_suf_nil_of_right {N T : Type} {lt : LTag} {pre suf : List (NCGCell N T)}
    {c : NCGCell N T} (hc : ChainTape lt .right (pre ++ [c] ++ suf)) (hr : c.rtag = .right) : suf = [] := by
  cases suf with
  | nil => rfl
  | cons _ _ =>
    have hmid := (chainTape_rtag_split hc).2 (fun h => by cases h)
    rw [hr] at hmid; cases hmid

/-- Replaces a nonempty slice `mid1` inside `ChainTape lt rt` with `mid2` having identical local tags. -/
theorem chainTape_replace_mid {N T : Type} {lt : LTag} {rt : RTag}
    {pre mid1 mid2 suf : List (NCGCell N T)} (hc : ChainTape lt rt (pre ++ mid1 ++ suf))
    (hm1 : Ne mid1 [])
    (hrep : forall lt0 rt0, ChainTape lt0 rt0 mid1 -> ChainTape lt0 rt0 mid2) :
    ChainTape lt rt (pre ++ mid2 ++ suf) := by
  have hmid2_ne : Ne mid2 [] := by
    cases pre with
    | nil =>
      cases suf with
      | nil =>
        simp only [List.nil_append, List.append_nil] at hc
        exact fun hnil => by have := hrep lt rt hc; rw [hnil] at this; exact this
      | cons _ _ =>
        simp only [List.nil_append] at hc
        have hs := (chainTape_append_iff hm1 (fun h => by cases h)).mp hc
        have ht := hrep lt .mid hs.1
        exact fun hnil => by rw [hnil] at ht; exact ht
    | cons p ps =>
      have hc' : ChainTape lt rt ((p :: ps) ++ (mid1 ++ suf)) := by simpa only [List.append_assoc] using hc
      have hs1 := (chainTape_append_iff (xs := p :: ps) (ys := mid1 ++ suf) (fun h => by cases h)
        (fun h => hm1 (List.append_eq_nil_iff.mp h).1)).mp hc'
      cases suf with
      | nil =>
        simp only [List.append_nil] at hs1
        have ht := hrep .mid rt hs1.2
        exact fun hnil => by rw [hnil] at ht; exact ht
      | cons _ _ =>
        have hs2 := (chainTape_append_iff hm1 (fun h => by cases h)).mp hs1.2
        have ht := hrep .mid .mid hs2.1
        exact fun hnil => by rw [hnil] at ht; exact ht
  cases pre with
  | nil =>
    cases suf with
    | nil => simpa only [List.nil_append, List.append_nil] using hrep lt rt (by
        simpa only [List.nil_append, List.append_nil] using hc)
    | cons _ _ =>
      simp only [List.nil_append] at hc |-
      have hs := (chainTape_append_iff hm1 (fun h => by cases h)).mp hc
      exact (chainTape_append_iff hmid2_ne (fun h => by cases h)).mpr (And.intro (hrep lt .mid hs.1) hs.2)
  | cons p ps =>
    have hc' : ChainTape lt rt ((p :: ps) ++ (mid1 ++ suf)) := by simpa only [List.append_assoc] using hc
    have hs1 := (chainTape_append_iff (xs := p :: ps) (ys := mid1 ++ suf) (fun h => by cases h)
      (fun h => hm1 (List.append_eq_nil_iff.mp h).1)).mp hc'
    cases suf with
    | nil =>
      simp only [List.append_nil] at hs1 |-
      exact (chainTape_append_iff (fun h => by cases h) hmid2_ne).mpr (And.intro hs1.1 (hrep .mid rt hs1.2))
    | cons _ _ =>
      have hs2 := (chainTape_append_iff hm1 (fun h => by cases h)).mp hs1.2
      have hmid_new := (chainTape_append_iff hmid2_ne (fun h => by cases h)).mpr
        (And.intro (hrep .mid .mid hs2.1) hs2.2)
      have hfull := (chainTape_append_iff (fun h => by cases h)
        (fun h => hmid2_ne (List.append_eq_nil_iff.mp h).1)).mpr (And.intro hs1.1 hmid_new)
      simpa only [List.append_assoc] using hfull

/-- Expands all cells after the first cell with `.plain` heads and trailing right tag `rt`. -/
def expandTail {N T : Type} (rt : RTag) : List (GSym N T) -> List (NCGCell N T)
  | [] => []
  | [s] => [{ ltag := .mid, rtag := rt, head := .plain, sym := s }]
  | s :: s2 :: rest => { ltag := .mid, rtag := .mid, head := .plain, sym := s } :: expandTail rt (s2 :: rest)

/-- Expands a symbol list into tagged `NCGCell`s with leading `(lt, h0)` and trailing `rt`. -/
def expandCells {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T) :
    List (GSym N T) -> List (NCGCell N T)
  | [] => []
  | [s] => [{ ltag := lt, rtag := rt, head := h0, sym := s }]
  | s :: s2 :: rest => { ltag := lt, rtag := .mid, head := h0, sym := s } :: expandTail rt (s2 :: rest)

/-- `expandTail` preserves length. -/
theorem expandTail_length {N T : Type} (rt : RTag) :
    forall (xs : List (GSym N T)), (expandTail rt xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: s2 :: rest => congrArg Nat.succ (expandTail_length rt (s2 :: rest))

/-- `expandCells` preserves length. -/
theorem expandCells_length {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T) :
    forall (xs : List (GSym N T)), (expandCells lt rt h0 xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: s2 :: rest => congrArg Nat.succ (expandTail_length rt (s2 :: rest))

/-- `expandTail` decodes back to the original symbol list via `NCGCell.sym`. -/
theorem expandTail_map_sym {N T : Type} (rt : RTag) :
    forall (xs : List (GSym N T)), (expandTail rt xs).map NCGCell.sym = xs
  | [] => rfl
  | [_] => rfl
  | _ :: s2 :: rest => congrArg (List.cons _) (expandTail_map_sym rt (s2 :: rest))

/-- `expandCells` decodes back to the original symbol list via `NCGCell.sym`. -/
theorem expandCells_map_sym {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T) :
    forall (xs : List (GSym N T)), (expandCells lt rt h0 xs).map NCGCell.sym = xs
  | [] => rfl
  | [_] => rfl
  | _ :: s2 :: rest => congrArg (List.cons _) (expandTail_map_sym rt (s2 :: rest))

/-- Every cell emitted by `expandTail` has `head = .plain`. -/
theorem expandTail_allPlain {N T : Type} (rt : RTag) :
    forall (xs : List (GSym N T)), AllPlain (expandTail rt xs)
  | [] => fun _ hm => by cases hm
  | [_] => fun _ hm => by simp only [expandTail, List.mem_singleton] at hm; rw [hm]
  | _ :: s2 :: rest => fun c hm => by
    simp only [expandTail, List.mem_cons] at hm
    cases hm with
    | inl h => rw [h]
    | inr h => exact expandTail_allPlain rt (s2 :: rest) c h

/-- Every nonempty `expandTail` satisfies `ChainTape .mid rt`. -/
theorem expandTail_chainTape {N T : Type} (rt : RTag) :
    forall (xs : List (GSym N T)), Ne xs [] -> ChainTape .mid rt (expandTail rt xs)
  | [], h => absurd rfl h
  | [_], _ => And.intro rfl rfl
  | _ :: s2 :: rest, _ => by
    have ih := expandTail_chainTape rt (s2 :: rest) (fun h => by cases h)
    cases rest <;> exact And.intro rfl (And.intro rfl ih)

/-- Every nonempty `expandCells` satisfies `ChainTape lt rt`. -/
theorem expandCells_chainTape {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T) :
    forall (xs : List (GSym N T)), Ne xs [] -> ChainTape lt rt (expandCells lt rt h0 xs)
  | [], h => absurd rfl h
  | [_], _ => And.intro rfl rfl
  | _ :: s2 :: rest, _ => by
    have ih := expandTail_chainTape rt (s2 :: rest) (fun h => by cases h)
    cases rest <;> exact And.intro rfl (And.intro rfl ih)

/-- Splits `expandCells lt rt h0 (y :: ys)` into head cell + `expandTail rt ys`. -/
theorem expandCells_cons {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T)
    (y : GSym N T) (ys : List (GSym N T)) :
    expandCells lt rt h0 (y :: ys) =
      { ltag := lt, rtag := match ys with | [] => rt | _ :: _ => .mid, head := h0, sym := y } ::
        expandTail rt ys := by
  cases ys <;> rfl

/-- Splits `expandTail rt (xs ++ ys)` when `xs` is nonempty. -/
theorem expandTail_append_right {N T : Type} (rt : RTag) :
    forall (xs ys : List (GSym N T)), Ne xs [] ->
      expandTail rt (xs ++ ys) =
        expandTail (match ys with | [] => rt | _ :: _ => .mid) xs ++ expandTail rt ys
  | [], _, hne => absurd rfl hne
  | [a], [], _ => by simp only [List.append_nil, expandTail]
  | [a], z :: zs, _ => by simp only [List.singleton_append, expandTail]
  | a :: a2 :: rest, ys, _ => by
    have ih := expandTail_append_right rt (a2 :: rest) ys (fun h => by cases h)
    simp only [List.cons_append, expandTail] at ih |-
    rw [ih]

/-- Splits `expandCells lt rt h0 (xs ++ ys)` when `xs` is nonempty. -/
theorem expandCells_append_right {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T) :
    forall (xs ys : List (GSym N T)), Ne xs [] ->
      expandCells lt rt h0 (xs ++ ys) =
        expandCells lt (match ys with | [] => rt | _ :: _ => .mid) h0 xs ++ expandTail rt ys
  | [], _, hne => absurd rfl hne
  | [a], [], _ => by simp only [List.append_nil, expandCells, expandTail]
  | [a], z :: zs, _ => by simp only [List.singleton_append, expandCells]
  | a :: a2 :: rest, ys, _ => by
    have ht := expandTail_append_right rt (a2 :: rest) ys (fun h => by cases h)
    simp only [List.cons_append, expandCells] at ht |-
    rw [ht]

/-- Splits `expandCells lt rt h0 (xs ++ ys)` into two `expandCells` when both are nonempty. -/
theorem expandCells_append_both {N T : Type} (lt : LTag) (rt : RTag) (h0 : HeadState N T)
    {xs ys : List (GSym N T)} (hx : Ne xs []) (hy : Ne ys []) :
    expandCells lt rt h0 (xs ++ ys) =
      expandCells lt .mid h0 xs ++ expandCells .mid rt .plain ys := by
  cases ys with
  | nil => exact absurd rfl hy
  | cons y ys' =>
    have h1 := expandCells_append_right lt rt h0 xs (y :: ys') hx
    cases ys' <;> simpa only [expandCells_cons, expandTail] using h1

/-- Target head state after finishing a scan at left tag `lt` (`idle` at `.left`, `reset` at `.mid`). -/
def resetHeadOfLTag {N T : Type} : LTag -> HeadState N T
  | .left => .idle
  | .mid => .reset

/-- Available left boundary tags (`[.left, .mid]`). -/
def allLTags : List LTag := [.left, .mid]

/-- Available right boundary tags (`[.mid, .right]`). -/
def allRTags : List RTag := [.mid, .right]

/-- Group 0 initialization rule `[.nt .init] -> [cell (.left, .right, .idle, .nt P.start)]`. -/
def ncgInitRule {N T : Type} (P : PSCG N T) : GRule (NCGNT N T) T :=
  { lhs := [.nt .init], rhs := [cellNT { ltag := .left, rtag := .right, head := .idle, sym := (.nt P.start) }] }

/-- Group 1 launch rules transitioning `.idle` at `.left` into `.scan r 0`. -/
def ncgLaunchRules {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GRule (NCGNT N T) T) :=
  P.rules.flatMap fun r =>
    if r.isPropB then
      allRTags.flatMap fun rt => (pscUsedV P).map fun s =>
        { lhs := [cellNT (NCGCell.mk .left rt .idle s)], rhs := [cellNT (NCGCell.mk .left rt (.scan r 0) s)] }
    else []

/-- Group 2 skip rules advancing `.scan r i` right across symbols distinct from `.nt r.lhs[i]`. -/
def ncgSkipRules {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GRule (NCGNT N T) T) :=
  P.rules.flatMap fun r =>
    if r.isPropB then
      (List.range r.lhs.length).flatMap fun i =>
        let Ai := nthOr P.start r.lhs i
        allLTags.flatMap fun lt => (pscUsedV P).flatMap fun s =>
          if s = .nt Ai then []
          else allRTags.flatMap fun drt => (pscUsedV P).map fun ds =>
            { lhs := [cellNT (NCGCell.mk lt .mid (.scan r i) s), cellNT (NCGCell.mk .mid drt .plain ds)],
              rhs := [cellNT (NCGCell.mk lt .mid .plain s), cellNT (NCGCell.mk .mid drt (.scan r i) ds)] }
    else []

/-- Group 3 match rules replacing `.nt r.lhs[i]` by `expandCells` of `r.rhs[i]`. -/
def ncgMatchRules {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GRule (NCGNT N T) T) :=
  P.rules.flatMap fun r =>
    if r.isPropB then
      (List.range r.lhs.length).flatMap fun i =>
        let Ai := nthOr P.start r.lhs i
        match nthOr [] r.rhs i with
        | [] => []
        | y :: ys =>
          if i + 1 = r.lhs.length then
            allLTags.flatMap fun lt => allRTags.map fun rt =>
              { lhs := [cellNT (NCGCell.mk lt rt (.scan r i) (.nt Ai))],
                rhs := (expandCells lt rt (resetHeadOfLTag lt) (y :: ys)).map cellNT }
          else
            allLTags.flatMap fun lt => allRTags.flatMap fun drt => (pscUsedV P).map fun ds =>
              { lhs := [cellNT (NCGCell.mk lt .mid (.scan r i) (.nt Ai)), cellNT (NCGCell.mk .mid drt .plain ds)],
                rhs := (expandCells lt .mid .plain (y :: ys)).map cellNT ++
                  [cellNT (NCGCell.mk .mid drt (.scan r (i + 1)) ds)] }
    else []

/-- Group 4 reset rules sweeping `.reset` leftward back to index `0` where it becomes `.idle`. -/
def ncgResetRules {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GRule (NCGNT N T) T) :=
  allLTags.flatMap fun lt => (pscUsedV P).flatMap fun bs => allRTags.flatMap fun crt => (pscUsedV P).map fun cs =>
    { lhs := [cellNT (NCGCell.mk lt .mid .plain bs), cellNT (NCGCell.mk .mid crt .reset cs)],
      rhs := [cellNT (NCGCell.mk lt .mid (resetHeadOfLTag lt) bs), cellNT (NCGCell.mk .mid crt .plain cs)] }

/-- Group 5 unwrap rules converting an `.idle`/`.unwrap` tape of terminals into `w.map GSym.tm`. -/
def ncgUnwrapRules {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : List (GRule (NCGNT N T) T) :=
  let modes : List (Prod LTag (HeadState N T)) := [(.left, .idle), (.mid, .unwrap)]
  P.usedTerms.flatMap fun a => modes.flatMap fun mh =>
    { lhs := [cellNT (NCGCell.mk mh.1 .right mh.2 (.tm a))], rhs := [.tm a] } ::
    (allRTags.flatMap fun drt => (pscUsedV P).map fun ds =>
      { lhs := [cellNT (NCGCell.mk mh.1 .mid mh.2 (.tm a)), cellNT (NCGCell.mk .mid drt .plain ds)],
        rhs := [.tm a, cellNT (NCGCell.mk .mid drt .unwrap ds)] })

/-- Direct noncontracting grammar `pscgLMToNCG P` simulating leftmost derivations of `P`. -/
def pscgLMToNCG {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) : Grammar (NCGNT N T) T where
  start := .init
  rules := ncgInitRule P :: (ncgLaunchRules P ++ ncgSkipRules P ++ ncgMatchRules P ++
    ncgResetRules P ++ ncgUnwrapRules P)

/-- Structural classification of every rule in `(pscgLMToNCG P).rules`. -/
inductive NCGRuleShape {N T : Type} (P : PSCG N T) : GRule (NCGNT N T) T -> Prop where
  | rInit : NCGRuleShape P (ncgInitRule P)
  | rLaunch (r : PSCRule N T) (rt : RTag) (s : GSym N T) :
      MemL r P.rules -> r.IsPropagating ->
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk .left rt .idle s)], rhs := [cellNT (NCGCell.mk .left rt (.scan r 0) s)] }
  | rSkip (r : PSCRule N T) (i : Nat) (lt : LTag) (s : GSym N T) (drt : RTag) (ds : GSym N T) :
      MemL r P.rules -> r.IsPropagating -> i < r.lhs.length -> Ne s (.nt (nthOr P.start r.lhs i)) ->
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk lt .mid (.scan r i) s), cellNT (NCGCell.mk .mid drt .plain ds)],
          rhs := [cellNT (NCGCell.mk lt .mid .plain s), cellNT (NCGCell.mk .mid drt (.scan r i) ds)] }
  | rMatchEnd (r : PSCRule N T) (i : Nat) (lt : LTag) (rt : RTag) (y : GSym N T) (ys : List (GSym N T)) :
      MemL r P.rules -> r.IsPropagating -> i < r.lhs.length -> i + 1 = r.lhs.length ->
      nthOr [] r.rhs i = y :: ys ->
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk lt rt (.scan r i) (.nt (nthOr P.start r.lhs i)))],
          rhs := (expandCells lt rt (resetHeadOfLTag lt) (y :: ys)).map cellNT }
  | rMatchMid (r : PSCRule N T) (i : Nat) (lt : LTag) (drt : RTag) (ds : GSym N T)
      (y : GSym N T) (ys : List (GSym N T)) :
      MemL r P.rules -> r.IsPropagating -> i < r.lhs.length -> Ne (i + 1) r.lhs.length ->
      nthOr [] r.rhs i = y :: ys ->
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk lt .mid (.scan r i) (.nt (nthOr P.start r.lhs i))),
          cellNT (NCGCell.mk .mid drt .plain ds)],
          rhs := (expandCells lt .mid .plain (y :: ys)).map cellNT
            ++ [cellNT (NCGCell.mk .mid drt (.scan r (i + 1)) ds)] }
  | rReset (lt : LTag) (bs : GSym N T) (crt : RTag) (cs : GSym N T) :
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk lt .mid .plain bs), cellNT (NCGCell.mk .mid crt .reset cs)],
          rhs := [cellNT (NCGCell.mk lt .mid (resetHeadOfLTag lt) bs), cellNT (NCGCell.mk .mid crt .plain cs)] }
  | rUnwrapEnd (a : T) (lt : LTag) (h0 : HeadState N T) :
      ((lt = .left /\ h0 = .idle) \/ (lt = .mid /\ h0 = .unwrap)) ->
      NCGRuleShape P { lhs := [cellNT (NCGCell.mk lt .right h0 (.tm a))], rhs := [.tm a] }
  | rUnwrapStep (a : T) (lt : LTag) (h0 : HeadState N T) (drt : RTag) (ds : GSym N T) :
      ((lt = .left /\ h0 = .idle) \/ (lt = .mid /\ h0 = .unwrap)) ->
      NCGRuleShape P
        { lhs := [cellNT (NCGCell.mk lt .mid h0 (.tm a)), cellNT (NCGCell.mk .mid drt .plain ds)],
          rhs := [.tm a, cellNT (NCGCell.mk .mid drt .unwrap ds)] }

/-- Every rule of `pscgLMToNCG P` matches `NCGRuleShape P`. -/
theorem ncg_rule_classify {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (hgr : MemL gr (pscgLMToNCG P).rules) : NCGRuleShape P gr := by
  dsimp only [pscgLMToNCG, MemL] at hgr
  cases List.mem_cons.mp hgr with
  | inl he => subst he; exact NCGRuleShape.rInit
  | inr htail =>
    simp only [List.mem_append] at htail
    rcases htail with ((((h1 | h2) | h3) | h4) | h5)
    . refine mem_flatMap_elim h1 (fun r hr hrm => ?_)
      cases hpb : r.isPropB with
      | false => rw [hpb] at hrm; cases hrm
      | true =>
        rw [hpb] at hrm
        refine mem_flatMap_elim hrm (fun rt _ hm2 => mem_map_elim hm2 (fun s _ he => ?_))
        subst he; exact NCGRuleShape.rLaunch r rt s hr (PSCRule.isPropagating_of_isPropB hpb)
    . refine mem_flatMap_elim h2 (fun r hr hrm => ?_)
      cases hpb : r.isPropB with
      | false => rw [hpb] at hrm; cases hrm
      | true =>
        rw [hpb] at hrm
        refine mem_flatMap_elim hrm (fun i hi hm2 => mem_flatMap_elim hm2 (fun lt _ hm3 =>
          mem_flatMap_elim hm3 (fun s _ hm4 => ?_)))
        cases (inferInstance : Decidable (s = (.nt (nthOr P.start r.lhs i)))) with
        | isTrue he => rw [ite_eq_left he] at hm4; cases hm4
        | isFalse he =>
          rw [ite_eq_right he] at hm4
          refine mem_flatMap_elim hm4 (fun drt _ hm5 => mem_map_elim hm5 (fun ds _ heq => ?_))
          subst heq
          exact NCGRuleShape.rSkip r i lt s drt ds hr (PSCRule.isPropagating_of_isPropB hpb)
            (List.mem_range.mp hi) he
    . refine mem_flatMap_elim h3 (fun r hr hrm => ?_)
      cases hpb : r.isPropB with
      | false => rw [hpb] at hrm; cases hrm
      | true =>
        rw [hpb] at hrm
        refine mem_flatMap_elim hrm (fun i hi hm2 => ?_)
        dsimp only at hm2
        cases hrhs : nthOr [] r.rhs i with
        | nil => rw [hrhs] at hm2; cases hm2
        | cons y ys =>
          rw [hrhs] at hm2
          dsimp only at hm2
          cases (inferInstance : Decidable (i + 1 = r.lhs.length)) with
          | isTrue hl =>
            rw [ite_eq_left hl] at hm2
            refine mem_flatMap_elim hm2 (fun lt _ hm3 => mem_map_elim hm3 (fun rt _ heq => ?_))
            subst heq
            exact NCGRuleShape.rMatchEnd r i lt rt y ys hr (PSCRule.isPropagating_of_isPropB hpb)
              (List.mem_range.mp hi) hl hrhs
          | isFalse hl =>
            rw [ite_eq_right hl] at hm2
            refine mem_flatMap_elim hm2 (fun lt _ hm3 => mem_flatMap_elim hm3 (fun drt _ hm4 =>
              mem_map_elim hm4 (fun ds _ heq => ?_)))
            subst heq
            exact NCGRuleShape.rMatchMid r i lt drt ds y ys hr (PSCRule.isPropagating_of_isPropB hpb)
              (List.mem_range.mp hi) hl hrhs
    . refine mem_flatMap_elim h4 (fun lt _ hm1 => mem_flatMap_elim hm1 (fun bs _ hm2 =>
        mem_flatMap_elim hm2 (fun crt _ hm3 => mem_map_elim hm3 (fun cs _ heq => ?_))))
      subst heq; exact NCGRuleShape.rReset lt bs crt cs
    . refine mem_flatMap_elim h5 (fun a _ hm1 => mem_flatMap_elim hm1 (fun mh hmh hm2 => ?_))
      have hmh_or : (mh.1 = .left /\ mh.2 = .idle) \/ (mh.1 = .mid /\ mh.2 = .unwrap) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmh
        cases hmh with
        | inl e => rw [e]; exact Or.inl (And.intro rfl rfl)
        | inr e => rw [e]; exact Or.inr (And.intro rfl rfl)
      cases List.mem_cons.mp hm2 with
      | inl he => subst he; exact NCGRuleShape.rUnwrapEnd a mh.1 mh.2 hmh_or
      | inr hm3 =>
        refine mem_flatMap_elim hm3 (fun drt _ hm4 => mem_map_elim hm4 (fun ds _ heq => ?_))
        subst heq; exact NCGRuleShape.rUnwrapStep a mh.1 mh.2 drt ds hmh_or

/-- Every rule emitted by `pscgLMToNCG P` satisfies `GRule.IsNC`, so `(pscgLMToNCG P).IsNCG`. -/
theorem pscgLMToNCG_isNCG {N T : Type} [DecidableEq N] [DecidableEq T]
    (P : PSCG N T) : (pscgLMToNCG P).IsNCG := by
  intro gr hgr
  cases ncg_rule_classify hgr with
  | rInit =>
    exact And.intro (Exists.intro .init (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) (Nat.le_refl 1))
  | rLaunch r rt s _ _ =>
    exact And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) (Nat.le_refl 1))
  | rSkip r i lt s drt ds _ _ _ _ =>
    exact And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_succ 1) (Nat.le_refl 2))
  | rMatchEnd r i lt rt y ys _ _ _ _ _ =>
    refine And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) ?_)
    simp only [List.length_map, expandCells_length, List.length_cons]
    exact Nat.succ_le_succ (Nat.zero_le _)
  | rMatchMid r i lt drt ds y ys _ _ _ _ _ =>
    refine And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_succ 1) ?_)
    simp only [List.length_append, List.length_map, expandCells_length, List.length_cons]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  | rReset lt bs crt cs =>
    exact And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_succ 1) (Nat.le_refl 2))
  | rUnwrapEnd a lt h0 _ =>
    exact And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_refl 1) (Nat.le_refl 1))
  | rUnwrapStep a lt h0 drt ds _ =>
    exact And.intro (Exists.intro _ (List.mem_cons_self ..)) (And.intro (Nat.le_succ 1) (Nat.le_refl 2))

/-! ## Section 2: Completeness (`P.langLM w -> (pscgLMToNCG P).Lang w`) -/

/-- Encodes a nonempty `P`-sentential form as an `.idle` tape (`head = .idle` at index `0`). -/
def idleTape {N T : Type} (u : List (GSym N T)) : List (GSym (NCGNT N T) T) :=
  (expandCells .left .right .idle u).map cellNT

private theorem mem_launch {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (h : MemL gr (ncgLaunchRules P)) : MemL gr (pscgLMToNCG P).rules :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))

private theorem mem_skip {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (h : MemL gr (ncgSkipRules P)) : MemL gr (pscgLMToNCG P).rules :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h))))

private theorem mem_match {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (h : MemL gr (ncgMatchRules P)) : MemL gr (pscgLMToNCG P).rules :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem mem_reset {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (h : MemL gr (ncgResetRules P)) : MemL gr (pscgLMToNCG P).rules :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_unwrap {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {gr : GRule (NCGNT N T) T} (h : MemL gr (ncgUnwrapRules P)) : MemL gr (pscgLMToNCG P).rules :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)

private theorem gram_step_of {N T : Type} {G : Grammar N T} (r : GRule N T) (pre suf : List (GSym N T))
    (hm : MemL r G.rules) : G.Step (pre ++ r.lhs ++ suf) (pre ++ r.rhs ++ suf) :=
  Exists.intro r (Exists.intro pre (Exists.intro suf (And.intro hm (And.intro rfl rfl))))

/-- Renders an optional `.plain` prefix from a symbol list `xs`. -/
def optPlainTape {N T : Type} (xs : List (GSym N T)) : List (GSym (NCGNT N T) T) :=
  match xs with
  | [] => []
  | a :: as => (expandCells .left .mid .plain (a :: as)).map cellNT

/-- Left tag immediately after `optPlainTape xs` (`.left` iff `xs = []`). -/
def ltagAfter {alpha : Type} (xs : List alpha) : LTag :=
  match xs with
  | [] => .left
  | _ :: _ => .mid

private theorem optPlainTape_append {N T : Type} (xs ys : List (GSym N T)) :
    optPlainTape (xs ++ ys) =
      optPlainTape xs ++
        (match ys with
         | [] => []
         | b :: bs => (expandCells (ltagAfter xs) .mid .plain (b :: bs)).map cellNT) := by
  cases xs with
  | nil => cases ys <;> rfl
  | cons a as =>
    cases ys with
    | nil => simp only [List.append_nil]
    | cons b bs =>
      have h1 : expandCells LTag.left RTag.mid HeadState.plain (a :: (as ++ b :: bs)) =
          expandCells LTag.left RTag.mid HeadState.plain (a :: as) ++
            expandCells LTag.mid RTag.mid HeadState.plain (b :: bs) := by
        simpa only [List.cons_append] using
          expandCells_append_both (N := N) (T := T) .left .mid .plain (xs := a :: as) (ys := b :: bs)
            (fun h => by cases h) (fun h => by cases h)
      change (expandCells LTag.left RTag.mid HeadState.plain (a :: (as ++ b :: bs))).map cellNT =
        (expandCells LTag.left RTag.mid HeadState.plain (a :: as)).map cellNT ++
          (expandCells LTag.mid RTag.mid HeadState.plain (b :: bs)).map cellNT
      rw [h1, List.map_append]

private theorem ltagAfter_append {alpha : Type} (xs ys : List alpha) :
    ltagAfter (xs ++ ys) = match xs, ys with | [], [] => .left | _, _ => .mid := by
  cases xs <;> cases ys <;> rfl

private def rtagOfTail {alpha : Type} : List alpha -> RTag
  | [] => .right
  | _ :: _ => .mid

private theorem rtagOfTail_ne_nil {alpha : Type} {xs : List alpha} (hne : Ne xs []) :
    rtagOfTail xs = .mid := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private def rtagTail {alpha : Type} (rt : RTag) : List alpha -> RTag
  | [] => rt
  | _ :: _ => .mid

private theorem expandCells_cons_ne {N T : Type} (lt : LTag) (rt : RTag) (hd : HeadState N T)
    (a : GSym N T) {xs : List (GSym N T)} (hne : Ne xs []) :
    expandCells lt rt hd (a :: xs) = [NCGCell.mk lt .mid hd a] ++ expandTail rt xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem expandTail_cons_ne {N T : Type} (rt : RTag) (a : GSym N T)
    {xs : List (GSym N T)} (hne : Ne xs []) :
    expandTail rt (a :: xs) = [NCGCell.mk .mid .mid .plain a] ++ expandTail rt xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Sweeps `.scan r i` right across `gap` (`NotMemL (.nt Ai) gap`) preceding `z :: tail`. -/
private theorem ncg_skip_loop {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} {r : PSCRule N T} (hr : MemL r P.rules) (hpb : r.isPropB = true)
    (i : Nat) (hi : i < r.lhs.length) (z : GSym N T) (tail : List (GSym N T))
    (hz : MemL z (pscUsedV P)) (htail : forall s, MemL s tail -> MemL s (pscUsedV P)) :
    forall (gap done : List (GSym N T)),
      (forall s, MemL s gap -> MemL s (pscUsedV P)) ->
      NotMemL (.nt (nthOr P.start r.lhs i)) gap ->
      (pscgLMToNCG P).Derives
        (optPlainTape done ++ (expandCells (ltagAfter done) .right (.scan r i) (gap ++ z :: tail)).map cellNT)
        (optPlainTape (done ++ gap) ++
          (expandCells (ltagAfter (done ++ gap)) .right (.scan r i) (z :: tail)).map cellNT)
  | [], done, _, _ => by
    simp only [List.nil_append, List.append_nil]; exact RedStar.refl _
  | g0 :: gs, done, hgap, hno => by
    let Ai := nthOr P.start r.lhs i
    let lt := ltagAfter done
    have hg0 : MemL g0 (pscUsedV P) := hgap g0 (List.mem_cons_self ..)
    have hg0_ne : Ne g0 (.nt Ai) := fun he => hno (by rw [he]; exact List.mem_cons_self ..)
    let nextSym := match gs with | [] => z | g1 :: _ => g1
    let nextTail := match gs with | [] => tail | _ :: gs' => gs' ++ z :: tail
    let drt : RTag := rtagOfTail nextTail
    have hnext_eq : gs ++ z :: tail = nextSym :: nextTail := by
      cases gs <;> rfl
    have hnext_mem : MemL nextSym (pscUsedV P) := by
      cases gs with
      | nil => exact hz
      | cons g1 _ => exact hgap g1 (List.mem_cons_of_mem g0 (List.mem_cons_self ..))
    let gr : GRule (NCGNT N T) T :=
      { lhs := [cellNT (NCGCell.mk lt .mid (.scan r i) g0), cellNT (NCGCell.mk .mid drt .plain nextSym)],
        rhs := [cellNT (NCGCell.mk lt .mid .plain g0), cellNT (NCGCell.mk .mid drt (.scan r i) nextSym)] }
    have hgr : MemL gr (pscgLMToNCG P).rules := mem_skip (mem_flatMap_iff.mpr (Exists.intro r
      (And.intro hr (by
        rw [ite_eq_left hpb]
        exact mem_flatMap_iff.mpr (Exists.intro i (And.intro (List.mem_range.mpr hi)
          (mem_flatMap_iff.mpr (Exists.intro lt (And.intro (by cases lt <;> decide)
            (mem_flatMap_iff.mpr (Exists.intro g0 (And.intro hg0 (by
              rw [ite_eq_right hg0_ne]
              exact mem_flatMap_iff.mpr (Exists.intro drt (And.intro (by cases drt <;> decide)
                (List.mem_map.mpr (Exists.intro nextSym (And.intro hnext_mem rfl))))))))))))))))))
    have hL : expandCells lt .right (.scan r i) ((g0 :: gs) ++ z :: tail) =
        [(NCGCell.mk lt .mid (.scan r i) g0), (NCGCell.mk .mid drt .plain nextSym)] ++ expandTail .right nextTail := by
      cases gs with
      | nil => cases tail <;> rfl
      | cons g1 gs' =>
        have hne : Ne (gs' ++ z :: tail) [] := List.append_ne_nil_of_right_ne_nil _ (fun h => by cases h)
        have hdt : drt = .mid := rtagOfTail_ne_nil hne
        rw [List.cons_append, List.cons_append, expandCells_cons_ne lt .right (.scan r i) g0
          (List.cons_ne_nil g1 (gs' ++ z :: tail)), expandTail_cons_ne .right g1 hne, hdt]
        rfl
    have hR : expandCells .mid .right (.scan r i) (gs ++ z :: tail) =
        [(NCGCell.mk .mid drt (.scan r i) nextSym)] ++ expandTail .right nextTail := by
      cases gs with
      | nil => cases tail <;> rfl
      | cons g1 gs' =>
        have hne : Ne (gs' ++ z :: tail) [] := List.append_ne_nil_of_right_ne_nil _ (fun h => by cases h)
        have hdt : drt = .mid := rtagOfTail_ne_nil hne
        rw [List.cons_append, expandCells_cons_ne .mid .right (.scan r i) g1 hne, hdt]
    have hdone_succ : optPlainTape done ++ [cellNT (NCGCell.mk lt .mid .plain g0)] = optPlainTape (done ++ [g0]) := by
      have ho := optPlainTape_append done [g0]
      simpa only [expandCells, List.map_cons, List.map_nil] using ho.symm
    have hlt_succ : ltagAfter (done ++ [g0]) = .mid := by
      cases done <;> rfl
    have hst : (pscgLMToNCG P).Step
        (optPlainTape done ++ (expandCells lt .right (.scan r i) ((g0 :: gs) ++ z :: tail)).map cellNT)
        (optPlainTape (done ++ [g0]) ++
          (expandCells (ltagAfter (done ++ [g0])) .right (.scan r i) (gs ++ z :: tail)).map cellNT) := by
      rw [hL, hlt_succ, hR, <- hdone_succ]
      simpa only [gr, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append] using
        gram_step_of gr (optPlainTape done) ((expandTail .right nextTail).map cellNT) hgr
    have ih := ncg_skip_loop hr hpb i hi z tail hz htail gs (done ++ [g0])
      (fun s hs => hgap s (List.mem_cons_of_mem g0 hs))
      (fun hm => hno (List.mem_cons_of_mem g0 hm))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using RedStar.head hst ih

/-- Sweeps `.reset` leftward back to index `0`, restoring `idleTape` on the entire tape. -/
private theorem ncg_reset_loop {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    (pre suf : List (GSym N T)) (c : GSym N T)
    (hpre : forall s, MemL s pre -> MemL s (pscUsedV P)) (hc : MemL c (pscUsedV P)) :
    (pscgLMToNCG P).Derives
      (optPlainTape pre ++
        (expandCells (ltagAfter pre) .right (resetHeadOfLTag (ltagAfter pre)) (c :: suf)).map cellNT)
      (idleTape (pre ++ c :: suf)) := by
  suffices forall (n : Nat) (pre suf : List (GSym N T)) (c : GSym N T),
      pre.length = n -> (forall s, MemL s pre -> MemL s (pscUsedV P)) -> MemL c (pscUsedV P) ->
      (pscgLMToNCG P).Derives
        (optPlainTape pre ++
          (expandCells (ltagAfter pre) .right (resetHeadOfLTag (ltagAfter pre)) (c :: suf)).map cellNT)
        (idleTape (pre ++ c :: suf)) from
    this pre.length pre suf c rfl hpre hc
  intro n; induction n with
  | zero =>
    intro pre suf c hlen _ _
    cases pre with
    | cons _ _ => cases hlen
    | nil =>
      simp only [optPlainTape, ltagAfter, resetHeadOfLTag, List.nil_append, idleTape]
      exact RedStar.refl _
  | succ n' ih_n =>
    intro pre suf c hlen hpre hc
    cases pre with
    | nil => cases hlen
    | cons p0 ps =>
      cases list_ne_nil_split_last (p0 :: ps) (fun h => by cases h) with | intro init h1 =>
      cases h1 with | intro b hpb =>
        have hlen_init : init.length = n' := by
          rw [hpb, List.length_append, List.length_singleton] at hlen
          exact Nat.succ.inj hlen
        let lt : LTag := ltagAfter init
        let crt : RTag := match suf with | [] => .right | _ :: _ => .mid
        have hb : MemL b (pscUsedV P) := hpre b (by rw [hpb]; exact List.mem_append_right _ (List.mem_cons_self ..))
        let gr : GRule (NCGNT N T) T :=
          { lhs := [cellNT (NCGCell.mk lt .mid .plain b), cellNT (NCGCell.mk .mid crt .reset c)],
            rhs := [cellNT (NCGCell.mk lt .mid (resetHeadOfLTag lt) b), cellNT (NCGCell.mk .mid crt .plain c)] }
        have hgr : MemL gr (pscgLMToNCG P).rules := mem_reset (mem_flatMap_iff.mpr (Exists.intro lt
          (And.intro (by cases lt <;> decide) (mem_flatMap_iff.mpr (Exists.intro b (And.intro hb
            (mem_flatMap_iff.mpr (Exists.intro crt (And.intro (by cases crt <;> decide)
              (List.mem_map.mpr (Exists.intro c (And.intro hc rfl))))))))))))
        have hopt : optPlainTape (p0 :: ps) = optPlainTape init ++ [cellNT (NCGCell.mk lt .mid .plain b)] := by
          rw [hpb]
          have ho := optPlainTape_append init [b]
          simpa only [expandCells, List.map_cons, List.map_nil] using ho
        have hlt_mid : ltagAfter (p0 :: ps) = .mid := rfl
        have hL : optPlainTape (p0 :: ps) ++
              (expandCells (ltagAfter (p0 :: ps)) .right (resetHeadOfLTag (ltagAfter (p0 :: ps)))
                (c :: suf)).map cellNT =
            optPlainTape init ++ [cellNT (NCGCell.mk lt .mid .plain b), cellNT (NCGCell.mk .mid crt .reset c)] ++
              (expandTail .right suf).map cellNT := by
          rw [hopt, hlt_mid]
          dsimp only [resetHeadOfLTag, crt]
          rw [expandCells_cons]
          cases suf with
          | nil => simp only [expandTail, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
              List.nil_append]
          | cons s0 ss => simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
        have hR : optPlainTape init ++ [cellNT (NCGCell.mk lt .mid (resetHeadOfLTag lt) b),
              cellNT (NCGCell.mk .mid crt .plain c)] ++
              (expandTail .right suf).map cellNT =
            optPlainTape init ++ (expandCells lt .right (resetHeadOfLTag lt) (b :: c :: suf)).map cellNT := by
          dsimp only [crt]
          rw [expandCells_cons lt .right (resetHeadOfLTag lt) b (c :: suf)]
          cases suf with
          | nil => simp only [expandTail, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
              List.nil_append]
          | cons s0 ss => simp only [expandTail, List.map_cons, List.append_assoc, List.cons_append,
              List.nil_append]
        have hst : (pscgLMToNCG P).Step
            (optPlainTape (p0 :: ps) ++
              (expandCells (ltagAfter (p0 :: ps)) .right (resetHeadOfLTag (ltagAfter (p0 :: ps)))
                (c :: suf)).map cellNT)
            (optPlainTape init ++ (expandCells lt .right (resetHeadOfLTag lt) (b :: c :: suf)).map cellNT) := by
          rw [hL, <- hR]
          exact gram_step_of gr (optPlainTape init) ((expandTail .right suf).map cellNT) hgr
        have ih := ih_n init (c :: suf) b hlen_init
          (fun s hs => hpre s (by rw [hpb]; exact List.mem_append_left _ hs)) hb
        rw [hpb] at hst
        rw [hpb]
        have ih' : (pscgLMToNCG P).Derives
            (optPlainTape init ++ (expandCells lt .right (resetHeadOfLTag lt) (b :: c :: suf)).map cellNT)
            (idleTape ((init ++ [b]) ++ c :: suf)) := by
          simpa only [lt, List.append_assoc, List.cons_append, List.nil_append] using ih
        exact RedStar.head hst ih'

/-- Simulates the remaining tail `MatchTailLM As xs restU restV` from `.scan r i`. -/
private theorem ncg_scan_tail_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} {r : PSCRule N T} (hr : MemL r P.rules) (hpb : r.isPropB = true) :
    forall (As : List N) (xs : List (List (GSym N T))) (i : Nat) (done restU restV : List (GSym N T)),
      Ne As [] -> r.lhs.drop i = As -> r.rhs.drop i = xs ->
      MatchTailLM As xs restU restV ->
      (forall s, MemL s done -> MemL s (pscUsedV P)) ->
      (forall s, MemL s restU -> MemL s (pscUsedV P)) ->
      (forall s, MemL s restV -> MemL s (pscUsedV P)) ->
      (pscgLMToNCG P).Derives
        (optPlainTape done ++ (expandCells (ltagAfter done) .right (.scan r i) restU).map cellNT)
        (idleTape (done ++ restV))
  | [], _, _, _, _, _, hne, _, _, _, _, _, _ => absurd rfl hne
  | A :: As, xs, i, done, restU, restV, _, hdl, hdr, hm, hdone, hru, hrv => by
    have hprop := PSCRule.isPropagating_of_isPropB hpb
    have hi : i < r.lhs.length := by
      cases h : decide (r.lhs.length <= i) with
      | true => rw [List.drop_eq_nil_of_le (of_decide_eq_true h)] at hdl; cases hdl
      | false => exact Nat.lt_of_not_ge (of_decide_eq_false h)
    let Ai := nthOr P.start r.lhs i
    have hAi : Ai = A := by
      have hd := list_drop_succ_cons P.start r.lhs i hi
      rw [hdl] at hd; injection hd with h1 _; exact h1.symm
    cases xs with
    | nil => cases hm
    | cons x xs' =>
      have hir : i < r.rhs.length := by rw [<- hprop.2.1]; exact hi
      have hx_eq : nthOr [] r.rhs i = x := by
        have hd := list_drop_succ_cons [] r.rhs i hir
        rw [hdr] at hd; injection hd with h1 _; exact h1.symm
      have hx_mem : MemL x r.rhs := by
        have hget : r.rhs[i]? = some r.rhs[i] := List.getElem?_eq_getElem hir
        have hnx : nthOr [] r.rhs i = r.rhs[i] := by simp [nthOr, hget]
        rw [<- hx_eq, hnx]; exact List.getElem_mem hir
      have hx_ne : Ne x [] := hprop.2.2 x hx_mem
      cases x with
      | nil => exact absurd rfl hx_ne
      | cons y ys =>
        cases hm with | @cons _ _ _ _ gap tailU tailV hno hmt =>
          have hskip := ncg_skip_loop hr hpb i hi (.nt A) tailU
            (hru (.nt A) (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))))
            (fun s hs => hru s (List.mem_append_right _ hs))
            gap done
            (fun s hs => hru s (List.mem_append_left _ (List.mem_append_left _ hs)))
            (show NotMemL (.nt Ai) gap by rw [hAi]; exact hno)
          let lt_cur := ltagAfter (done ++ gap)
          cases As with
          | nil =>
            cases xs' with
            | cons _ _ => cases hmt
            | nil =>
              cases hmt with | nil =>
                have hi1 : i + 1 = r.lhs.length := by
                  have hd := list_drop_succ_cons P.start r.lhs i hi
                  rw [hdl] at hd
                  have hnil : r.lhs.drop (i + 1) = [] := by injection hd with _ h2; exact h2.symm
                  have hle := List.length_drop (i := i + 1) (l := r.lhs)
                  rw [hnil, List.length_nil] at hle
                  exact Nat.le_antisymm hi (Nat.le_of_sub_eq_zero hle.symm)
                let rt_cur : RTag := rtagOfTail tailU
                let gr : GRule (NCGNT N T) T :=
                  { lhs := [cellNT (NCGCell.mk lt_cur rt_cur (.scan r i) (.nt Ai))],
                    rhs := (expandCells lt_cur rt_cur (resetHeadOfLTag lt_cur) (y :: ys)).map cellNT }
                have hgr : MemL gr (pscgLMToNCG P).rules := mem_match (mem_flatMap_iff.mpr (Exists.intro r
                  (And.intro hr (by
                    rw [ite_eq_left hpb]
                    exact mem_flatMap_iff.mpr (Exists.intro i (And.intro (List.mem_range.mpr hi) (by
                      dsimp only; rw [hx_eq]; dsimp only
                      rw [ite_eq_left hi1]
                      exact mem_flatMap_iff.mpr (Exists.intro lt_cur (And.intro (by cases lt_cur <;> decide)
                        (List.mem_map.mpr (Exists.intro rt_cur (And.intro (by cases rt_cur <;> decide) rfl))))))))))))
                have hL : expandCells lt_cur .right (.scan r i) ([.nt A] ++ tailU) =
                    [(NCGCell.mk lt_cur rt_cur (.scan r i) (.nt Ai))] ++ expandTail .right tailU := by
                  rw [hAi]; dsimp only [rt_cur, rtagOfTail]; cases tailU <;> rfl
                have hR : expandCells lt_cur .right (resetHeadOfLTag lt_cur) ((y :: ys) ++ tailU) =
                    expandCells lt_cur rt_cur (resetHeadOfLTag lt_cur) (y :: ys) ++ expandTail .right tailU := by
                  cases tailU with
                  | nil =>
                    exact expandCells_append_right lt_cur .right (resetHeadOfLTag lt_cur) (y :: ys) []
                      (fun h => by cases h)
                  | cons _ _ =>
                    exact expandCells_append_right lt_cur .right (resetHeadOfLTag lt_cur) (y :: ys) _
                      (fun h => by cases h)
                have hst : (pscgLMToNCG P).Step
                    (optPlainTape (done ++ gap) ++
                      (expandCells lt_cur .right (.scan r i) ([.nt A] ++ tailU)).map cellNT)
                    (optPlainTape (done ++ gap) ++
                      (expandCells lt_cur .right (resetHeadOfLTag lt_cur) ((y :: ys) ++ tailU)).map cellNT) := by
                  rw [hL, hR, List.map_append, List.map_append]
                  simpa only [gr, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
                    List.nil_append] using
                    gram_step_of gr (optPlainTape (done ++ gap)) ((expandTail .right tailU).map cellNT) hgr
                have hy_mem : MemL y (pscUsedV P) := hrv y (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_cons_self ..)))
                have hpre_mem : forall s, MemL s (done ++ gap) -> MemL s (pscUsedV P) := fun s hs =>
                  (List.mem_append.mp hs).elim (hdone s) (fun hg => hru s (List.mem_append_left _
                    (List.mem_append_left _ hg)))
                have hrst := ncg_reset_loop (done ++ gap) (ys ++ tailU) y hpre_mem hy_mem
                have hstep_full := RedStar.trans hskip (RedStar.head hst (by
                  simpa only [List.cons_append, List.append_assoc] using hrst))
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using hstep_full
          | cons B Bs =>
            have hi1_ne : Ne (i + 1) r.lhs.length := fun he => by
              have hd := list_drop_succ_cons P.start r.lhs i hi
              rw [hdl] at hd
              have hnil : r.lhs.drop (i + 1) = B :: Bs := by injection hd with _ h2; exact h2.symm
              rw [he, List.drop_length] at hnil; cases hnil
            have htailU_ne : Ne tailU [] := fun hn => by
              have aux : forall {As : List N} {xs : List (List (GSym N T))} {u v : List (GSym N T)},
                  MatchTailLM As xs u v -> Ne As [] -> Ne u [] := fun hm hne => by
                cases hm with
                | nil _ => exact absurd rfl hne
                | @cons _ _ _ _ g0 _ _ _ _ =>
                  cases g0 with
                  | nil => intro h; cases h
                  | cons _ _ => intro h; cases h
              exact aux hmt (fun h => by cases h) hn
            cases htu_eq : tailU with
            | nil => exact absurd htu_eq htailU_ne
            | cons d tailU' =>
              subst htu_eq
              let drt : RTag := match tailU' with | [] => .right | _ :: _ => .mid
              have hd_mem : MemL d (pscUsedV P) := hru d (List.mem_append_right _ (List.mem_cons_self ..))
              let gr : GRule (NCGNT N T) T :=
                { lhs := [cellNT (NCGCell.mk lt_cur .mid (.scan r i) (.nt Ai)), cellNT (NCGCell.mk .mid drt .plain d)],
                  rhs := (expandCells lt_cur .mid .plain (y :: ys)).map cellNT ++
                    [cellNT (NCGCell.mk .mid drt (.scan r (i + 1)) d)] }
              have hgr : MemL gr (pscgLMToNCG P).rules := mem_match (mem_flatMap_iff.mpr (Exists.intro r
                (And.intro hr (by
                  rw [ite_eq_left hpb]
                  exact mem_flatMap_iff.mpr (Exists.intro i (And.intro (List.mem_range.mpr hi) (by
                    dsimp only; rw [hx_eq]; dsimp only
                    rw [ite_eq_right hi1_ne]
                    exact mem_flatMap_iff.mpr (Exists.intro lt_cur (And.intro (by cases lt_cur <;> decide)
                      (mem_flatMap_iff.mpr (Exists.intro drt (And.intro (by cases drt <;> decide)
                        (List.mem_map.mpr (Exists.intro d (And.intro hd_mem rfl)))))))))))))))
              have hL : expandCells lt_cur .right (.scan r i) ([.nt A] ++ d :: tailU') =
                  [(NCGCell.mk lt_cur .mid (.scan r i) (.nt Ai)), (NCGCell.mk .mid drt .plain d)]
                    ++ expandTail .right tailU' := by
                rw [hAi]; dsimp only [drt]; cases tailU' <;> rfl
              have hdone_new :
                  optPlainTape (done ++ gap) ++ (expandCells lt_cur .mid .plain (y :: ys)).map cellNT =
                  optPlainTape (done ++ gap ++ (y :: ys)) := by
                have ho := optPlainTape_append (done ++ gap) (y :: ys)
                simpa only [List.append_assoc] using ho.symm
              have hlt_mid : ltagAfter (done ++ gap ++ (y :: ys)) = .mid := by
                cases done ++ gap <;> rfl
              have hR : (expandCells lt_cur .mid .plain (y :: ys)).map cellNT ++
                    (expandCells .mid .right (.scan r (i + 1)) (d :: tailU')).map cellNT =
                  (expandCells lt_cur .mid .plain (y :: ys)).map cellNT ++
                    [cellNT (NCGCell.mk .mid drt (.scan r (i + 1)) d)] ++ (expandTail .right tailU').map cellNT := by
                rw [expandCells_cons (h0 := .scan r (i + 1))]; dsimp only [drt]
                cases tailU' with
                | nil => simp only [expandTail, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
                    List.nil_append]
                | cons _ _ => simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
              have hst : (pscgLMToNCG P).Step
                  (optPlainTape (done ++ gap) ++
                    (expandCells lt_cur .right (.scan r i) ([.nt A] ++ d :: tailU')).map cellNT)
                  (optPlainTape (done ++ gap ++ (y :: ys)) ++
                    (expandCells (ltagAfter (done ++ gap ++ (y :: ys))) .right
                      (.scan r (i + 1)) (d :: tailU')).map cellNT) := by
                rw [hL, List.map_append, hlt_mid, <- hdone_new, List.append_assoc, hR]
                simpa only [gr, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
                  List.nil_append] using
                  gram_step_of gr (optPlainTape (done ++ gap)) ((expandTail .right tailU').map cellNT) hgr
              have hdl' : r.lhs.drop (i + 1) = B :: Bs := by
                have hd := list_drop_succ_cons P.start r.lhs i hi
                rw [hdl] at hd; injection hd with _ h2; exact h2.symm
              have hdr' : r.rhs.drop (i + 1) = xs' := by
                have hd := list_drop_succ_cons [] r.rhs i hir
                rw [hdr] at hd; injection hd with _ h2; exact h2.symm
              have ih := ncg_scan_tail_complete hr hpb (B :: Bs) xs' (i + 1) (done ++ gap ++ (y :: ys))
                (d :: tailU') tailV (fun h => by cases h) hdl' hdr' hmt
                (fun s hs => by
                  simp only [List.mem_append] at hs
                  rcases hs with (hd | hg) | hy
                  . exact hdone s hd
                  . exact hru s (List.mem_append_left _ (List.mem_append_left _ hg))
                  . exact hrv s (List.mem_append_left _ (List.mem_append_right _ hy)))
                (fun s hs => hru s (List.mem_append_right _ hs))
                (fun s hs => hrv s (List.mem_append_right _ hs))
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                RedStar.trans hskip (RedStar.head hst ih)

/-- Unwraps `idleTape (w.map GSym.tm)` to `w.map GSym.tm` when `w` is nonempty. -/
private theorem ncg_unwrap_complete {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T} :
    forall (w : List T), Ne w [] -> (forall a, MemL a w -> MemL a P.usedTerms) ->
      (pscgLMToNCG P).Derives (idleTape (w.map GSym.tm)) (w.map GSym.tm)
  | [], hne, _ => absurd rfl hne
  | [a], _, hw => by
    have ha := hw a (List.mem_cons_self ..)
    let gr : GRule (NCGNT N T) T := { lhs := [cellNT (NCGCell.mk .left .right .idle (.tm a))], rhs := [.tm a] }
    have hgr : MemL gr (pscgLMToNCG P).rules := mem_unwrap (mem_flatMap_iff.mpr (Exists.intro a
      (And.intro ha (mem_flatMap_iff.mpr (Exists.intro (.left, .idle) (And.intro (List.mem_cons_self ..)
        (List.mem_cons_self ..)))))))
    exact RedStar.single (by
      simpa only [idleTape, expandCells, gr, List.map_cons, List.map_nil, List.nil_append, List.append_nil] using
        gram_step_of gr [] [] hgr)
  | a :: b :: bs, _, hw => by
    have ha := hw a (List.mem_cons_self ..)
    have hb : MemL (.tm b : GSym N T) (pscUsedV P) :=
      List.mem_append_right _ (List.mem_map.mpr (Exists.intro b
        (And.intro (hw b (List.mem_cons_of_mem a (List.mem_cons_self ..))) rfl)))
    let drt : RTag := match bs with | [] => .right | _ :: _ => .mid
    let gr0 : GRule (NCGNT N T) T :=
      { lhs := [cellNT (NCGCell.mk .left .mid .idle (.tm a)), cellNT (NCGCell.mk .mid drt .plain (.tm b))],
        rhs := [.tm a, cellNT (NCGCell.mk .mid drt .unwrap (.tm b))] }
    have hgr0 : MemL gr0 (pscgLMToNCG P).rules := mem_unwrap (mem_flatMap_iff.mpr (Exists.intro a
      (And.intro ha (mem_flatMap_iff.mpr (Exists.intro (.left, .idle) (And.intro (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro drt (And.intro (by cases drt <;> decide)
          (List.mem_map.mpr (Exists.intro (.tm b) (And.intro hb rfl)))))))))))))
    have htail : forall (c : T) (cs : List T),
        (forall x, MemL x (c :: cs) -> MemL x P.usedTerms) ->
        (pscgLMToNCG P).Derives
          ((expandCells .mid .right .unwrap ((c :: cs).map GSym.tm)).map cellNT) ((c :: cs).map GSym.tm) := by
      intro c cs; induction cs generalizing c with
      | nil =>
        intro hcc
        let grE : GRule (NCGNT N T) T := { lhs := [cellNT (NCGCell.mk .mid .right .unwrap (.tm c))], rhs := [.tm c] }
        have hgrE : MemL grE (pscgLMToNCG P).rules := mem_unwrap (mem_flatMap_iff.mpr (Exists.intro c
          (And.intro (hcc c (List.mem_cons_self ..)) (mem_flatMap_iff.mpr (Exists.intro (.mid, .unwrap)
            (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)))))))
        exact RedStar.single (by
          simpa only [expandCells, grE, List.map_cons, List.map_nil, List.nil_append, List.append_nil] using
            gram_step_of grE [] [] hgrE)
      | cons d ds ih =>
        intro hcd
        have hc := hcd c (List.mem_cons_self ..)
        have hd : MemL (.tm d : GSym N T) (pscUsedV P) :=
          List.mem_append_right _ (List.mem_map.mpr (Exists.intro d
            (And.intro (hcd d (List.mem_cons_of_mem c (List.mem_cons_self ..))) rfl)))
        let drt' : RTag := match ds with | [] => .right | _ :: _ => .mid
        let grS : GRule (NCGNT N T) T :=
          { lhs := [cellNT (NCGCell.mk .mid .mid .unwrap (.tm c)), cellNT (NCGCell.mk .mid drt' .plain (.tm d))],
            rhs := [.tm c, cellNT (NCGCell.mk .mid drt' .unwrap (.tm d))] }
        have hgrS : MemL grS (pscgLMToNCG P).rules := mem_unwrap (mem_flatMap_iff.mpr (Exists.intro c
          (And.intro hc (mem_flatMap_iff.mpr (Exists.intro (.mid, .unwrap)
            (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              (List.mem_cons_of_mem _ (mem_flatMap_iff.mpr (Exists.intro drt' (And.intro (by cases drt' <;> decide)
                (List.mem_map.mpr (Exists.intro (.tm d) (And.intro hd rfl)))))))))))))
        have hst : (pscgLMToNCG P).Step
            ((expandCells .mid .right .unwrap ((c :: d :: ds).map GSym.tm)).map cellNT)
            ([.tm c] ++ (expandCells .mid .right .unwrap ((d :: ds).map GSym.tm)).map cellNT) := by
          have hL : expandCells .mid .right .unwrap ((c :: d :: ds).map GSym.tm) =
              [(NCGCell.mk .mid .mid .unwrap (.tm c) : NCGCell N T),
                (NCGCell.mk .mid drt' .plain (.tm d) : NCGCell N T)] ++
                expandTail .right (ds.map GSym.tm) := by
            cases ds <;> rfl
          have hR : expandCells .mid .right .unwrap ((d :: ds).map GSym.tm) =
              [(NCGCell.mk .mid drt' .unwrap (.tm d) : NCGCell N T)] ++ expandTail .right (ds.map GSym.tm) := by
            cases ds <;> rfl
          rw [hL, hR, List.map_append, List.map_append]
          simpa only [grS, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_assoc] using
            gram_step_of grS [] ((expandTail .right (ds.map GSym.tm)).map cellNT) hgrS
        exact RedStar.head hst (by
          simpa only [List.append_nil, List.map_cons, List.cons_append, List.nil_append] using
            Grammar.Derives.frame [.tm c] [] (ih d (fun x hx => hcd x (List.mem_cons_of_mem c hx))))
    have hst0 : (pscgLMToNCG P).Step (idleTape ((a :: b :: bs).map GSym.tm))
        ([.tm a] ++ (expandCells .mid .right .unwrap ((b :: bs).map GSym.tm)).map cellNT) := by
      have hL : expandCells (N := N) .left .right .idle ((a :: b :: bs).map GSym.tm) =
          [(NCGCell.mk .left .mid .idle (.tm a)), (NCGCell.mk .mid drt .plain (.tm b))]
            ++ expandTail .right (bs.map GSym.tm) := by
        cases bs <;> rfl
      have hR : expandCells (N := N) .mid .right .unwrap ((b :: bs).map GSym.tm) =
          [(NCGCell.mk .mid drt .unwrap (.tm b))] ++ expandTail .right (bs.map GSym.tm) := by
        cases bs <;> rfl
      unfold idleTape
      rw [hL, hR, List.map_append, List.map_append]
      simpa only [gr0, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_assoc] using
        gram_step_of gr0 [] ((expandTail .right (bs.map GSym.tm)).map cellNT) hgr0
    exact RedStar.head hst0 (by
      simpa only [List.append_nil, List.map_cons, List.cons_append, List.nil_append] using
        Grammar.Derives.frame [.tm a] [] (htail b bs (fun x hx => hw x (List.mem_cons_of_mem a hx))))

/-- Completeness of `pscgLMToNCG P`: `P.IsPropagating -> P.langLM w -> (pscgLMToNCG P).Lang w`. -/
theorem pscgLMToNCG_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} (hprop : P.IsPropagating) {w : List T} (hw : P.langLM w) :
    (pscgLMToNCG P).Lang w := by
  have hnonempty : forall u, RedStar P.lmStep [.nt P.start] u -> Ne u [] := by
    intro u hu; induction hu with
    | refl => intro h; cases h
    | tail _ hstep ih =>
      cases hstep with | intro r hr =>
        have hp := hprop r hr.1
        cases hr.2 with | intro hlreq hex => cases hex with | intro gaps hgs =>
          rw [hgs.2.2.1]; rw [hgs.2.1] at ih
          have hglen := hgs.1
          clear hgs
          have aux : forall (gs : List (List (GSym N T))) (ls : List N) (rs : List (List (GSym N T))),
              gs.length = ls.length + 1 -> ls.length = rs.length ->
              (forall x, MemL x rs -> Ne x []) ->
              Ne (interleave gs (ls.map (fun A => [GSym.nt A]))) [] ->
              Ne (interleave gs rs) [] := by
            intro gs; induction gs with
            | nil => intro _ _ hg; cases hg
            | cons g gs' ihg =>
              intro ls rs hg hl hrs hne hnil
              cases ls with
              | nil =>
                cases rs with
                | cons _ _ => cases hl
                | nil => cases gs' with
                  | cons _ _ => cases hg
                  | nil => exact hne hnil
              | cons _ ls' =>
                cases rs with
                | nil => cases hl
                | cons x rs' =>
                  cases gs' with
                  | nil => cases hg
                  | cons _ _ =>
                    simp only [interleave, List.append_eq_nil_iff] at hnil
                    exact hrs x (List.mem_cons_self ..) hnil.1.2
          exact aux gaps r.lhs r.rhs hglen hlreq hp.2.2 ih
  have hw_ne : Ne w [] := fun h => by
    have h0 := hnonempty (w.map GSym.tm) hw
    rw [h] at h0; exact h0 rfl
  have hinit : (pscgLMToNCG P).Step [.nt .init] (idleTape [.nt P.start]) :=
    gram_step_of (ncgInitRule P) [] [] (List.mem_cons_self ..)
  have hsim : forall u, RedStar P.lmStep [.nt P.start] u ->
      (pscgLMToNCG P).Derives (idleTape [.nt P.start]) (idleTape u) := by
    intro u hu; induction hu with
    | refl => exact RedStar.refl _
    | @tail u v hdu hst ih =>
      refine RedStar.trans ih ?_
      cases hst with | intro r hr =>
        have hpr := hprop r hr.1
        have hpb := PSCRule.isPropB_of_isPropagating hpr
        have hm := applies_lm_iff_matchTailLM.mp hr.2
        have hu_ne := hnonempty u hdu
        cases hu_cons : u with
        | nil => exact absurd hu_cons hu_ne
        | cons u0 us =>
          subst hu_cons
          let rt0 : RTag := match us with | [] => .right | _ :: _ => .mid
          have hu0_mem : MemL u0 (pscUsedV P) :=
            psc_mem_usedV_of_derives hdu (List.mem_cons_self ..)
          let grL : GRule (NCGNT N T) T :=
            { lhs := [cellNT (NCGCell.mk .left rt0 .idle u0)], rhs := [cellNT (NCGCell.mk .left rt0 (.scan r 0) u0)] }
          have hgrL : MemL grL (pscgLMToNCG P).rules := mem_launch (mem_flatMap_iff.mpr (Exists.intro r
            (And.intro hr.1 (by
              rw [ite_eq_left hpb]
              exact mem_flatMap_iff.mpr (Exists.intro rt0 (And.intro (by cases rt0 <;> decide)
                (List.mem_map.mpr (Exists.intro u0 (And.intro hu0_mem rfl)))))))))
          have hlaunch : (pscgLMToNCG P).Step (idleTape (u0 :: us))
              ((expandCells .left .right (.scan r 0) (u0 :: us)).map cellNT) := by
            have hL : expandCells .left .right .idle (u0 :: us) =
                [(NCGCell.mk .left rt0 .idle u0)] ++ expandTail .right us := by cases us <;> rfl
            have hR : expandCells .left .right (.scan r 0) (u0 :: us) =
                [(NCGCell.mk .left rt0 (.scan r 0) u0)] ++ expandTail .right us := by cases us <;> rfl
            unfold idleTape
            rw [hL, hR, List.map_append, List.map_append]
            simpa only [grL, List.map_cons, List.map_nil, List.nil_append] using
              gram_step_of grL [] ((expandTail .right us).map cellNT) hgrL
          have hscan := ncg_scan_tail_complete hr.1 hpb r.lhs r.rhs 0 [] (u0 :: us) v hpr.1 rfl rfl
            hm (fun _ h => by cases h)
            (fun s hs => psc_mem_usedV_of_derives hdu hs)
            (fun s hs => psc_mem_usedV_of_derives (RedStar.tail hdu (Exists.intro r hr)) hs)
          simp only [optPlainTape, ltagAfter, List.nil_append] at hscan
          exact RedStar.head hlaunch hscan
  have hder := RedStar.head hinit (hsim (w.map GSym.tm) hw)
  have hunw := ncg_unwrap_complete w hw_ne (fun a ha =>
    P.mem_used_of_derives hw (.tm a) (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))))
  exact RedStar.trans hder hunw

/-! ## Section 3: Soundness, Language Equivalence, and CSG Composition -/

/-- Exact right-growing leftmost match prefix (without shared `u_end`) for `.scan r i` soundness. -/
inductive ExactMatchTailLM {N T : Type} :
    List N -> List (List (GSym N T)) -> List (GSym N T) -> List (GSym N T) -> Prop where
  | nil : ExactMatchTailLM [] [] [] []
  | cons {A : N} {As : List N} {x : List (GSym N T)} {xs : List (List (GSym N T))}
      {gap restU restV : List (GSym N T)} :
      NotMemL (GSym.nt A) gap -> ExactMatchTailLM As xs restU restV ->
      ExactMatchTailLM (A :: As) (x :: xs) (gap ++ [.nt A] ++ restU) (gap ++ x ++ restV)

/-- Converts `ExactMatchTailLM As xs u v` into `MatchTailLM As xs (u ++ tail) (v ++ tail)`. -/
theorem exactMatchTailLM_to_matchTailLM {N T : Type} {As : List N} {xs : List (List (GSym N T))}
    {u v : List (GSym N T)} (tail : List (GSym N T)) (h : ExactMatchTailLM As xs u v) :
    MatchTailLM As xs (u ++ tail) (v ++ tail) := by
  induction h with
  | nil => exact MatchTailLM.nil tail
  | cons hno _ ih => simpa only [List.append_assoc] using MatchTailLM.cons hno ih

/-- Appends one matched `(A, x)` with gap `gap` onto the right of `ExactMatchTailLM`. -/
theorem exactMatchTailLM_snoc {N T : Type} {As : List N} {xs : List (List (GSym N T))}
    {u v gap : List (GSym N T)} {A : N} {x : List (GSym N T)}
    (h : ExactMatchTailLM As xs u v) (hno : NotMemL (GSym.nt A) gap) :
    ExactMatchTailLM (As ++ [A]) (xs ++ [x]) (u ++ gap ++ [.nt A]) (v ++ gap ++ x) := by
  induction h with
  | nil => simpa only [List.nil_append, List.append_nil] using ExactMatchTailLM.cons hno ExactMatchTailLM.nil
  | cons hno0 _ ih => simpa only [List.cons_append, List.append_assoc] using ExactMatchTailLM.cons hno0 ih

/-- Structural invariant for every reachable sentential form of `pscgLMToNCG P`. -/
inductive SimInvNCG {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) :
    List (GSym (NCGNT N T) T) -> Prop where
  | init : SimInvNCG P [.nt .init]
  | done (w : List T) : P.langLM w -> SimInvNCG P (w.map GSym.tm)
  | idle (cur : NCGCell N T) (suf : List (NCGCell N T)) :
      cur.ltag = .left -> cur.head = .idle -> AllPlain suf ->
      ChainTape .left .right (cur :: suf) ->
      RedStar P.lmStep [.nt P.start] (cur.sym :: suf.map NCGCell.sym) ->
      SimInvNCG P ((cur :: suf).map cellNT)
  | reset (pre : List (NCGCell N T)) (cur : NCGCell N T) (suf : List (NCGCell N T)) :
      cur.ltag = .mid -> cur.head = .reset -> AllPlain pre -> AllPlain suf ->
      ChainTape .left .right (pre ++ [cur] ++ suf) ->
      RedStar P.lmStep [.nt P.start] (pre.map NCGCell.sym ++ [cur.sym] ++ suf.map NCGCell.sym) ->
      SimInvNCG P (pre.map cellNT ++ [cellNT cur] ++ suf.map cellNT)
  | scan (r : PSCRule N T) (i : Nat) (u_orig u_pref v_pref cur_gap : List (GSym N T))
      (pre : List (NCGCell N T)) (cur : NCGCell N T) (suf : List (NCGCell N T)) :
      MemL r P.rules -> r.IsPropagating -> i < r.lhs.length ->
      cur.head = (.scan r i) -> AllPlain pre -> AllPlain suf ->
      ChainTape .left .right (pre ++ [cur] ++ suf) ->
      RedStar P.lmStep [.nt P.start] u_orig ->
      ExactMatchTailLM (r.lhs.take i) (r.rhs.take i) u_pref v_pref ->
      u_orig = u_pref ++ cur_gap ++ [cur.sym] ++ suf.map NCGCell.sym ->
      pre.map NCGCell.sym = v_pref ++ cur_gap ->
      NotMemL (GSym.nt (nthOr P.start r.lhs i)) cur_gap ->
      SimInvNCG P (pre.map cellNT ++ [cellNT cur] ++ suf.map cellNT)
  | unwrap (done : List T) (cur : NCGCell N T) (suf : List (NCGCell N T)) :
      cur.ltag = .mid -> cur.head = .unwrap -> AllPlain suf ->
      ChainTape .mid .right (cur :: suf) ->
      RedStar P.lmStep [.nt P.start] (done.map GSym.tm ++ [cur.sym] ++ suf.map NCGCell.sym) ->
      SimInvNCG P (done.map GSym.tm ++ [cellNT cur] ++ suf.map cellNT)

/-- Predicate identifying the unique cell symbol whose `head != .plain`. -/
def IsActiveCellSym {N T : Type} (s : GSym (NCGNT N T) T) : Prop :=
  Exists fun c : NCGCell N T => s = cellNT c /\ Ne c.head .plain

private theorem not_isActive_tm {N T : Type} (ws : List T) :
    forall z : GSym (NCGNT N T) T, IsActiveCellSym z -> NotMemL z (ws.map GSym.tm) := by
  intro z hz hm
  cases hz with | intro c hc =>
    rw [hc.1] at hm
    cases List.mem_map.mp hm with | intro _ h => cases h.2

private theorem not_isActive_allPlain {N T : Type} {cs : List (NCGCell N T)} (hp : AllPlain cs) :
    forall z : GSym (NCGNT N T) T, IsActiveCellSym z -> NotMemL z (cs.map cellNT) := by
  intro z hz hm
  cases hz with | intro c hc =>
    rw [hc.1] at hm
    cases List.mem_map.mp hm with | intro d hd =>
      injection hd.2 with h1; injection h1 with h2; subst h2
      exact hc.2 (hp d hd.1)

private theorem split_active_1 {N T : Type} {done : List T} {pre suf : List (NCGCell N T)}
    {cur c0 : NCGCell N T} {g0 g1 : List (GSym (NCGNT N T) T)}
    (heq : (done.map GSym.tm ++ pre.map cellNT) ++ [cellNT cur] ++ suf.map cellNT = g0 ++ [cellNT c0] ++ g1)
    (hcur : Ne cur.head .plain) (hp : AllPlain pre) (hs : AllPlain suf) (hc0 : Ne c0.head .plain) :
    cur = c0 /\ g0 = done.map GSym.tm ++ pre.map cellNT /\ g1 = suf.map cellNT := by
  have h := split_unique_pred IsActiveCellSym
    (Exists.intro cur (And.intro rfl hcur)) (Exists.intro c0 (And.intro rfl hc0)) heq
    (fun z hz hm => by
      cases List.mem_append.mp hm with
      | inl h1 => exact not_isActive_tm done z hz h1
      | inr h2 => exact not_isActive_allPlain hp z hz h2)
    (fun z hz hm => not_isActive_allPlain hs z hz hm)
  injection h.1 with e1; injection e1 with e2
  exact And.intro e2 (And.intro h.2.1 h.2.2)

private theorem split_active_2_right {N T : Type} {done : List T} {pre suf : List (NCGCell N T)}
    {cur c0 d0 : NCGCell N T} {g0 g1 : List (GSym (NCGNT N T) T)}
    (heq : (done.map GSym.tm ++ pre.map cellNT) ++ [cellNT cur] ++ suf.map cellNT =
      g0 ++ [cellNT c0, cellNT d0] ++ g1)
    (hcur : Ne cur.head .plain) (hp : AllPlain pre) (hs : AllPlain suf) (hc0 : Ne c0.head .plain) :
    cur = c0 /\ g0 = done.map GSym.tm ++ pre.map cellNT /\
      Exists fun suf' => suf = d0 :: suf' /\ g1 = suf'.map cellNT := by
  have hsp := split_active_1
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using heq) hcur hp hs hc0
  refine And.intro hsp.1 (And.intro hsp.2.1 ?_)
  cases suf with
  | nil => cases hsp.2.2
  | cons d suf' =>
    simp only [List.map_cons, List.cons.injEq] at hsp
    injection hsp.2.2.1 with e1; injection e1 with e2; subst e2
    exact Exists.intro suf' (And.intro rfl hsp.2.2.2)

private theorem split_active_2_left {N T : Type} {pre suf : List (NCGCell N T)}
    {cur b0 c0 : NCGCell N T} {g0 g1 : List (GSym (NCGNT N T) T)}
    (heq : pre.map cellNT ++ [cellNT cur] ++ suf.map cellNT = g0 ++ [cellNT b0, cellNT c0] ++ g1)
    (hcur : Ne cur.head .plain) (hp : AllPlain pre) (hs : AllPlain suf) (hc0 : Ne c0.head .plain) :
    cur = c0 /\ g1 = suf.map cellNT /\
      Exists fun pre' => pre = pre' ++ [b0] /\ g0 = pre'.map cellNT := by
  have hsp := split_active_1 (done := []) (g0 := g0 ++ [cellNT b0])
    (by simpa only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append] using heq)
    hcur hp hs hc0
  simp only [List.map_nil, List.nil_append] at hsp
  refine And.intro hsp.1 (And.intro hsp.2.2 ?_)
  cases pre with
  | nil =>
    have hlen := congrArg List.length hsp.2.1
    simp only [List.length_append, List.length_singleton] at hlen
    cases hlen
  | cons p ps =>
    cases list_ne_nil_split_last (p :: ps) (fun h => by cases h) with | intro pre' h1 =>
    cases h1 with | intro plast hpeq =>
      rw [hpeq, List.map_append, List.map_cons, List.map_nil] at hsp
      have hr := congrArg List.reverse hsp.2.1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hr
      injection hr with hhead htail
      have hpl : plast = b0 := by injection hhead with e1; injection e1 with e2; exact e2.symm
      have hg0 : g0 = pre'.map cellNT := by
        have hrr := congrArg List.reverse htail
        simpa only [List.reverse_reverse, List.nil_append] using hrr
      subst hpl
      exact Exists.intro pre' (And.intro hpeq hg0)

private theorem head_ne_plain_of_unwrap_cond {N T : Type} {lt : LTag} {h0 : HeadState N T}
    (hlt0 : (lt = .left /\ h0 = .idle) \/ (lt = .mid /\ h0 = .unwrap)) : Ne h0 .plain := by
  cases hlt0 with
  | inl p => rw [p.2]; intro h; cases h
  | inr p => rw [p.2]; intro h; cases h

private theorem chainTape_set_head_first {N T : Type} {lt : LTag} {rt : RTag}
    (hd : HeadState N T) (c : NCGCell N T) (cs : List (NCGCell N T))
    (h : ChainTape lt rt (c :: cs)) :
    ChainTape lt rt ({ c with head := hd } :: cs) := by
  cases cs with
  | nil => exact h
  | cons _ _ => exact h

/-- Single-step preservation of `SimInvNCG P` under `(pscgLMToNCG P).Step`. -/
theorem SimInvNCG_step {N T : Type} [DecidableEq N] [DecidableEq T] {P : PSCG N T}
    {u v : List (GSym (NCGNT N T) T)} (hu : SimInvNCG P u) (hst : (pscgLMToNCG P).Step u v) :
    SimInvNCG P v := by
  refine step_cases hst (fun gr g0 g1 hgr hstep hv_eq => ?_)
  subst hv_eq
  cases hu with
  | init =>
    cases ncg_rule_classify hgr with
    | rInit =>
      have hsp := list_app_singleton_eq hstep.symm
      rw [hsp.1, hsp.2.1]
      exact SimInvNCG.idle (NCGCell.mk .left .right .idle (.nt P.start)) [] rfl rfl
        (fun _ hm => by cases hm) (And.intro rfl rfl) (RedStar.refl _)
    | rLaunch _ _ _ _ _ | rMatchEnd _ _ _ _ _ _ _ _ _ _ _ | rUnwrapEnd _ _ _ _ =>
      cases (list_app_singleton_eq hstep.symm).2.2
    | rSkip _ _ _ _ _ _ _ _ _ _ | rMatchMid _ _ _ _ _ _ _ _ _ _ _
    | rReset _ _ _ _ | rUnwrapStep _ _ _ _ _ _ =>
      exact absurd hstep.symm list_app_pair_ne_singleton
  | done w _ =>
    have hnc := pscgLMToNCG_isNCG P gr hgr
    cases hnc.1 with | intro A hA =>
      have hm : MemL (GSym.nt A) (w.map GSym.tm) := by
        rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ hA)
      cases List.mem_map.mp hm with | intro _ h => cases h.2
  | idle cur suf hlt hhd hsuf hchain hder =>
    have hcur_ne : Ne cur.head .plain := by rw [hhd]; intro h; cases h
    cases ncg_rule_classify hgr with
    | rInit =>
      have hm : MemL (.nt .init : GSym (NCGNT N T) T) ((cur :: suf).map cellNT) := by
        rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
      cases List.mem_map.mp hm with | intro _ h => cases h.2
    | rSkip _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchEnd _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_1 (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchMid _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rReset _ _ _ _ =>
      have hsp := split_active_2_left (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      cases hsp.2.2 with | intro _ h =>
      have hlen := congrArg List.length h.1
      simp only [List.length_append, List.length_singleton] at hlen
      cases hlen
    | rLaunch r rt s hr hpr =>
      have hsp := split_active_1 (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.2.1, hsp.2.2]
      have hpos : 0 < r.lhs.length := by
        cases h : r.lhs with | nil => exact absurd h hpr.1 | cons _ _ => exact Nat.zero_lt_succ _
      let cur' : NCGCell N T := (NCGCell.mk .left rt (.scan r 0) s)
      have hch' : ChainTape .left .right ([] ++ [cur'] ++ suf) :=
        chainTape_replace_mid (pre := []) (mid1 := [cur]) (mid2 := [cur']) (suf := suf)
          (by simpa only [List.cons_append, List.nil_append] using hchain) (fun h => by cases h)
          (fun lt0 rt0 hc => by rw [hsp.1] at hc; exact hc)
      simpa only [List.nil_append, List.map_nil] using
        SimInvNCG.scan r 0 (s :: suf.map NCGCell.sym) [] [] [] [] cur' suf hr hpr hpos rfl
          (fun _ hm => by cases hm) hsuf hch' (by simpa only [hsp.1] using hder) ExactMatchTailLM.nil rfl rfl
          (fun hm => by cases hm)
    | rUnwrapEnd a lt h0 hlt0 =>
      have hsp := split_active_1 (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (head_ne_plain_of_unwrap_cond hlt0)
      have hlt_eq : lt = .left := by
        cases hlt0 with | inl h => exact h.1 | inr h => rw [hsp.1, h.2] at hhd; cases hhd
      have h0_eq : h0 = .idle := by
        cases hlt0 with | inl h => exact h.2 | inr h => rw [hsp.1, h.2] at hhd; cases hhd
      subst hlt_eq h0_eq
      have hsuf_nil : suf = [] := chainTape_suf_nil_of_right (pre := []) hchain (by rw [hsp.1])
      subst hsuf_nil
      rw [hsp.2.1, hsp.2.2]
      exact SimInvNCG.done [a] (by rw [hsp.1] at hder; exact hder)
    | rUnwrapStep a lt h0 drt ds hlt0 =>
      have hsp := split_active_2_right (done := []) (pre := [])
        (by simpa only [List.map_nil, List.nil_append, List.cons_append, List.map_cons] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (head_ne_plain_of_unwrap_cond hlt0)
      have hlt_eq : lt = .left := by
        cases hlt0 with | inl h => exact h.1 | inr h => rw [hsp.1, h.2] at hhd; cases hhd
      have h0_eq : h0 = .idle := by
        cases hlt0 with | inl h => exact h.2 | inr h => rw [hsp.1, h.2] at hhd; cases hhd
      subst hlt_eq h0_eq
      cases hsp.2.2 with | intro suf' hsuf' =>
        rw [hsp.2.1, hsuf'.2]
        have hch' : ChainTape .mid .right ((NCGCell.mk .mid drt .unwrap ds) :: suf') := by
          rw [hsp.1, hsuf'.1] at hchain
          exact chainTape_set_head_first .unwrap _ suf' hchain.2.2
        have hsuf'_plain : AllPlain suf' := fun c hc => hsuf c (by rw [hsuf'.1]; exact List.mem_cons_of_mem _ hc)
        have hder' : RedStar P.lmStep [.nt P.start] ([a].map GSym.tm ++ [ds] ++ suf'.map NCGCell.sym) := by
          rw [hsp.1, hsuf'.1] at hder; exact hder
        exact SimInvNCG.unwrap [a] (NCGCell.mk .mid drt .unwrap ds) suf' rfl rfl hsuf'_plain hch' hder'
  | reset pre cur suf hlt hhd hpre hsuf hchain hder =>
    have hcur_ne : Ne cur.head .plain := by rw [hhd]; intro h; cases h
    cases ncg_rule_classify hgr with
    | rInit =>
      have hm : MemL (.nt .init : GSym (NCGNT N T) T) (pre.map cellNT ++ [cellNT cur] ++ suf.map cellNT) := by
        rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
      cases List.mem_append.mp hm with
      | inl h1 => cases List.mem_append.mp h1 with
        | inl hp => cases List.mem_map.mp hp with | intro _ h => cases h.2
        | inr hc => cases List.mem_singleton.mp hc
      | inr hs => cases List.mem_map.mp hs with | intro _ h => cases h.2
    | rLaunch _ _ _ _ _ =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rSkip _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchEnd _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchMid _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rUnwrapEnd _ _ _ hlt0 =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (head_ne_plain_of_unwrap_cond hlt0)
      rw [hsp.1] at hhd; cases hlt0 with | inl h => rw [h.2] at hhd; cases hhd | inr h => rw [h.2] at hhd; cases hhd
    | rUnwrapStep _ _ _ _ _ hlt0 =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (head_ne_plain_of_unwrap_cond hlt0)
      rw [hsp.1] at hhd; cases hlt0 with | inl h => rw [h.2] at hhd; cases hhd | inr h => rw [h.2] at hhd; cases hhd
    | rReset lt bs crt cs =>
      have hsp := split_active_2_left hstep hcur_ne hpre hsuf (fun h => by cases h)
      cases hsp.2.2 with | intro pre' hpre' =>
        let b_old : NCGCell N T := (NCGCell.mk lt .mid .plain bs)
        let b_new : NCGCell N T := (NCGCell.mk lt .mid (resetHeadOfLTag lt) bs)
        let c_new : NCGCell N T := (NCGCell.mk .mid crt .plain cs)
        have hch' : ChainTape .left .right (pre' ++ [b_new, c_new] ++ suf) := by
          rw [hpre'.1] at hchain
          exact chainTape_replace_mid (pre := pre') (mid1 := [b_old, cur]) (mid2 := [b_new, c_new]) (suf := suf)
            (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hchain)
            (fun h => by cases h)
            (fun lt0 rt0 hc => by
              rw [hsp.1] at hc
              exact And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1 hc.2.2.2)))
        have hpre'_plain : AllPlain pre' := fun c hc => hpre c (by rw [hpre'.1]; exact List.mem_append_left _ hc)
        have hsuf'_plain : AllPlain (c_new :: suf) := fun c hc => by
          cases List.mem_cons.mp hc with | inl e => rw [e] | inr h => exact hsuf c h
        have hder' : RedStar P.lmStep [.nt P.start]
            (pre'.map NCGCell.sym ++ [b_new.sym, c_new.sym] ++ suf.map NCGCell.sym) := by
          dsimp only [b_new, c_new]
          rw [hpre'.1, hsp.1] at hder
          simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hder
        rw [hsp.2.1, hpre'.2]
        cases lt with
        | left =>
          have hpn : pre' = [] := chainTape_pre_nil_of_left
            (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hch' :
              ChainTape .left .right (pre' ++ [b_new] ++ (c_new :: suf))) rfl
          subst hpn
          simpa only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.append_assoc,
            resetHeadOfLTag, b_new, c_new] using
            SimInvNCG.idle b_new (c_new :: suf) rfl rfl hsuf'_plain
              (by simpa only [List.nil_append, List.cons_append] using hch')
              (by simpa only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] using hder')
        | mid =>
          simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
            resetHeadOfLTag, b_new, c_new] using
            SimInvNCG.reset pre' b_new (c_new :: suf) rfl rfl hpre'_plain hsuf'_plain
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hch')
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons] using hder')
  | scan r i u_orig u_pref v_pref cur_gap pre cur suf hr hpr hi hhd hpre hsuf hchain hder
      hemt hu_orig hpre_sym hgap_no =>
    have hcur_ne : Ne cur.head .plain := by rw [hhd]; intro h; cases h
    cases ncg_rule_classify hgr with
    | rInit =>
      have hm : MemL (.nt .init : GSym (NCGNT N T) T) (pre.map cellNT ++ [cellNT cur] ++ suf.map cellNT) := by
        rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
      cases List.mem_append.mp hm with
      | inl h1 => cases List.mem_append.mp h1 with
        | inl hp => cases List.mem_map.mp hp with | intro _ h => cases h.2
        | inr hc => cases List.mem_singleton.mp hc
      | inr hs => cases List.mem_map.mp hs with | intro _ h => cases h.2
    | rLaunch _ _ _ _ _ =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rReset _ _ _ _ =>
      have hsp := split_active_2_left hstep hcur_ne hpre hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rUnwrapEnd _ _ _ hlt0 =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (head_ne_plain_of_unwrap_cond hlt0)
      rw [hsp.1] at hhd; cases hlt0 with | inl h => rw [h.2] at hhd; cases hhd | inr h => rw [h.2] at hhd; cases hhd
    | rUnwrapStep _ _ _ _ _ hlt0 =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (head_ne_plain_of_unwrap_cond hlt0)
      rw [hsp.1] at hhd; cases hlt0 with | inl h => rw [h.2] at hhd; cases hhd | inr h => rw [h.2] at hhd; cases hhd
    | rSkip r' i' lt s drt ds _ _ _ hs_ne =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      have hri : r' = r /\ i' = i := by
        rw [hsp.1] at hhd; injection hhd with e1 e2; exact And.intro e1 e2
      cases hri with | intro hr_eq hi_eq =>
      cases hr_eq; cases hi_eq
      cases hsp.2.2 with | intro suf' hsuf' =>
        let c_new : NCGCell N T := (NCGCell.mk lt .mid .plain s)
        let d_new : NCGCell N T := (NCGCell.mk .mid drt (.scan r i) ds)
        have hch' : ChainTape .left .right ((pre ++ [c_new]) ++ [d_new] ++ suf') := by
          rw [hsp.1, hsuf'.1] at hchain
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            chainTape_replace_mid (pre := pre)
              (mid1 := [(NCGCell.mk lt .mid (.scan r i) s), (NCGCell.mk .mid drt .plain ds)])
              (mid2 := [c_new, d_new]) (suf := suf')
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hchain)
              (fun h => by cases h) (fun _ _ hc => hc)
        have hpre'_plain : AllPlain (pre ++ [c_new]) := allPlain_append.mpr
          (And.intro hpre (fun c hc => by simp only [List.mem_singleton] at hc; rw [hc]))
        have hsuf'_plain : AllPlain suf' := fun c hc => hsuf c (by rw [hsuf'.1]; exact List.mem_cons_of_mem _ hc)
        have hu' : u_orig = u_pref ++ (cur_gap ++ [s]) ++ [d_new.sym] ++ suf'.map NCGCell.sym := by
          rw [hu_orig, hsp.1, hsuf'.1]
          simp only [d_new, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
        have hpre'_sym : (pre ++ [c_new]).map NCGCell.sym = v_pref ++ (cur_gap ++ [s]) := by
          rw [List.map_append, List.map_cons, List.map_nil, hpre_sym, List.append_assoc]
        have hno' : NotMemL (.nt (nthOr P.start r.lhs i)) (cur_gap ++ [s]) := fun hm => by
          cases List.mem_append.mp hm with
          | inl hg => exact hgap_no hg
          | inr hs => exact hs_ne (List.mem_singleton.mp hs).symm
        rw [hsp.2.1, hsuf'.2]
        simpa only [c_new, d_new, List.map_nil, List.nil_append, List.map_append, List.map_cons,
          List.append_assoc, List.cons_append] using
          SimInvNCG.scan r i u_orig u_pref v_pref (cur_gap ++ [s]) (pre ++ [c_new]) d_new suf'
            hr hpr hi rfl hpre'_plain hsuf'_plain hch' hder hemt hu' hpre'_sym hno'
    | rMatchMid r' i' lt drt ds y ys _ _ _ hi1_ne hrhs =>
      have hsp := split_active_2_right (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      have hri : r' = r /\ i' = i := by
        rw [hsp.1] at hhd; injection hhd with e1 e2; exact And.intro e1 e2
      cases hri with | intro hr_eq hi_eq =>
      cases hr_eq; cases hi_eq
      cases hsp.2.2 with | intro suf' hsuf' =>
        let exp := expandCells lt .mid .plain (y :: ys)
        let d_new : NCGCell N T := (NCGCell.mk .mid drt (.scan r (i + 1)) ds)
        have hexp_ne : Ne exp [] := by dsimp only [exp]; rw [expandCells_cons]; intro h; cases h
        have hch' : ChainTape .left .right ((pre ++ exp) ++ [d_new] ++ suf') := by
          rw [hsp.1, hsuf'.1] at hchain
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            chainTape_replace_mid (pre := pre)
              (mid1 := [(NCGCell.mk lt .mid (.scan r i) (.nt (nthOr P.start r.lhs i))),
                (NCGCell.mk .mid drt .plain ds)])
              (mid2 := exp ++ [d_new]) (suf := suf')
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hchain)
              (fun h => by cases h)
              (fun lt0 rt0 hc => by
                have hexp_ch : ChainTape lt0 .mid exp := by
                  have hlt0 : lt = lt0 := hc.1
                  dsimp only [exp]; rw [hlt0]
                  exact expandCells_chainTape lt0 .mid .plain (y :: ys) (fun h => by cases h)
                exact (chainTape_append_iff hexp_ne (fun h => by cases h)).mpr
                  (And.intro hexp_ch (And.intro rfl hc.2.2.2)))
        have hexp_plain : AllPlain exp := by
          have hex : exp = (NCGCell.mk lt .mid .plain y) :: expandTail .mid ys := by
            cases ys <;> rfl
          rw [hex]
          intro c hc; cases List.mem_cons.mp hc with
          | inl e => rw [e]
          | inr h => exact expandTail_allPlain .mid ys c h
        have hpre'_plain : AllPlain (pre ++ exp) := allPlain_append.mpr (And.intro hpre hexp_plain)
        have hsuf'_plain : AllPlain suf' := fun c hc => hsuf c (by rw [hsuf'.1]; exact List.mem_cons_of_mem _ hc)
        have hi1 : i + 1 < r.lhs.length := Nat.lt_of_le_of_ne hi hi1_ne
        have hemt' : ExactMatchTailLM (r.lhs.take (i + 1)) (r.rhs.take (i + 1))
            (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)]) (v_pref ++ cur_gap ++ (y :: ys)) := by
          rw [list_take_succ_nthOr P.start r.lhs i hi, list_take_succ_nthOr [] r.rhs i (by rw [<- hpr.2.1]; exact hi),
            hrhs]
          exact exactMatchTailLM_snoc hemt hgap_no
        have hu' : u_orig = (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)]) ++ [] ++ [d_new.sym] ++
            suf'.map NCGCell.sym := by
          rw [hu_orig, hsp.1, hsuf'.1]
          simp only [d_new, List.map_cons, List.nil_append, List.append_assoc, List.cons_append]
        have hpre'_sym : (pre ++ exp).map NCGCell.sym = (v_pref ++ cur_gap ++ (y :: ys)) ++ [] := by
          rw [List.map_append, expandCells_map_sym, hpre_sym]
          simp only [List.append_nil, List.append_assoc]
        rw [hsp.2.1, hsuf'.2]
        simpa only [exp, d_new, List.map_nil, List.nil_append, List.map_append, List.append_assoc] using
          SimInvNCG.scan r (i + 1) u_orig (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)])
            (v_pref ++ cur_gap ++ (y :: ys)) [] (pre ++ exp) d_new suf' hr hpr hi1 rfl hpre'_plain hsuf'_plain
            hch' hder hemt' hu' hpre'_sym (fun hm => by cases hm)
    | rMatchEnd r' i' lt rt y ys _ _ _ hi1 hrhs =>
      have hsp := split_active_1 (done := []) (by simpa only [List.map_nil, List.nil_append] using hstep)
        hcur_ne hpre hsuf (fun h => by cases h)
      have hri : r' = r /\ i' = i := by
        rw [hsp.1] at hhd; injection hhd with e1 e2; exact And.intro e1 e2
      cases hri with | intro hr_eq hi_eq =>
      cases hr_eq; cases hi_eq
      have htl : r.lhs.take (i + 1) = r.lhs := List.take_of_length_le (Nat.le_of_eq hi1.symm)
      have htr : r.rhs.take (i + 1) = r.rhs := List.take_of_length_le (by rw [<- hpr.2.1, hi1]; exact Nat.le_refl _)
      have hemt_full : ExactMatchTailLM r.lhs r.rhs
          (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)]) (v_pref ++ cur_gap ++ nthOr [] r.rhs i) := by
        have hemt1 : ExactMatchTailLM (r.lhs.take (i + 1)) (r.rhs.take (i + 1))
            (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)]) (v_pref ++ cur_gap ++ nthOr [] r.rhs i) := by
          rw [list_take_succ_nthOr P.start r.lhs i hi, list_take_succ_nthOr [] r.rhs i (by rw [<- hpr.2.1]; exact hi)]
          exact exactMatchTailLM_snoc hemt hgap_no
        rw [htl, htr] at hemt1
        exact hemt1
      have hap_lm : r.Applies .leftmost u_orig (pre.map NCGCell.sym ++ nthOr [] r.rhs i ++ suf.map NCGCell.sym) := by
        have hmt := exactMatchTailLM_to_matchTailLM (suf.map NCGCell.sym) hemt_full
        have hu_eq : (u_pref ++ cur_gap ++ [.nt (nthOr P.start r.lhs i)]) ++ suf.map NCGCell.sym = u_orig := by
          rw [hu_orig, hsp.1]
        have hv_eq : (v_pref ++ cur_gap ++ nthOr [] r.rhs i) ++ suf.map NCGCell.sym =
            pre.map NCGCell.sym ++ nthOr [] r.rhs i ++ suf.map NCGCell.sym := by
          rw [hpre_sym]
        rw [hu_eq, hv_eq] at hmt
        exact matchTailLM_to_applies hmt
      have hder_new : RedStar P.lmStep [.nt P.start]
          (pre.map NCGCell.sym ++ (y :: ys) ++ suf.map NCGCell.sym) := by
        rw [<- hrhs]
        exact RedStar.tail hder (Exists.intro r (And.intro hr hap_lm))
      let exp := expandCells lt rt (resetHeadOfLTag lt) (y :: ys)
      have hch' : ChainTape .left .right (pre ++ exp ++ suf) := by
        rw [hsp.1] at hchain
        exact chainTape_replace_mid hchain (fun h => by cases h) (fun lt0 rt0 hc => by
          have hlt0 : lt = lt0 := hc.1; have hrt0 : rt = rt0 := hc.2
          dsimp only [exp]; rw [hlt0, hrt0]
          exact expandCells_chainTape lt0 rt0 (resetHeadOfLTag lt0) (y :: ys) (fun h => by cases h))
      let c_head : NCGCell N T :=
        { ltag := lt, rtag := rtagTail rt ys, head := resetHeadOfLTag lt, sym := y }
      have hexp_eq : exp = c_head :: expandTail rt ys := by
        dsimp only [exp, c_head, rtagTail]
        cases ys <;> rfl
      have htail_plain : AllPlain (expandTail rt ys ++ suf) :=
        allPlain_append.mpr (And.intro (expandTail_allPlain rt ys) hsuf)
      have hder_split : RedStar P.lmStep [.nt P.start]
          (pre.map NCGCell.sym ++ [c_head.sym] ++ (expandTail rt ys ++ suf).map NCGCell.sym) := by
        have hsym : [c_head.sym] ++ (expandTail rt ys).map NCGCell.sym = y :: ys := by
          rw [List.cons_append, List.nil_append, <- List.map_cons, <- hexp_eq, expandCells_map_sym]
        rw [List.map_append, <- List.append_assoc (pre.map NCGCell.sym ++ [c_head.sym]),
          List.append_assoc (pre.map NCGCell.sym) [c_head.sym], hsym]
        exact hder_new
      rw [hsp.2.1, hsp.2.2]
      have hrhs_rw : (expandCells lt rt (resetHeadOfLTag lt) (y :: ys)).map cellNT =
          [cellNT c_head] ++ (expandTail rt ys).map cellNT := by
        change exp.map cellNT = _; rw [hexp_eq, List.map_cons, List.cons_append, List.nil_append]
      rw [List.map_nil, List.nil_append, hrhs_rw]
      cases lt with
      | left =>
        have hpn : pre = [] := chainTape_pre_nil_of_left
          (by rw [hsp.1] at hchain; exact hchain) rfl
        subst hpn
        simpa only [c_head, rtagTail, List.map_nil, List.nil_append, List.map_cons, List.map_append,
          List.cons_append, List.append_assoc] using
          SimInvNCG.idle c_head (expandTail rt ys ++ suf) rfl rfl htail_plain
            (by simpa only [hexp_eq, List.nil_append, List.cons_append] using hch')
            (by simpa only [List.map_nil, List.nil_append, List.cons_append] using hder_split)
      | mid =>
        simpa only [c_head, rtagTail, List.map_append, List.append_assoc, List.cons_append, List.nil_append] using
          SimInvNCG.reset pre c_head (expandTail rt ys ++ suf) rfl rfl hpre htail_plain
            (by simpa only [hexp_eq, List.append_assoc, List.cons_append, List.nil_append] using hch')
            (by simpa only [List.append_assoc] using hder_split)
  | unwrap done cur suf hlt hhd hsuf hchain hder =>
    have hcur_ne : Ne cur.head .plain := by rw [hhd]; intro h; cases h
    cases ncg_rule_classify hgr with
    | rInit =>
      have hm : MemL (.nt .init : GSym (NCGNT N T) T) (done.map GSym.tm ++ [cellNT cur] ++ suf.map cellNT) := by
        rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
      cases List.mem_append.mp hm with
      | inl h1 => cases List.mem_append.mp h1 with
        | inl hd => cases List.mem_map.mp hd with | intro _ h => cases h.2
        | inr hc => cases List.mem_singleton.mp hc
      | inr hs => cases List.mem_map.mp hs with | intro _ h => cases h.2
    | rLaunch _ _ _ _ _ =>
      have hsp := split_active_1 (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rSkip _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchEnd _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_1 (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rMatchMid _ _ _ _ _ _ _ _ _ _ _ =>
      have hsp := split_active_2_right (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rReset lt bs crt cs =>
      have hsp := split_active_1 (pre := []) (g0 := _ ++ [cellNT (NCGCell.mk lt .mid .plain bs)])
        (by simpa only [List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (fun h => by cases h)
      rw [hsp.1] at hhd; cases hhd
    | rUnwrapEnd a lt h0 hlt0 =>
      have hsp := split_active_1 (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (head_ne_plain_of_unwrap_cond hlt0)
      have hlt_eq : lt = .mid := by
        cases hlt0 with | inl h => rw [hsp.1, h.2] at hhd; cases hhd | inr h => exact h.1
      have h0_eq : h0 = .unwrap := by
        cases hlt0 with | inl h => rw [hsp.1, h.2] at hhd; cases hhd | inr h => exact h.2
      subst hlt_eq h0_eq
      have hsuf_nil : suf = [] := chainTape_suf_nil_of_right (pre := []) hchain (by rw [hsp.1])
      subst hsuf_nil
      rw [hsp.2.1, hsp.2.2]
      simpa only [List.map_nil, List.map_cons, List.append_nil, List.map_append, List.append_assoc] using
        SimInvNCG.done (done ++ [a]) (by
          rw [hsp.1] at hder
          change RedStar P.lmStep [.nt P.start] ((done ++ [a]).map GSym.tm)
          simpa only [List.map_nil, List.map_cons, List.append_nil, List.map_append] using hder)
    | rUnwrapStep a lt h0 drt ds hlt0 =>
      have hsp := split_active_2_right (pre := []) (by simpa only [List.map_nil, List.append_nil] using hstep)
        hcur_ne (fun _ hm => by cases hm) hsuf (head_ne_plain_of_unwrap_cond hlt0)
      have hlt_eq : lt = .mid := by
        cases hlt0 with | inl h => rw [hsp.1, h.2] at hhd; cases hhd | inr h => exact h.1
      have h0_eq : h0 = .unwrap := by
        cases hlt0 with | inl h => rw [hsp.1, h.2] at hhd; cases hhd | inr h => exact h.2
      subst hlt_eq h0_eq
      cases hsp.2.2 with | intro suf' hsuf' =>
        have hch' : ChainTape .mid .right ((NCGCell.mk .mid drt .unwrap ds) :: suf') := by
          rw [hsp.1, hsuf'.1] at hchain
          exact chainTape_set_head_first .unwrap _ suf' hchain.2.2
        have hsuf'_plain : AllPlain suf' := fun c hc => hsuf c (by rw [hsuf'.1]; exact List.mem_cons_of_mem _ hc)
        have hder' : RedStar P.lmStep [.nt P.start] ((done ++ [a]).map GSym.tm ++ [ds] ++ suf'.map NCGCell.sym) := by
          rw [hsp.1, hsuf'.1] at hder
          simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hder
        rw [hsp.2.1, hsuf'.2]
        simpa only [List.map_nil, List.append_nil, List.map_append, List.map_cons,
          List.append_assoc, List.cons_append, List.nil_append] using
          SimInvNCG.unwrap (done ++ [a]) (NCGCell.mk .mid drt .unwrap ds) suf' rfl rfl hsuf'_plain hch' hder'

/-- Soundness of `pscgLMToNCG P`: `(pscgLMToNCG P).Lang w -> P.langLM w`. -/
theorem pscgLMToNCG_sound {N T : Type} [DecidableEq N] [DecidableEq T]
    (P : PSCG N T) {w : List T} (hw : (pscgLMToNCG P).Lang w) : P.langLM w := by
  have hinv : SimInvNCG P (w.map GSym.tm) := by
    suffices forall s, (pscgLMToNCG P).Derives [.nt .init] s -> SimInvNCG P s from this (w.map GSym.tm) hw
    intro s hs
    induction hs with
    | refl => exact SimInvNCG.init
    | tail _ hstep ih => exact SimInvNCG_step ih hstep
  have no_nt : forall {s : List (GSym (NCGNT N T) T)} {x : NCGNT N T},
      s = w.map GSym.tm -> MemL (.nt x) s -> False := fun heq hm => by
    rw [heq] at hm; cases List.mem_map.mp hm with | intro _ h => cases h.2
  have hind : forall (xs ys : List T),
      xs.map (GSym.tm : T -> GSym (NCGNT N T) T) = ys.map GSym.tm -> xs = ys := by
    intro xs; induction xs with
    | nil => intro ys h; cases ys <;> cases h; rfl
    | cons _ _ ih =>
      intro ys h; cases ys with | nil => cases h | cons _ _ =>
        injection h with h1 h2; injection h1 with h1'; rw [h1', ih _ h2]
  suffices forall s, SimInvNCG P s -> s = w.map GSym.tm -> P.langLM w from this (w.map GSym.tm) hinv rfl
  intro s hs heq
  cases hs with
  | init => exact absurd (List.mem_cons_self ..) (no_nt heq)
  | done w' hw' => rw [<- hind w' w heq]; exact hw'
  | idle _ _ _ _ _ _ _ => exact absurd (List.mem_cons_self ..) (no_nt heq)
  | reset _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))) (no_nt heq)
  | scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))) (no_nt heq)
  | unwrap _ _ _ _ _ _ _ _ =>
    exact absurd (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))) (no_nt heq)

/-- Exact language equivalence `L(pscgLMToNCG P) = L(P, lm)` whenever `P.IsPropagating`. -/
theorem pscgLMToNCG_lang {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} (hprop : P.IsPropagating) (w : List T) :
    (pscgLMToNCG P).Lang w <-> P.langLM w :=
  Iff.intro (pscgLMToNCG_sound P) (pscgLMToNCG_complete hprop)

/-- Direct context-sensitive grammar simulating leftmost derivations of `P`, via `ncgToKNF` + `knfToCSG`. -/
def pscgLMToCSG {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) :
    Grammar (CSym (B2NT (BinNT (IsoNT (NCGNT N T) T)))) T :=
  knfToCSG (ncgToKNF (pscgLMToNCG P))

/-- Every rule emitted by `pscgLMToCSG P` is strictly context-sensitive (`IsCSG`). -/
theorem pscgLMToCSG_isCSG {N T : Type} [DecidableEq N] [DecidableEq T] (P : PSCG N T) :
    (pscgLMToCSG P).IsCSG :=
  knfToCSG_isCSG (ncgToKNF (pscgLMToNCG P))

/-- Exact language equivalence `L(pscgLMToCSG P) = L(P, lm)` whenever `P.IsPropagating`. -/
theorem pscgLMToCSG_lang {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} (hprop : P.IsPropagating) (w : List T) :
    (pscgLMToCSG P).Lang w <-> P.langLM w :=
  Iff.trans (knfToCSG_lang (ncgToKNF (pscgLMToNCG P)) w)
    (Iff.trans (ncgToKNF_lang (pscgLMToNCG_isNCG P) w) (pscgLMToNCG_lang hprop w))

end PNP.MasopustT08
