/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Minsky (1961): Post `2`-Tag System Undecidability and Sharp Threshold Contrasts

This module formalizes the Post `2`-Tag system halves of Marvin L. Minsky's landmark 1961
paper, *"Recursive Unsolvability of Post's Problem of 'Tag' and other Topics in Theory of
Turing Machines"* (*The Annals of Mathematics* **74**(3):437–455, 1961), together with
the Cocke–Minsky (1964) deletion-number-`2` sharpening and both sharpness contrasts
(`1`-Tag and `1`-counter decidability).

## Main Results

1. **Post `d`-Tag Systems (`TagSystem d`):** Concrete deterministic deletion-number-`d`
   tag systems over `ℕ` (and finite-alphabet `PolyTagSystem α d`), iterated transitions
   `tagStepN`, and a general repeated-pair pass lemma (`tagStepN2_repPair`).
2. **Constructive `2`-Counter → `2`-Tag Compilation (`compile2CMTo2Tag`):**
   A stride-`27` per-state compiler implementing the Cocke–Minsky parity-doubling simulation
   of any `Minsky2CM` by a `2`-Tag system (`minsky2CM_to_2tag_simulation`).
3. **Universal `2`-Tag Machine & Post `2`-Tag Halting Undecidability:**
   - `exists_universal_two_tag` and `universal_two_tag_undecidable`: a single fixed
     universal `2`-Tag system `T_U` whose halting problem on initial words is undecidable.
   - `minsky61_post_two_tag_undecidable`: the `2`-Tag halting problem `TwoTagHalting` is
     recursively enumerable (`REPred`), not co-recursively enumerable (`¬ REPredᶜ`), and
     undecidable (`¬ ComputablePred`).
4. **Sharpness Contrasts (Threshold Tightness):**
   - `oneTag_halts_iff_erasing` & `oneTag_halts_decidable`: deletion-number-`1` tag systems
     over any finite alphabet have a constructively decidable halting problem (characterized
     by finite fixed-point erasure closure), and length-nonincreasing `1`-Tag runs are
     ultimately periodic (`oneTag_length_bounded_periodic`).
   - `decideOneCounterHalts`, `decideOneCounterHalts_iff`, and `oneCounter_halts_decidable`:
     `1`-counter Minsky machines have a constructively decidable halting problem via
     above-threshold linear cycle acceleration into a finite `N × N` state box.
5. **Kernel-Verified Concrete Traces:** `rfl`-verified executions of `Minsky2CM` adder and
   tripler programs, a halting `2`-Tag word, and a non-halting periodic `2`-Tag fixed point.
-/

namespace PNP.Minsky61

open Encodable

/-! ## Section 1: Post `d`-Tag Systems and Repeated-Pair Pass Lemmas -/

/-- A concrete Post `d`-Tag system over natural-number symbols, specified by its production
table `prod` (symbols outside `prod.length` default to the empty production `[]`). -/
structure TagSystem (d : ℕ) where
  -- Production table mapping symbol `a` to `prod[a]?.getD []`.
  prod : List (List ℕ)
  deriving DecidableEq, Repr

/-- Production lookup for a `TagSystem d`, defaulting out-of-range symbols to `[]`. -/
def tagRule {d : ℕ} (T : TagSystem d) (a : ℕ) : List ℕ :=
  (T.prod[a]?).getD []

/-- Single deterministic step of a `TagSystem d`: halts (`none`) when `w.length < d`;
otherwise deletes the first `d` symbols and appends `tagRule T a` for the head symbol `a`. -/
def tagStep {d : ℕ} (T : TagSystem d) (w : List ℕ) : Option (List ℕ) :=
  if w.length < d then none
  else
    match w with
    | [] => none
    | a :: _ => some (w.drop d ++ tagRule T a)

/-- Iterated `t`-step transition of a `TagSystem d`. -/
abbrev tagStepN {d : ℕ} (T : TagSystem d) (t : ℕ) (w : List ℕ) : Option (List ℕ) :=
  detStepN (tagStep T) t w

/-- A `TagSystem d` halts from word `w` in exact step count `t` at terminal word `w_end`. -/
abbrev TagHaltsIn {d : ℕ} (T : TagSystem d) (t : ℕ) (w w_end : List ℕ) : Prop :=
  DetHaltsIn (tagStep T) t w w_end

/-- A `TagSystem d` eventually halts from initial word `w`. -/
abbrev TagHaltsFrom {d : ℕ} (T : TagSystem d) (w : List ℕ) : Prop :=
  DetHaltsFrom (tagStep T) w

/-- Single-step evaluation of a `2`-Tag system on a word starting with `[a, b] ++ rest`. -/
theorem tagStep2_cons_cons (T : TagSystem 2) (a b : ℕ) (rest : List ℕ) :
    tagStep T (a :: b :: rest) = some (rest ++ tagRule T a) := by
  simp [tagStep]

/-- A `2`-Tag system halts immediately on the empty word. -/
theorem tagStep2_nil (T : TagSystem 2) : tagStep T [] = none := by
  simp [tagStep]

/-- `n`-fold concatenation of a list `l`. -/
def repList : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, l => l ++ repList n l

/-- `repList` of `0` is empty. -/
@[simp] theorem repList_zero (l : List ℕ) : repList 0 l = [] := rfl

/-- `repList` of `n + 1` prepends `l`. -/
@[simp] theorem repList_succ (n : ℕ) (l : List ℕ) : repList (n + 1) l = l ++ repList n l := rfl

/-- `repList` of `1` is `l`. -/
@[simp] theorem repList_one (l : List ℕ) : repList 1 l = l := by
  simp [repList]

/-- `repList` of the empty list is always empty. -/
@[simp] theorem repList_nil (n : ℕ) : repList n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repList, ih]

/-- `repList` distributes over addition in the repetition count. -/
theorem repList_add (m n : ℕ) (l : List ℕ) :
    repList (m + n) l = repList m l ++ repList n l := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, repList, ih, List.append_assoc]

/-- Appending one copy of `l` on the right increases `repList n l` to `repList (n + 1) l`. -/
theorem repList_succ_right (n : ℕ) (l : List ℕ) :
    repList n l ++ l = repList (n + 1) l := by
  have h := repList_add n 1 l
  simpa using h.symm

/-- Repeating `l ++ l` `n` times equals repeating `l` `2 * n` times. -/
theorem repList_double (n : ℕ) (l : List ℕ) :
    repList n (l ++ l) = repList (2 * n) l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    simp only [repList_succ, ih, List.append_assoc]

/-- Repeating a duplicated singleton `[u, u]` `n` times equals repeating `[u]` `2 * n` times. -/
theorem repList_pair_same (n : ℕ) (u : ℕ) :
    repList n [u, u] = repList (2 * n) [u] := by
  simpa using repList_double n [u]

/-- Master `2`-Tag repeated-pair pass lemma: executing `n` steps on `repList n [a, b] ++ tail`
deletes all `n` pairs and appends `repList n (tagRule T a)` to `tail`. -/
theorem tagStepN2_repPair (T : TagSystem 2) (a b : ℕ) (n : ℕ) (tail : List ℕ) :
    tagStepN T n (repList n [a, b] ++ tail) = some (tail ++ repList n (tagRule T a)) := by
  induction n generalizing tail with
  | zero => simp [tagStepN, detStepN_zero]
  | succ n ih =>
    unfold tagStepN
    rw [detStepN_succ]
    change (tagStep T (a :: b :: (repList n [a, b] ++ tail))).bind (tagStepN T n) = _
    rw [tagStep2_cons_cons, Option.bind_some]
    rw [List.append_assoc]
    rw [ih (tail ++ tagRule T a)]
    simp [List.append_assoc]

/-- Single pair step convenience corollary of `tagStepN2_repPair`. -/
theorem tagStepN2_one_pair (T : TagSystem 2) (a b : ℕ) (tail : List ℕ) :
    tagStepN T 1 ([a, b] ++ tail) = some (tail ++ tagRule T a) := by
  simpa [repList_one] using tagStepN2_repPair T a b 1 tail

/-- Odd-parity regrouping lemma for Cocke–Minsky zero-branch phase shift:
`[y] ++ repList (r + 1) [v, z] = [y, v] ++ repList r [z, v] ++ [z]`. -/
theorem cons_append_repPair_succ (y v z : ℕ) (r : ℕ) :
    [y] ++ repList (r + 1) [v, z] = [y, v] ++ repList r [z, v] ++ [z] := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih =>
    calc
      [y] ++ repList (r + 2) [v, z]
          = [y, v] ++ ([z] ++ repList (r + 1) [v, z]) := by simp [repList]
      _ = [y, v] ++ ([z, v] ++ repList r [z, v] ++ [z]) := by rw [ih z]
      _ = [y, v] ++ repList (r + 1) [z, v] ++ [z] := by simp [repList]

/-! ## Section 2: Constructive `2`-Counter → `2`-Tag Compiler (`compile2CMTo2Tag`) -/

/-- Stride-`27` symbol identifier for state `q` and local slot `k < 27` (symbol `0` is dummy). -/
abbrev tagSym (q k : ℕ) : ℕ := 1 + 27 * q + k

/-- The 27-entry production block for state `q` of a `Minsky2CM` of program length `N`. -/
def tagBlock (N q : ℕ) (ins : Option (MinskyInstr 2)) : List (List ℕ) :=
  match ins with
  | none => List.replicate 27 []
  | some .halt => List.replicate 27 []
  | some (.inc r next) =>
    let t := min next N
    if r.val = 0 then
      [[tagSym t 0, 0], [tagSym t 1, 0, tagSym t 1, 0], [tagSym t 2, 0], [tagSym t 3, 0]] ++
        List.replicate 23 []
    else
      [[tagSym t 0, 0], [tagSym t 1, 0], [tagSym t 2, 0], [tagSym t 3, 0, tagSym t 3, 0]] ++
        List.replicate 23 []
  | some (.decJump r nz ns) =>
    let tz := min nz N
    let ts := min ns N
    if r.val = 0 then
      [ [tagSym q 4, 0],                     -- 0: A -> [U, 0]
        [tagSym q 5],                        -- 1: a -> [u]
        [tagSym q 6, tagSym q 7],            -- 2: B -> [V, y]
        [tagSym q 8, tagSym q 9],            -- 3: b -> [v, z]
        [tagSym q 10, tagSym q 11],          -- 4: U -> [C, e]
        [tagSym q 12, tagSym q 13],          -- 5: u -> [c, f]
        [tagSym q 14, tagSym q 15],          -- 6: V -> [D, g]
        [tagSym q 18, tagSym q 19, 0],       -- 7: y -> [Pad, W, 0]
        [tagSym q 16, tagSym q 17],          -- 8: v -> [d, h]
        [tagSym q 20, 0],                    -- 9: z -> [w, 0]
        [tagSym ts 0, 0],                    -- 10: C -> [A_ts, 0]
        [tagSym tz 0, 0],                    -- 11: e -> [A_tz, 0]
        [tagSym ts 1, 0],                    -- 12: c -> [a_ts, 0]
        [tagSym tz 1, 0],                    -- 13: f -> [a_tz, 0]
        [tagSym ts 2, 0],                    -- 14: D -> [B_ts, 0]
        [],                                  -- 15: g -> []
        [tagSym ts 3, 0],                    -- 16: d -> [b_ts, 0]
        [],                                  -- 17: h -> []
        [],                                  -- 18: Pad -> []
        [tagSym tz 2, 0],                    -- 19: W -> [B_tz, 0]
        [tagSym tz 3, 0],                    -- 20: w -> [b_tz, 0]
        [], [], [], [], [], [] ]             -- 21..26 unused
    else
      [ [tagSym q 21, 0],                    -- 0: A -> [A1, 0]
        [tagSym q 22, 0],                    -- 1: a -> [a1, 0]
        [tagSym q 4, 0],                     -- 2: B -> [U, 0]
        [tagSym q 5],                        -- 3: b -> [u]
        [tagSym q 10, tagSym q 11],          -- 4: U -> [C, e]
        [tagSym q 12, tagSym q 13],          -- 5: u -> [c, f]
        [tagSym q 14, tagSym q 15],          -- 6: V -> [D, g]
        [tagSym q 18, tagSym q 19, 0],       -- 7: y -> [Pad, W, 0]
        [tagSym q 16, tagSym q 17],          -- 8: v -> [d, h]
        [tagSym q 20, 0],                    -- 9: z -> [w, 0]
        [tagSym q 25, 0],                    -- 10: C -> [B2s, 0]
        [tagSym q 23, 0],                    -- 11: e -> [B2, 0]
        [tagSym q 26, 0],                    -- 12: c -> [b2s, 0]
        [tagSym q 24, 0],                    -- 13: f -> [b2, 0]
        [tagSym ts 0, 0],                    -- 14: D -> [A_ts, 0]
        [],                                  -- 15: g -> []
        [tagSym ts 1, 0],                    -- 16: d -> [a_ts, 0]
        [],                                  -- 17: h -> []
        [],                                  -- 18: Pad -> []
        [tagSym tz 0, 0],                    -- 19: W -> [A_tz, 0]
        [tagSym tz 1, 0],                    -- 20: w -> [a_tz, 0]
        [tagSym q 6, tagSym q 7],            -- 21: A1 -> [V, y]
        [tagSym q 8, tagSym q 9],            -- 22: a1 -> [v, z]
        [tagSym tz 2, 0],                    -- 23: B2 -> [B_tz, 0]
        [tagSym tz 3, 0],                    -- 24: b2 -> [b_tz, 0]
        [tagSym ts 2, 0],                    -- 25: B2s -> [B_ts, 0]
        [tagSym ts 3, 0] ]                   -- 26: b2s -> [b_ts, 0]

/-- Every `tagBlock` has exact length `27`. -/
theorem tagBlock_length (N q : ℕ) (ins : Option (MinskyInstr 2)) :
    (tagBlock N q ins).length = 27 := by
  cases ins with
  | none => rfl
  | some ins =>
    cases ins with
    | halt => rfl
    | inc r next => dsimp only [tagBlock]; split_ifs <;> rfl
    | decJump r nz ns => dsimp only [tagBlock]; split_ifs <;> rfl

/-- Constructive Cocke–Minsky compiler from any `2`-counter Minsky machine to a `2`-Tag system. -/
def compile2CMTo2Tag (M : Minsky2CM) : TagSystem 2 :=
  ⟨[] :: (List.range (M.prog.length + 1)).flatMap fun q => tagBlock M.prog.length q M.prog[q]?⟩

/-- Uniform-block-length `flatMap` indexing helper. -/
private theorem getElem?_flatMap_uniform {α β : Type*} (B : ℕ) (f : α → List β)
    (hlen : ∀ x, (f x).length = B) (xs : List α) (q k : ℕ) (hq : q < xs.length) (hk : k < B) :
    (xs.flatMap f)[B * q + k]? = (f xs[q])[k]? := by
  induction xs generalizing q with
  | nil => cases hq
  | cons x xs ih =>
    cases q with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hlen]; exact hk)]
    | succ q =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (f x).length ≤ B * (q + 1) + k := by
        rw [hlen, Nat.mul_succ]; omega
      rw [List.getElem?_append_right hge, hlen]
      have hsub : B * (q + 1) + k - B = B * q + k := by
        rw [Nat.mul_succ]; omega
      rw [hsub]
      exact ih q (Nat.lt_of_succ_lt_succ hq)

/-- Exact production lookup in `compile2CMTo2Tag M` for any valid state `q ≤ M.prog.length`
and local slot `k < 27`. -/
theorem tagRule_compile2CMTo2Tag (M : Minsky2CM) (q : ℕ) (hq : q ≤ M.prog.length)
    (k : ℕ) (hk : k < 27) :
    tagRule (compile2CMTo2Tag M) (tagSym q k) =
      ((tagBlock M.prog.length q M.prog[q]?)[k]?).getD [] := by
  unfold tagRule compile2CMTo2Tag tagSym
  have hidx : 1 + 27 * q + k = (27 * q + k) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlt : q < (List.range (M.prog.length + 1)).length := by
    rw [List.length_range]; omega
  rw [getElem?_flatMap_uniform 27 (fun q' => tagBlock M.prog.length q' M.prog[q']?)
    (fun q' => tagBlock_length M.prog.length q' M.prog[q']?) _ q k hlt hk]
  simp [List.getElem_range]

/-- Exponential `2`-Tag word encoding of a `2`-counter configuration `c = (pc, c0, c1)`:
`[A q, 0] ++ repList (2^c0) [a q, 0] ++ [B q, 0] ++ repList (2^c1) [b q, 0]` where
`q = min c.pc M.prog.length`. -/
def encodeTagCfg (M : Minsky2CM) (c : MinskyConfig 2) : List ℕ :=
  let q := min c.pc M.prog.length
  [tagSym q 0, 0] ++ repList (2 ^ (c.regs 0)) [tagSym q 1, 0] ++
    [tagSym q 2, 0] ++ repList (2 ^ (c.regs 1)) [tagSym q 3, 0]

/-- Helper: executing one `2`-Tag step on `[a, b] ++ tail` when `tagRule` is known. -/
private theorem tagStepN2_pair_eq (T : TagSystem 2) (a b : ℕ) (out tail : List ℕ)
    (hr : tagRule T a = out) :
    tagStepN T 1 ([a, b] ++ tail) = some (tail ++ out) := by
  rw [tagStepN2_one_pair, hr]

/-- Helper: executing `n` `2`-Tag steps on `repList n [a, b] ++ tail` when `tagRule` is known. -/
private theorem tagStepN2_repPair_eq (T : TagSystem 2) (a b : ℕ) (n : ℕ) (out tail : List ℕ)
    (hr : tagRule T a = out) :
    tagStepN T n (repList n [a, b] ++ tail) = some (tail ++ repList n out) := by
  rw [tagStepN2_repPair, hr]

/-- Helper: generic 4-segment pass `[p0, q0] ++ repList n [p1, q1] ++ [p2, q2] ++ repList m [p3, q3]`. -/
private theorem tagStepN2_four_pass (T : TagSystem 2)
    (p0 q0 p1 q1 p2 q2 p3 q3 : ℕ) (n m : ℕ) (o0 o1 o2 o3 : List ℕ)
    (h0 : tagRule T p0 = o0) (h1 : tagRule T p1 = o1)
    (h2 : tagRule T p2 = o2) (h3 : tagRule T p3 = o3) :
    tagStepN T (1 + n + 1 + m)
      ([p0, q0] ++ repList n [p1, q1] ++ [p2, q2] ++ repList m [p3, q3]) =
      some (o0 ++ repList n o1 ++ o2 ++ repList m o3) := by
  have s1 := tagStepN2_pair_eq T p0 q0 o0
    (repList n [p1, q1] ++ [p2, q2] ++ repList m [p3, q3]) h0
  have s2 := tagStepN2_repPair_eq T p1 q1 n o1
    ([p2, q2] ++ repList m [p3, q3] ++ o0) h1
  have s3 := tagStepN2_pair_eq T p2 q2 o2
    (repList m [p3, q3] ++ o0 ++ repList n o1) h2
  have s4 := tagStepN2_repPair_eq T p3 q3 m o3
    (o0 ++ repList n o1 ++ o2) h3
  simp only [List.append_assoc] at s1 s2 s3 s4 ⊢
  exact detStepN_trans (detStepN_trans (detStepN_trans s1 s2) s3) s4

/-- Halted `2`-counter configurations drain to `[]` in `compile2CMTo2Tag M`. -/
private theorem compile2CMTo2Tag_halts (M : Minsky2CM) (c : MinskyConfig 2)
    (hHalt : minskyStep M c = none) :
    TagHaltsFrom (compile2CMTo2Tag M) (encodeTagCfg M c) := by
  set T := compile2CMTo2Tag M
  set q := min c.pc M.prog.length
  have hq : q ≤ M.prog.length := Nat.min_le_right _ _
  have hblock : tagBlock M.prog.length q M.prog[q]? = List.replicate 27 [] := by
    by_cases hlt : c.pc < M.prog.length
    · have hqeq : q = c.pc := Nat.min_eq_left (Nat.le_of_lt hlt)
      rw [hqeq]
      unfold minskyStep at hHalt
      cases hins : M.prog[c.pc]? with
      | none => rfl
      | some ins =>
        rw [hins] at hHalt
        cases ins with
        | halt => rfl
        | inc _ _ => cases hHalt
        | decJump _ _ _ => dsimp only at hHalt; split_ifs at hHalt
    · have hqeq : q = M.prog.length := Nat.min_eq_right (Nat.le_of_not_lt hlt)
      rw [hqeq, List.getElem?_eq_none (Nat.le_refl _)]; rfl
  have hr : ∀ k < 27, tagRule T (tagSym q k) = [] := fun k hk => by
    rw [tagRule_compile2CMTo2Tag M q hq k hk, hblock, List.getElem?_replicate]
    simp [hk]
  have hdrain := tagStepN2_four_pass T
    (tagSym q 0) 0 (tagSym q 1) 0 (tagSym q 2) 0 (tagSym q 3) 0
    (2 ^ c.regs 0) (2 ^ c.regs 1) [] [] [] []
    (hr 0 (by decide)) (hr 1 (by decide)) (hr 2 (by decide)) (hr 3 (by decide))
  refine ⟨1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1, [], ?_, tagStep2_nil T⟩
  simp only [repList_nil, List.append_nil] at hdrain
  exact hdrain

/-- Helper for zero-branch odd-parity phase shift shared by `decJump 0` and `decJump 1`. -/
private theorem tagStepN2_zero_shift (T : TagSystem 2) (q : ℕ) (r : ℕ)
    (outE outF outW outw : List ℕ)
    (hU : tagRule T (tagSym q 4) = [tagSym q 10, tagSym q 11])
    (hu : tagRule T (tagSym q 5) = [tagSym q 12, tagSym q 13])
    (hy : tagRule T (tagSym q 7) = [tagSym q 18, tagSym q 19, 0])
    (hz : tagRule T (tagSym q 9) = [tagSym q 20, 0])
    (he : tagRule T (tagSym q 11) = outE)
    (hf : tagRule T (tagSym q 13) = outF)
    (hW : tagRule T (tagSym q 19) = outW)
    (hw : tagRule T (tagSym q 20) = outw) :
    tagStepN T ((1 + 1 + 1 + r) + (1 + 1 + 1) + (1 + (r + 1)))
      ([tagSym q 4, 0] ++ [tagSym q 5] ++ [tagSym q 6, tagSym q 7] ++
        repList (r + 1) [tagSym q 8, tagSym q 9]) =
      some (outE ++ outF ++ outW ++ repList (r + 1) outw) := by
  have hre : [tagSym q 4, 0] ++ [tagSym q 5] ++ [tagSym q 6, tagSym q 7] ++
      repList (r + 1) [tagSym q 8, tagSym q 9] =
      [tagSym q 4, 0] ++ [tagSym q 5, tagSym q 6] ++ [tagSym q 7, tagSym q 8] ++
        repList r [tagSym q 9, tagSym q 8] ++ [tagSym q 9] := by
    have hodd := cons_append_repPair_succ (tagSym q 7) (tagSym q 8) (tagSym q 9) r
    calc
      [tagSym q 4, 0] ++ [tagSym q 5] ++ [tagSym q 6, tagSym q 7] ++
          repList (r + 1) [tagSym q 8, tagSym q 9]
          = [tagSym q 4, 0] ++ [tagSym q 5, tagSym q 6] ++
              ([tagSym q 7] ++ repList (r + 1) [tagSym q 8, tagSym q 9]) := by
            simp
      _ = [tagSym q 4, 0] ++ [tagSym q 5, tagSym q 6] ++
            ([tagSym q 7, tagSym q 8] ++ repList r [tagSym q 9, tagSym q 8] ++ [tagSym q 9]) := by
          rw [hodd]
      _ = _ := by simp
  rw [hre]
  -- Pass 2a: 1 + 1 + 1 + r steps
  have p1 := tagStepN2_pair_eq T (tagSym q 4) 0 [tagSym q 10, tagSym q 11]
    ([tagSym q 5, tagSym q 6] ++ [tagSym q 7, tagSym q 8] ++
      repList r [tagSym q 9, tagSym q 8] ++ [tagSym q 9]) hU
  have p2 := tagStepN2_pair_eq T (tagSym q 5) (tagSym q 6) [tagSym q 12, tagSym q 13]
    ([tagSym q 7, tagSym q 8] ++ repList r [tagSym q 9, tagSym q 8] ++ [tagSym q 9] ++
      [tagSym q 10, tagSym q 11]) hu
  have p3 := tagStepN2_pair_eq T (tagSym q 7) (tagSym q 8) [tagSym q 18, tagSym q 19, 0]
    (repList r [tagSym q 9, tagSym q 8] ++ [tagSym q 9] ++
      [tagSym q 10, tagSym q 11] ++ [tagSym q 12, tagSym q 13]) hy
  have p4 := tagStepN2_repPair_eq T (tagSym q 9) (tagSym q 8) r [tagSym q 20, 0]
    ([tagSym q 9] ++ [tagSym q 10, tagSym q 11] ++ [tagSym q 12, tagSym q 13] ++
      [tagSym q 18, tagSym q 19, 0]) hz
  simp only [List.append_assoc] at p1 p2 p3 p4
  have p2a := detStepN_trans (detStepN_trans (detStepN_trans p1 p2) p3) p4
  -- Pass 2b: 3 alignment steps on [z, C], [e, c], [f, Pad]
  have a1 := tagStepN2_pair_eq T (tagSym q 9) (tagSym q 10) [tagSym q 20, 0]
    ([tagSym q 11, tagSym q 12] ++ [tagSym q 13, tagSym q 18] ++
      [tagSym q 19, 0] ++ repList r [tagSym q 20, 0]) hz
  have a2 := tagStepN2_pair_eq T (tagSym q 11) (tagSym q 12) outE
    ([tagSym q 13, tagSym q 18] ++ [tagSym q 19, 0] ++
      repList r [tagSym q 20, 0] ++ [tagSym q 20, 0]) he
  have a3 := tagStepN2_pair_eq T (tagSym q 13) (tagSym q 18) outF
    ([tagSym q 19, 0] ++ repList r [tagSym q 20, 0] ++ [tagSym q 20, 0] ++ outE) hf
  simp only [List.append_assoc] at a1 a2 a3
  have p2b_raw := detStepN_trans (detStepN_trans a1 a2) a3
  -- Rewrite intermediate word equality cleanly
  have hmid1 :
      ([tagSym q 9] ++ ([tagSym q 10, tagSym q 11] ++ ([tagSym q 12, tagSym q 13] ++
        ([tagSym q 18, tagSym q 19, 0] ++ repList r [tagSym q 20, 0])))) =
      ([tagSym q 9, tagSym q 10] ++ ([tagSym q 11, tagSym q 12] ++ ([tagSym q 13, tagSym q 18] ++
        ([tagSym q 19, 0] ++ repList r [tagSym q 20, 0])))) := by
    simp
  have hmid2 :
      ([tagSym q 19, 0] ++ (repList r [tagSym q 20, 0] ++ ([tagSym q 20, 0] ++ (outE ++ outF)))) =
      ([tagSym q 19, 0] ++ (repList (r + 1) [tagSym q 20, 0] ++ (outE ++ outF))) := by
    rw [← List.append_assoc (repList r [tagSym q 20, 0]), repList_succ_right]
  rw [hmid1] at p2a
  rw [hmid2] at p2b_raw
  -- Pass 3: 1 + (r + 1) steps on [W, 0] and repList (r + 1) [w, 0]
  have b1 := tagStepN2_pair_eq T (tagSym q 19) 0 outW
    (repList (r + 1) [tagSym q 20, 0] ++ outE ++ outF) hW
  have b2 := tagStepN2_repPair_eq T (tagSym q 20) 0 (r + 1) outw
    (outE ++ outF ++ outW) hw
  simp only [List.append_assoc] at b1 b2 ⊢
  exact detStepN_trans (detStepN_trans p2a p2b_raw) (detStepN_trans b1 b2)

/-- Single-step lockstep simulation of `minskyStep M` by `compile2CMTo2Tag M`. -/
private theorem compile2CMTo2Tag_step (M : Minsky2CM) (c c' : MinskyConfig 2)
    (hstep : minskyStep M c = some c') :
    ∃ t > 0, tagStepN (compile2CMTo2Tag M) t (encodeTagCfg M c) = some (encodeTagCfg M c') := by
  set T := compile2CMTo2Tag M
  unfold minskyStep at hstep
  cases hins : M.prog[c.pc]? with
  | none => rw [hins] at hstep; cases hstep
  | some ins =>
    rw [hins] at hstep
    have hlt : c.pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins; cases hins
    have hqle : c.pc ≤ M.prog.length := Nat.le_of_lt hlt
    have hmin : min c.pc M.prog.length = c.pc := Nat.min_eq_left hqle
    have hrule : ∀ k < 27, tagRule T (tagSym c.pc k) =
        ((tagBlock M.prog.length c.pc (some ins))[k]?).getD [] := fun k hk => by
      rw [tagRule_compile2CMTo2Tag M c.pc hqle k hk, hins]
    cases ins with
    | halt => cases hstep
    | inc r next =>
      cases hstep
      set t := min next M.prog.length
      fin_cases r
      · -- inc 0 next
        refine ⟨1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1,
          by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
        have hp := tagStepN2_four_pass T
          (tagSym c.pc 0) 0 (tagSym c.pc 1) 0 (tagSym c.pc 2) 0 (tagSym c.pc 3) 0
          (2 ^ c.regs 0) (2 ^ c.regs 1)
          [tagSym t 0, 0] ([tagSym t 1, 0] ++ [tagSym t 1, 0]) [tagSym t 2, 0] [tagSym t 3, 0]
          (by rw [hrule 0 (by decide)]; rfl) (by rw [hrule 1 (by decide)]; rfl)
          (by rw [hrule 2 (by decide)]; rfl) (by rw [hrule 3 (by decide)]; rfl)
        have hpow : repList (2 ^ c.regs 0) ([tagSym t 1, 0] ++ [tagSym t 1, 0]) =
            repList (2 ^ (c.regs 0 + 1)) [tagSym t 1, 0] := by
          rw [repList_double, pow_succ']
        rw [hpow] at hp
        unfold encodeTagCfg
        simp only [hmin, Function.update, Fin.zero_eta, ↓reduceDIte]
        exact hp
      · -- inc 1 next
        refine ⟨1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1,
          by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
        have hp := tagStepN2_four_pass T
          (tagSym c.pc 0) 0 (tagSym c.pc 1) 0 (tagSym c.pc 2) 0 (tagSym c.pc 3) 0
          (2 ^ c.regs 0) (2 ^ c.regs 1)
          [tagSym t 0, 0] [tagSym t 1, 0] [tagSym t 2, 0] ([tagSym t 3, 0] ++ [tagSym t 3, 0])
          (by rw [hrule 0 (by decide)]; rfl) (by rw [hrule 1 (by decide)]; rfl)
          (by rw [hrule 2 (by decide)]; rfl) (by rw [hrule 3 (by decide)]; rfl)
        have hpow : repList (2 ^ c.regs 1) ([tagSym t 3, 0] ++ [tagSym t 3, 0]) =
            repList (2 ^ (c.regs 1 + 1)) [tagSym t 3, 0] := by
          rw [repList_double, pow_succ']
        rw [hpow] at hp
        unfold encodeTagCfg
        simp only [hmin, Function.update, Fin.mk_one, ↓reduceDIte]
        exact hp
    | decJump r nz ns =>
      set tz := min nz M.prog.length
      set ts := min ns M.prog.length
      fin_cases r
      · -- decJump 0 nz ns
        have hp1 := tagStepN2_four_pass T
          (tagSym c.pc 0) 0 (tagSym c.pc 1) 0 (tagSym c.pc 2) 0 (tagSym c.pc 3) 0
          (2 ^ c.regs 0) (2 ^ c.regs 1)
          [tagSym c.pc 4, 0] [tagSym c.pc 5] [tagSym c.pc 6, tagSym c.pc 7]
          [tagSym c.pc 8, tagSym c.pc 9]
          (by rw [hrule 0 (by decide)]; rfl) (by rw [hrule 1 (by decide)]; rfl)
          (by rw [hrule 2 (by decide)]; rfl) (by rw [hrule 3 (by decide)]; rfl)
        by_cases hz0 : c.regs 0 = 0
        · simp only [Fin.zero_eta, hz0, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hmpos : 0 < 2 ^ c.regs 1 := Nat.two_pow_pos _
          obtain ⟨r1, hr1⟩ : ∃ r1, 2 ^ c.regs 1 = r1 + 1 := ⟨2 ^ c.regs 1 - 1, by omega⟩
          have hpz := tagStepN2_zero_shift T c.pc r1
            [tagSym tz 0, 0] [tagSym tz 1, 0] [tagSym tz 2, 0] [tagSym tz 3, 0]
            (by rw [hrule 4 (by decide)]; rfl) (by rw [hrule 5 (by decide)]; rfl)
            (by rw [hrule 7 (by decide)]; rfl) (by rw [hrule 9 (by decide)]; rfl)
            (by rw [hrule 11 (by decide)]; rfl) (by rw [hrule 13 (by decide)]; rfl)
            (by rw [hrule 19 (by decide)]; rfl) (by rw [hrule 20 (by decide)]; rfl)
          refine ⟨(1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1) +
            ((1 + 1 + 1 + r1) + (1 + 1 + 1) + (1 + (r1 + 1))),
            by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
          rw [hz0, pow_zero, repList_one, hr1] at hp1
          have hcomb := detStepN_trans hp1 hpz
          unfold encodeTagCfg
          simp only [hmin, hz0, pow_zero, repList_one, hr1]
          exact hcomb
        · simp only [Fin.zero_eta, hz0, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨k, hk⟩ : ∃ k, c.regs 0 = k + 1 := ⟨c.regs 0 - 1, by omega⟩
          have hp2 := tagStepN2_four_pass T
            (tagSym c.pc 4) 0 (tagSym c.pc 5) (tagSym c.pc 5)
            (tagSym c.pc 6) (tagSym c.pc 7) (tagSym c.pc 8) (tagSym c.pc 9)
            (2 ^ k) (2 ^ c.regs 1)
            [tagSym c.pc 10, tagSym c.pc 11] [tagSym c.pc 12, tagSym c.pc 13]
            [tagSym c.pc 14, tagSym c.pc 15] [tagSym c.pc 16, tagSym c.pc 17]
            (by rw [hrule 4 (by decide)]; rfl) (by rw [hrule 5 (by decide)]; rfl)
            (by rw [hrule 6 (by decide)]; rfl) (by rw [hrule 8 (by decide)]; rfl)
          have hp3 := tagStepN2_four_pass T
            (tagSym c.pc 10) (tagSym c.pc 11) (tagSym c.pc 12) (tagSym c.pc 13)
            (tagSym c.pc 14) (tagSym c.pc 15) (tagSym c.pc 16) (tagSym c.pc 17)
            (2 ^ k) (2 ^ c.regs 1)
            [tagSym ts 0, 0] [tagSym ts 1, 0] [tagSym ts 2, 0] [tagSym ts 3, 0]
            (by rw [hrule 10 (by decide)]; rfl) (by rw [hrule 12 (by decide)]; rfl)
            (by rw [hrule 14 (by decide)]; rfl) (by rw [hrule 16 (by decide)]; rfl)
          have hpair : repList (2 ^ (k + 1)) [tagSym c.pc 5] =
              repList (2 ^ k) [tagSym c.pc 5, tagSym c.pc 5] := by
            rw [pow_succ', repList_pair_same]
          refine ⟨(1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1) +
            (1 + 2 ^ k + 1 + 2 ^ c.regs 1) + (1 + 2 ^ k + 1 + 2 ^ c.regs 1),
            by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
          have hp1' : tagStepN T (1 + 2 ^ c.regs 0 + 1 + 2 ^ c.regs 1)
              ([tagSym c.pc 0, 0] ++ repList (2 ^ c.regs 0) [tagSym c.pc 1, 0] ++
                [tagSym c.pc 2, 0] ++ repList (2 ^ c.regs 1) [tagSym c.pc 3, 0]) =
              some ([tagSym c.pc 4, 0] ++ repList (2 ^ k) [tagSym c.pc 5, tagSym c.pc 5] ++
                [tagSym c.pc 6, tagSym c.pc 7] ++
                repList (2 ^ c.regs 1) [tagSym c.pc 8, tagSym c.pc 9]) := by
            simpa [hk, hpair] using hp1
          have h123 := detStepN_trans (detStepN_trans hp1' hp2) hp3
          unfold encodeTagCfg
          simp only [hmin, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hk, Nat.add_sub_cancel]
          simpa [hk] using h123
      · -- decJump 1 nz ns
        have hp0_a := tagStepN2_pair_eq T (tagSym c.pc 0) 0 [tagSym c.pc 21, 0]
          (repList (2 ^ c.regs 0) [tagSym c.pc 1, 0] ++ [tagSym c.pc 2, 0] ++
            repList (2 ^ c.regs 1) [tagSym c.pc 3, 0])
          (by rw [hrule 0 (by decide)]; rfl)
        have hp0_b := tagStepN2_repPair_eq T (tagSym c.pc 1) 0 (2 ^ c.regs 0) [tagSym c.pc 22, 0]
          ([tagSym c.pc 2, 0] ++ repList (2 ^ c.regs 1) [tagSym c.pc 3, 0] ++ [tagSym c.pc 21, 0])
          (by rw [hrule 1 (by decide)]; rfl)
        simp only [List.append_assoc] at hp0_a hp0_b
        have hp0 := detStepN_trans hp0_a hp0_b
        have hp1 := tagStepN2_four_pass T
          (tagSym c.pc 2) 0 (tagSym c.pc 3) 0 (tagSym c.pc 21) 0 (tagSym c.pc 22) 0
          (2 ^ c.regs 1) (2 ^ c.regs 0)
          [tagSym c.pc 4, 0] [tagSym c.pc 5] [tagSym c.pc 6, tagSym c.pc 7]
          [tagSym c.pc 8, tagSym c.pc 9]
          (by rw [hrule 2 (by decide)]; rfl) (by rw [hrule 3 (by decide)]; rfl)
          (by rw [hrule 21 (by decide)]; rfl) (by rw [hrule 22 (by decide)]; rfl)
        have hp01 := detStepN_trans hp0 (by simp only [List.append_assoc] at hp1 ⊢; exact hp1)
        by_cases hz1 : c.regs 1 = 0
        · simp only [Fin.mk_one, hz1, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hnpos : 0 < 2 ^ c.regs 0 := Nat.two_pow_pos _
          obtain ⟨r0, hr0⟩ : ∃ r0, 2 ^ c.regs 0 = r0 + 1 := ⟨2 ^ c.regs 0 - 1, by omega⟩
          have hpz := tagStepN2_zero_shift T c.pc r0
            [tagSym c.pc 23, 0] [tagSym c.pc 24, 0] [tagSym tz 0, 0] [tagSym tz 1, 0]
            (by rw [hrule 4 (by decide)]; rfl) (by rw [hrule 5 (by decide)]; rfl)
            (by rw [hrule 7 (by decide)]; rfl) (by rw [hrule 9 (by decide)]; rfl)
            (by rw [hrule 11 (by decide)]; rfl) (by rw [hrule 13 (by decide)]; rfl)
            (by rw [hrule 19 (by decide)]; rfl) (by rw [hrule 20 (by decide)]; rfl)
          have hrot1 := tagStepN2_pair_eq T (tagSym c.pc 23) 0 [tagSym tz 2, 0]
            ([tagSym c.pc 24, 0] ++ [tagSym tz 0, 0] ++ repList (r0 + 1) [tagSym tz 1, 0])
            (by rw [hrule 23 (by decide)]; rfl)
          have hrot2 := tagStepN2_pair_eq T (tagSym c.pc 24) 0 [tagSym tz 3, 0]
            ([tagSym tz 0, 0] ++ repList (r0 + 1) [tagSym tz 1, 0] ++ [tagSym tz 2, 0])
            (by rw [hrule 24 (by decide)]; rfl)
          simp only [List.append_assoc] at hrot1 hrot2 hpz
          have hrot := detStepN_trans hrot1 hrot2
          refine ⟨(1 + 2 ^ c.regs 0) + (1 + 2 ^ c.regs 1 + 1 + 2 ^ c.regs 0) +
            ((1 + 1 + 1 + r0) + (1 + 1 + 1) + (1 + (r0 + 1))) + (1 + 1),
            by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
          rw [hz1, pow_zero, repList_one, hr0] at hp01
          have hcomb := detStepN_trans (detStepN_trans hp01 hpz) hrot
          unfold encodeTagCfg
          simp only [hmin, hz1, pow_zero, repList_one, hr0, List.append_assoc]
          exact hcomb
        · simp only [Fin.mk_one, hz1, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨k, hk⟩ : ∃ k, c.regs 1 = k + 1 := ⟨c.regs 1 - 1, by omega⟩
          have hp2 := tagStepN2_four_pass T
            (tagSym c.pc 4) 0 (tagSym c.pc 5) (tagSym c.pc 5)
            (tagSym c.pc 6) (tagSym c.pc 7) (tagSym c.pc 8) (tagSym c.pc 9)
            (2 ^ k) (2 ^ c.regs 0)
            [tagSym c.pc 10, tagSym c.pc 11] [tagSym c.pc 12, tagSym c.pc 13]
            [tagSym c.pc 14, tagSym c.pc 15] [tagSym c.pc 16, tagSym c.pc 17]
            (by rw [hrule 4 (by decide)]; rfl) (by rw [hrule 5 (by decide)]; rfl)
            (by rw [hrule 6 (by decide)]; rfl) (by rw [hrule 8 (by decide)]; rfl)
          have hp3 := tagStepN2_four_pass T
            (tagSym c.pc 10) (tagSym c.pc 11) (tagSym c.pc 12) (tagSym c.pc 13)
            (tagSym c.pc 14) (tagSym c.pc 15) (tagSym c.pc 16) (tagSym c.pc 17)
            (2 ^ k) (2 ^ c.regs 0)
            [tagSym c.pc 25, 0] [tagSym c.pc 26, 0] [tagSym ts 0, 0] [tagSym ts 1, 0]
            (by rw [hrule 10 (by decide)]; rfl) (by rw [hrule 12 (by decide)]; rfl)
            (by rw [hrule 14 (by decide)]; rfl) (by rw [hrule 16 (by decide)]; rfl)
          have hrot1 := tagStepN2_pair_eq T (tagSym c.pc 25) 0 [tagSym ts 2, 0]
            (repList (2 ^ k) [tagSym c.pc 26, 0] ++ [tagSym ts 0, 0] ++
              repList (2 ^ c.regs 0) [tagSym ts 1, 0])
            (by rw [hrule 25 (by decide)]; rfl)
          have hrot2 := tagStepN2_repPair_eq T (tagSym c.pc 26) 0 (2 ^ k) [tagSym ts 3, 0]
            ([tagSym ts 0, 0] ++ repList (2 ^ c.regs 0) [tagSym ts 1, 0] ++ [tagSym ts 2, 0])
            (by rw [hrule 26 (by decide)]; rfl)
          simp only [List.append_assoc] at hp2 hp3 hrot1 hrot2
          have hrot := detStepN_trans hrot1 hrot2
          have hpair : repList (2 ^ (k + 1)) [tagSym c.pc 5] =
              repList (2 ^ k) [tagSym c.pc 5, tagSym c.pc 5] := by
            rw [pow_succ', repList_pair_same]
          refine ⟨(1 + 2 ^ c.regs 0) + (1 + 2 ^ c.regs 1 + 1 + 2 ^ c.regs 0) +
            (1 + 2 ^ k + 1 + 2 ^ c.regs 0) + (1 + 2 ^ k + 1 + 2 ^ c.regs 0) +
            (1 + 2 ^ k),
            by repeat (first | exact Nat.one_pos | apply Nat.add_pos_left), ?_⟩
          have hp01' : tagStepN T ((1 + 2 ^ c.regs 0) + (1 + 2 ^ c.regs 1 + 1 + 2 ^ c.regs 0))
              ([tagSym c.pc 0, 0] ++ (repList (2 ^ c.regs 0) [tagSym c.pc 1, 0] ++
                ([tagSym c.pc 2, 0] ++ repList (2 ^ c.regs 1) [tagSym c.pc 3, 0]))) =
              some ([tagSym c.pc 4, 0] ++ (repList (2 ^ k) [tagSym c.pc 5, tagSym c.pc 5] ++
                ([tagSym c.pc 6, tagSym c.pc 7] ++
                repList (2 ^ c.regs 0) [tagSym c.pc 8, tagSym c.pc 9]))) := by
            simpa [hk, hpair] using hp01
          have hcomb := detStepN_trans (detStepN_trans (detStepN_trans hp01' hp2) hp3) hrot
          unfold encodeTagCfg
          simp only [hmin, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hk, Nat.add_sub_cancel,
            List.append_assoc]
          simpa [hk] using hcomb

/-- **Minsky (1961) / Cocke–Minsky (1964) `2`-Counter → `2`-Tag Simulation Theorem:**
Every `2`-counter Minsky machine `M` halts from configuration `c` if and only if the
compiled `2`-Tag system `compile2CMTo2Tag M` halts from `encodeTagCfg M c`. -/
theorem minsky2CM_to_2tag_simulation (M : Minsky2CM) (c : MinskyConfig 2) :
    MinskyHaltsFrom M c ↔ TagHaltsFrom (compile2CMTo2Tag M) (encodeTagCfg M c) :=
  det_lockstep_halts_iff (minskyStep M) (tagStep (compile2CMTo2Tag M)) (encodeTagCfg M)
    (compile2CMTo2Tag_halts M) (compile2CMTo2Tag_step M) c

/-! ## Section 3: Universal `2`-Tag System and Post `2`-Tag Halting Undecidability -/

/-- Canonical equivalence identifying `TagSystem d` with its production table `List (List ℕ)`. -/
def tagSystemEquiv (d : ℕ) : TagSystem d ≃ List (List ℕ) where
  toFun T := T.prod
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance on `TagSystem d` transported from `List (List ℕ)`. -/
instance instPrimcodableTagSystem (d : ℕ) : Primcodable (TagSystem d) :=
  Primcodable.ofEquiv (List (List ℕ)) (tagSystemEquiv d)

/-- `tagRule` is primitive recursive in `(T, a)` for `TagSystem 2`. -/
theorem primrec_tagRule2 :
    Primrec (fun p : TagSystem 2 × ℕ => tagRule p.1 p.2) := by
  have hprod : Primrec (fun T : TagSystem 2 => T.prod) :=
    Primrec.of_equiv (α := List (List ℕ)) (e := tagSystemEquiv 2)
  have hget : Primrec (fun p : TagSystem 2 × ℕ => p.1.prod[p.2]?) :=
    Primrec.list_getElem?.comp (hprod.comp Primrec.fst) Primrec.snd
  have hsome : Primrec₂ (fun (_ : TagSystem 2 × ℕ) (l : List ℕ) => l) := Primrec.snd
  have hraw := Primrec.option_casesOn hget (Primrec.const ([] : List ℕ)) hsome
  refine hraw.of_eq fun p => ?_
  unfold tagRule
  cases p.1.prod[p.2]? <;> rfl

/-- Single `2`-Tag step `tagStep` is primitive recursive in `(T, w)`. -/
theorem primrec_tagStep2 :
    Primrec (fun p : TagSystem 2 × List ℕ => tagStep p.1 p.2) := by
  have htail1 : Primrec (fun w : List ℕ => w.tail) := by
    have hcons : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) => p.2) :=
      Primrec.snd.comp Primrec.snd
    have hcases := Primrec.list_casesOn Primrec.id (Primrec.const ([] : List ℕ)) hcons
    refine hcases.of_eq fun w => by cases w <;> rfl
  have hhead : Primrec (fun w : List ℕ => w.head?) := by
    have hcons : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) => some p.1) :=
      Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)
    have hcases := Primrec.list_casesOn Primrec.id (Primrec.const (none : Option ℕ)) hcons
    refine hcases.of_eq fun w => by cases w <;> rfl
  have hstep : Primrec (fun p : TagSystem 2 × List ℕ =>
      if p.2.length < 2 then (none : Option (List ℕ))
      else (p.2.head?).map fun a => p.2.tail.tail ++ tagRule p.1 a) := by
    refine Primrec.ite
      (PrimrecRel.comp Primrec.nat_lt (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
      (Primrec.const none)
      (Primrec.option_map (hhead.comp Primrec.snd)
        (Primrec.list_append.comp
          (htail1.comp (htail1.comp (Primrec.snd.comp Primrec.fst)))
          (primrec_tagRule2.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))))
  refine hstep.of_eq fun ⟨T, w⟩ => ?_
  unfold tagStep
  match w with
  | [] => simp
  | [a] => simp
  | a :: b :: rest => simp

/-- Iterated `t`-step `2`-Tag transition `tagStepN` is primitive recursive in `((T, w), t)`. -/
theorem primrec_tagStepN2 :
    Primrec (fun p : (TagSystem 2 × List ℕ) × ℕ => tagStepN p.1.1 p.2 p.1.2) := by
  have hstep : Primrec₂ (fun (a : TagSystem 2 × List ℕ) (ih : ℕ × Option (List ℕ)) =>
      ih.2.bind (fun w => tagStep a.1 w)) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (primrec_tagStep2.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.option_some.comp Primrec.snd) hstep
  refine Primrec.of_eq hrec fun p => ?_
  rcases p with ⟨⟨T, w⟩, t⟩
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    have hright : ∀ n (u : List ℕ),
        detStepN (tagStep T) (n + 1) u = (detStepN (tagStep T) n u).bind (tagStep T) := by
      intro n u; rw [detStepN_add]; simp [detStepN_one]
    have hih := ih w
    dsimp only at hih
    change (@Nat.rec (fun _ => Option (List ℕ)) (some w)
      (fun _ o => o.bind (tagStep T)) t).bind (tagStep T) = _
    rw [hih]; exact (hright t w).symm

/-- `repList n l` is primitive recursive in `n` for any fixed list `l : List ℕ`. -/
theorem primrec_repList_fixed (l : List ℕ) :
    Primrec (fun n : ℕ => repList n l) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : List ℕ) => l ++ acc) :=
    Primrec.list_append.comp (Primrec.const l) Primrec.snd
  refine (Primrec.nat_rec₁ ([] : List ℕ) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simpa [repList] using congrArg (l ++ ·) ih

/-- The general Post `2`-Tag halting problem: pairs `(T, w)` such that `T` halts from `w`. -/
def TwoTagHalting : Set (TagSystem 2 × List ℕ) :=
  { p | TagHaltsFrom p.1 p.2 }

/-- Bounded halting checker returning `some w_end` iff `T` halts from `w` at exact step `t`. -/
def tag2HaltAt (T : TagSystem 2) (w : List ℕ) (t : ℕ) : Option (List ℕ) :=
  (tagStepN T t w).bind fun w' =>
    match tagStep T w' with
    | none => some w'
    | some _ => none

/-- `TwoTagHalting` is recursively enumerable (`REPred`). -/
theorem twoTagHalting_re : REPred TwoTagHalting := by
  have hhalt : Primrec₂ (fun (p : TagSystem 2 × List ℕ) (t : ℕ) => tag2HaltAt p.1 p.2 t) := by
    have hnone : Primrec (fun q : (TagSystem 2 × List ℕ) × List ℕ => some q.2) :=
      Primrec.option_some.comp Primrec.snd
    have hsome : Primrec₂ (fun (_ : (TagSystem 2 × List ℕ) × List ℕ) (_ : List ℕ) =>
        (none : Option (List ℕ))) := Primrec.const none
    have hchk := Primrec.option_casesOn
      (primrec_tagStep2.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      hnone hsome
    have hchk2 : Primrec₂ (fun (q : (TagSystem 2 × List ℕ) × ℕ) (w' : List ℕ) =>
        match tagStep q.1.1 w' with
        | none => some w'
        | some _ => none) := by
      refine (hchk.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).of_eq fun p => ?_
      rcases p with ⟨⟨⟨T, w⟩, t⟩, w'⟩
      dsimp only
      cases tagStep T w' <;> rfl
    have hraw := Primrec.option_bind primrec_tagStepN2 hchk2
    refine hraw.of_eq fun ⟨⟨T, w⟩, t⟩ => rfl
  have hf : Partrec (fun p : TagSystem 2 × List ℕ => Nat.rfindOpt (fun t => tag2HaltAt p.1 p.2 t)) :=
    Partrec.rfindOpt hhalt.to_comp
  refine (REPred.of_eq hf.dom_re fun p => ?_)
  change (Nat.rfindOpt fun t => tag2HaltAt p.1 p.2 t).Dom ↔ TagHaltsFrom p.1 p.2
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨t, w', hw'⟩
    unfold tag2HaltAt at hw'
    cases hrun : tagStepN p.1 t p.2 with
    | none => rw [hrun] at hw'; cases hw'
    | some w'' =>
      rw [hrun, Option.bind_some] at hw'
      cases hst : tagStep p.1 w'' with
      | none =>
        rw [hst] at hw'
        exact ⟨t, w'', hrun, hst⟩
      | some _ => rw [hst] at hw'; cases hw'
  · rintro ⟨t, w_end, hrun, hnone⟩
    exact ⟨t, w_end, by simp [tag2HaltAt, hrun, hnone]⟩

/-- `n ↦ 2 ^ n` is primitive recursive. -/
private theorem primrec_two_pow_tag : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]

/-- **Existence of a Universal `2`-Tag System (`exists_universal_two_tag`):**
There exists a single fixed `2`-Tag system `T_U` and a primitive recursive word-encoding
map `enc : Nat.Partrec.Code → List ℕ` such that `T_U` halts on `enc c` iff `Code` program
`c` halts on input `0`. -/
theorem exists_universal_two_tag :
    ∃ (T_U : TagSystem 2) (enc : Nat.Partrec.Code → List ℕ),
      Primrec enc ∧ ∀ c : Nat.Partrec.Code, TagHaltsFrom T_U (enc c) ↔ (c.eval 0).Dom := by
  obtain ⟨U, hU⟩ := exists_universal_two_counter
  refine ⟨compile2CMTo2Tag U, fun c => encodeTagCfg U (mkCfg2 0 (2 ^ encode c) 0), ?_, ?_⟩
  · have hpow2 : Primrec (fun c : Nat.Partrec.Code => 2 ^ (2 ^ encode c)) :=
      primrec_two_pow_tag.comp (primrec_two_pow_tag.comp Primrec.encode)
    have hrep : Primrec (fun c : Nat.Partrec.Code => repList (2 ^ (2 ^ encode c)) [tagSym 0 1, 0]) :=
      (primrec_repList_fixed [tagSym 0 1, 0]).comp hpow2
    have hraw : Primrec (fun c : Nat.Partrec.Code =>
        ([tagSym 0 0, 0] ++ repList (2 ^ (2 ^ encode c)) [tagSym 0 1, 0]) ++
          ([tagSym 0 2, 0] ++ [tagSym 0 3, 0])) :=
      Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [tagSym 0 0, 0]) hrep)
        (Primrec.const ([tagSym 0 2, 0] ++ [tagSym 0 3, 0]))
    refine hraw.of_eq fun c => ?_
    simp [encodeTagCfg, mkCfg2, List.append_assoc]
  · intro c
    rw [← minsky2CM_to_2tag_simulation U (mkCfg2 0 (2 ^ encode c) 0), hU c]

/-- **Fixed Universal `2`-Tag System Undecidability:**
There exists a single fixed `2`-Tag system `T_U` whose halting predicate on initial words
is undecidable (`¬ ComputablePred (fun w => TagHaltsFrom T_U w)`). -/
theorem universal_two_tag_undecidable :
    ∃ T_U : TagSystem 2, ¬ ComputablePred (fun w : List ℕ => TagHaltsFrom T_U w) := by
  obtain ⟨T_U, enc, henc, hspec⟩ := exists_universal_two_tag
  refine ⟨T_U, fun hcomp => ?_⟩
  obtain ⟨d, hd⟩ := hcomp
  have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp henc.to_comp).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    exact hspec c
  exact ComputablePred.halting_problem 0 hhalt

/-- **Minsky (1961) Post `2`-Tag Undecidability Theorem (`minsky61_post_two_tag_undecidable`):**
The Post `2`-Tag halting problem `TwoTagHalting` is recursively enumerable (`REPred`),
its complement is not recursively enumerable (`¬ REPred TwoTagHaltingᶜ`), and it is
undecidable (`¬ ComputablePred TwoTagHalting`). -/
theorem minsky61_post_two_tag_undecidable :
    REPred TwoTagHalting ∧ ¬ REPred TwoTagHaltingᶜ ∧ ¬ ComputablePred TwoTagHalting := by
  have hnotcomp : ¬ ComputablePred TwoTagHalting := by
    intro hcomp
    obtain ⟨T_U, hU⟩ := universal_two_tag_undecidable
    obtain ⟨d, hd⟩ := hcomp
    apply hU
    classical
    refine ⟨inferInstance, (hd.comp ((Computable.const T_U).pair Computable.id)).of_eq fun w => ?_⟩
    simp only [decide_eq_decide]; rfl
  have hnotcore : ¬ REPred TwoTagHaltingᶜ := fun hcore =>
    hnotcomp (ComputablePred.computable_iff_re_compl_re'.mpr ⟨twoTagHalting_re, hcore⟩)
  exact ⟨twoTagHalting_re, hnotcore, hnotcomp⟩

/-! ## Section 4: Sharpness Contrasts (`1`-Tag and `1`-Counter Decidability) -/

/-! ### 4A. Deletion-Number-`1` Tag Systems Over Any Finite Alphabet Are Decidable -/

/-- A Post `d`-Tag system over an arbitrary alphabet `α` with production function `rule`. -/
structure PolyTagSystem (α : Type*) (d : ℕ) where
  -- Production rule mapping each alphabet symbol to its appended word.
  rule : α → List α

/-- Single deterministic step of a `PolyTagSystem α d`. -/
def polyTagStep {α : Type*} {d : ℕ} (T : PolyTagSystem α d) (w : List α) : Option (List α) :=
  if w.length < d then none
  else
    match w with
    | [] => none
    | a :: _ => some (w.drop d ++ T.rule a)

/-- Iterated `t`-step transition of a `PolyTagSystem α d`. -/
abbrev polyTagStepN {α : Type*} {d : ℕ} (T : PolyTagSystem α d) (t : ℕ) (w : List α) :
    Option (List α) :=
  detStepN (polyTagStep T) t w

/-- Halting predicate for `PolyTagSystem α d`. -/
abbrev PolyTagHaltsFrom {α : Type*} {d : ℕ} (T : PolyTagSystem α d) (w : List α) : Prop :=
  DetHaltsFrom (polyTagStep T) w

/-- Single step of a `1`-Tag system on a nonempty word `a :: rest`. -/
theorem polyTagStep1_cons {α : Type*} (T : PolyTagSystem α 1) (a : α) (rest : List α) :
    polyTagStep T (a :: rest) = some (rest ++ T.rule a) := by
  simp [polyTagStep]

/-- A `1`-Tag system halts if and only if the word is empty (`[]`). -/
theorem polyTagStep1_eq_none_iff {α : Type*} (T : PolyTagSystem α 1) (w : List α) :
    polyTagStep T w = none ↔ w = [] := by
  cases w with
  | nil => simp [polyTagStep]
  | cons a rest => simp [polyTagStep]

/-- One monotone iteration of the erasing-symbol closure for a `1`-Tag system over a finite
alphabet `α`: symbols whose entire production lies inside `S`. -/
def eraseStep {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) (S : Finset α) : Finset α :=
  Finset.univ.filter fun a => ∀ b ∈ T.rule a, b ∈ S

/-- `k`-fold iteration of `eraseStep` starting from `∅`. -/
def eraseIter {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => eraseStep T (eraseIter T k)

/-- `eraseStep` is monotone with respect to `Finset` inclusion. -/
theorem eraseStep_mono {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    eraseStep T S₁ ⊆ eraseStep T S₂ := by
  intro a ha
  simp only [eraseStep, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact fun b hb => h (ha b hb)

/-- `eraseIter T k ⊆ eraseIter T (k + 1)` for all `k`. -/
theorem eraseIter_mono_succ {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) (k : ℕ) :
    eraseIter T k ⊆ eraseIter T (k + 1) := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact eraseStep_mono T ih

/-- Once `eraseIter` stabilizes at step `k`, it remains constant at `k + m`. -/
private theorem eraseIter_stable {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) {k : ℕ} (h : eraseIter T (k + 1) = eraseIter T k) :
    ∀ m, eraseIter T (k + m) = eraseIter T k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change eraseStep T (eraseIter T (k + m)) = eraseIter T k
    rw [ih]; exact h

/-- `eraseIter` reaches its fixed point by `Fintype.card α` iterations. -/
theorem eraseIter_fixpoint {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) :
    eraseIter T (Fintype.card α + 1) = eraseIter T (Fintype.card α) := by
  by_contra hne
  have hstrict : ∀ j ≤ Fintype.card α, (eraseIter T j).card < (eraseIter T (j + 1)).card := by
    intro j hj
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨eraseIter_mono_succ T j, fun heq => hne ?_⟩
    have hstab := eraseIter_stable T heq.symm
    have h1 := hstab (Fintype.card α - j)
    have h2 := hstab (Fintype.card α + 1 - j)
    rw [Nat.add_sub_cancel' hj] at h1
    rw [Nat.add_sub_cancel' (Nat.le_succ_of_le hj)] at h2
    rw [h2, h1]
  have hcard : ∀ j ≤ Fintype.card α + 1, j ≤ (eraseIter T j).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt := hstrict j (Nat.le_of_succ_le_succ hj)
      have hle := ih (Nat.le_of_succ_le hj)
      omega
  have hbig := hcard (Fintype.card α + 1) (Nat.le_refl _)
  have hmax : (eraseIter T (Fintype.card α + 1)).card ≤ Fintype.card α :=
    Finset.card_le_univ _
  omega

/-- Running a `1`-Tag system for `u.length` steps on `u ++ tail` replaces `u` by `u.flatMap T.rule`. -/
private theorem polyTagStepN1_drain_prefix {α : Type*} (T : PolyTagSystem α 1)
    (u tail : List α) :
    polyTagStepN T u.length (u ++ tail) = some (tail ++ u.flatMap T.rule) := by
  induction u generalizing tail with
  | nil => simp [polyTagStepN, detStepN_zero]
  | cons a rest ih =>
    simp only [List.length_cons, List.cons_append, List.flatMap_cons]
    unfold polyTagStepN at ih ⊢
    rw [detStepN_succ, polyTagStep1_cons, Option.bind_some, List.append_assoc]
    rw [ih (tail ++ T.rule a)]
    simp [List.append_assoc]

/-- **Sharpness Contrast 1 (`1`-Tag Exact Characterization):**
A `1`-Tag system `T` over a finite alphabet `α` halts from word `w` if and only if every
symbol occurring in `w` belongs to the computable fixed-point erasing set
`eraseIter T (Fintype.card α)`. -/
theorem oneTag_halts_iff_erasing {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) (w : List α) :
    PolyTagHaltsFrom T w ↔ ∀ a ∈ w, a ∈ eraseIter T (Fintype.card α) := by
  constructor
  · rintro ⟨t, w_end, hrun, hnone⟩
    rw [polyTagStep1_eq_none_iff] at hnone
    subst hnone
    induction t generalizing w with
    | zero =>
      simp only [detStepN_zero, Option.some.injEq] at hrun
      subst hrun
      intro a ha; cases ha
    | succ t ih =>
      cases w with
      | nil => intro a ha; cases ha
      | cons a rest =>
        rw [detStepN_succ, polyTagStep1_cons, Option.bind_some] at hrun
        have hall := ih (rest ++ T.rule a) hrun
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [← eraseIter_fixpoint T]
          simp only [eraseIter, eraseStep, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun b hb => hall b (List.mem_append_right _ hb)
        · exact hall x (List.mem_append_left _ hrest)
  · suffices ∀ k (u : List α), (∀ a ∈ u, a ∈ eraseIter T k) → PolyTagHaltsFrom T u from
      this (Fintype.card α) w
    intro k
    induction k with
    | zero =>
      intro u hu
      cases u with
      | nil => exact ⟨0, [], rfl, (polyTagStep1_eq_none_iff T []).mpr rfl⟩
      | cons a _ => exact absurd (hu a List.mem_cons_self) (Finset.notMem_empty a)
    | succ k ih =>
      intro u hu
      have hdrain : polyTagStepN T u.length u = some (u.flatMap T.rule) := by
        simpa using polyTagStepN1_drain_prefix T u []
      have hmem : ∀ b ∈ u.flatMap T.rule, b ∈ eraseIter T k := by
        intro b hb
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨a, ha, hba⟩
        have hstep := hu a ha
        simp only [eraseIter, eraseStep, Finset.mem_filter, Finset.mem_univ, true_and] at hstep
        exact hstep b hba
      obtain ⟨t, w_end, hrun, hnone⟩ := ih (u.flatMap T.rule) hmem
      exact ⟨u.length + t, w_end, detStepN_trans hdrain hrun, hnone⟩

/-- Constructive decidability of halting for every `1`-Tag system over a finite alphabet. -/
instance oneTag_halts_decidable {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) : DecidablePred (PolyTagHaltsFrom T) :=
  fun w => decidable_of_iff (∀ a ∈ w, a ∈ eraseIter T (Fintype.card α))
    (oneTag_halts_iff_erasing T w).symm

/-- Length-nonincreasing `1`-Tag systems (`∀ a, (T.rule a).length ≤ 1`) are bounded-space
finite-state: every run from `w` either halts within `(Fintype.card α + 1) ^ w.length`
steps or enters an exact repeating cycle within that bound. -/
theorem oneTag_length_bounded_periodic {α : Type*} [Fintype α] [DecidableEq α]
    (T : PolyTagSystem α 1) (hlen : ∀ a, (T.rule a).length ≤ 1) (w : List α) :
    (∃ t ≤ (Fintype.card α + 1) ^ w.length, ∃ w_end,
      DetHaltsIn (polyTagStep T) t w w_end) ∨
    (∃ i j, i < j ∧ j ≤ (Fintype.card α + 1) ^ w.length ∧
      ∃ u, polyTagStepN T i w = some u ∧ polyTagStepN T j w = some u) := by
  set B := (Fintype.card α + 1) ^ w.length
  have hstep_le : ∀ t u, polyTagStepN T t w = some u → u.length ≤ w.length := by
    intro t
    induction t with
    | zero =>
      intro u hu
      simp only [polyTagStepN, detStepN_zero, Option.some.injEq] at hu
      subst hu; exact Nat.le_refl _
    | succ t ih =>
      intro u hu
      unfold polyTagStepN at hu
      have hright : detStepN (polyTagStep T) (t + 1) w =
          (detStepN (polyTagStep T) t w).bind (polyTagStep T) := by
        rw [detStepN_add]; simp [detStepN_one]
      rw [hright] at hu
      cases hp : detStepN (polyTagStep T) t w with
      | none => rw [hp] at hu; cases hu
      | some v =>
        rw [hp, Option.bind_some] at hu
        cases v with
        | nil => simp [polyTagStep] at hu
        | cons a rest =>
          rw [polyTagStep1_cons, Option.some.injEq] at hu
          subst hu
          have hv := ih (a :: rest) hp
          have ha := hlen a
          simp only [List.length_append, List.length_cons] at hv ⊢
          omega
  by_cases hreach : ∀ t ≤ B, (polyTagStepN T t w).isSome
  · right
    let encWord : List α → (Fin w.length → Option α) :=
      fun u i => u[i.val]?
    have henc_inj : ∀ u₁ u₂, u₁.length ≤ w.length → u₂.length ≤ w.length →
        encWord u₁ = encWord u₂ → u₁ = u₂ := by
      intro u₁ u₂ h₁ h₂ heq
      apply List.ext_getElem?
      intro k
      by_cases hk : k < w.length
      · exact congrFun heq ⟨k, hk⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    let f : Fin (B + 1) → (Fin w.length → Option α) :=
      fun t => encWord ((polyTagStepN T t.val w).get (hreach t.val (Nat.le_of_lt_succ t.isLt)))
    have hcard : Fintype.card (Fin w.length → Option α) < Fintype.card (Fin (B + 1)) := by
      simp [Fintype.card_pi, Fintype.card_option, B]
    obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hval_ne : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    have hget : ∀ t : Fin (B + 1),
        polyTagStepN T t.val w =
          some ((polyTagStepN T t.val w).get (hreach t.val (Nat.le_of_lt_succ t.isLt))) :=
      fun t => (Option.some_get _).symm
    set u₁ := (polyTagStepN T t₁.val w).get (hreach t₁.val (Nat.le_of_lt_succ t₁.isLt))
    set u₂ := (polyTagStepN T t₂.val w).get (hreach t₂.val (Nat.le_of_lt_succ t₂.isLt))
    have hu_eq : u₁ = u₂ :=
      henc_inj u₁ u₂ (hstep_le t₁.val u₁ (hget t₁)) (hstep_le t₂.val u₂ (hget t₂)) hfeq
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨t₁.val, t₂.val, hlt, Nat.le_of_lt_succ t₂.isLt, u₁, hget t₁, hu_eq ▸ hget t₂⟩
    · exact ⟨t₂.val, t₁.val, hgt, Nat.le_of_lt_succ t₁.isLt, u₂, hget t₂, hu_eq.symm ▸ hget t₁⟩
  · left
    push Not at hreach
    obtain ⟨t, htB, hnone⟩ := hreach
    have ht_none : polyTagStepN T t w = none := Option.not_isSome_iff_eq_none.mp hnone
    have hex : ∀ m, polyTagStepN T m w = none →
        ∃ s < m, ∃ w_end, DetHaltsIn (polyTagStep T) s w w_end := by
      intro m
      induction m with
      | zero => intro h0; simp [polyTagStepN, detStepN_zero] at h0
      | succ m ih =>
        intro hm
        unfold polyTagStepN at hm
        have hright : detStepN (polyTagStep T) (m + 1) w =
            (detStepN (polyTagStep T) m w).bind (polyTagStep T) := by
          rw [detStepN_add]; simp [detStepN_one]
        rw [hright] at hm
        cases hpm : detStepN (polyTagStep T) m w with
        | none =>
          obtain ⟨s, hsm, w_end, hs⟩ := ih hpm
          exact ⟨s, Nat.lt_succ_of_lt hsm, w_end, hs⟩
        | some v =>
          rw [hpm, Option.bind_some] at hm
          exact ⟨m, Nat.lt_succ_self m, v, hpm, hm⟩
    obtain ⟨s, hst, w_end, hs⟩ := hex t ht_none
    exact ⟨s, Nat.le_trans (Nat.le_of_lt hst) htB, w_end, hs⟩

/-! ### 4B. `1`-Counter Minsky Machines Have Constructively Decidable Halting -/

/-- Constructor for a `1`-counter Minsky machine configuration `(pc, c)`. -/
def mkCfg1 (pc c : ℕ) : MinskyConfig 1 :=
  ⟨pc, fun _ => c⟩

/-- Every `1`-counter configuration equals `mkCfg1 cfg.pc (cfg.regs 0)`. -/
theorem mkCfg1_eta (cfg : MinskyConfig 1) : mkCfg1 cfg.pc (cfg.regs 0) = cfg := by
  unfold mkCfg1
  cases cfg with
  | mk pc regs =>
    congr 1; funext r; fin_cases r; rfl

/-- Positive-counter (`c > 0`) transition of a `1`-counter Minsky machine, independent of `c`:
returns `some (pc', true)` on increment (`+1`) and `some (pc', false)` on decrement (`-1`). -/
def oneCounterStepPos (M : MinskyMachine 1) (pc : ℕ) : Option (ℕ × Bool) :=
  match M.prog[pc]? with
  | none => none
  | some .halt => none
  | some (.inc _ next) => some (next, true)
  | some (.decJump _ _ ns) => some (ns, false)

/-- `k`-step positive-regime trace from program counter `pc`, tracking `(pc_k, Δ_k : ℤ)`. -/
def posTrace (M : MinskyMachine 1) (pc : ℕ) : ℕ → Option (ℕ × ℤ)
  | 0 => some (pc, 0)
  | k + 1 =>
    (posTrace M pc k).bind fun (q, d) =>
      (oneCounterStepPos M q).map fun (q', b) =>
        (q', if b then d + 1 else d - 1)

/-- `posTrace` drift bound: after `k` positive steps, `|Δ_k| ≤ k`. -/
theorem posTrace_drift_bound (M : MinskyMachine 1) (pc k q : ℕ) (d : ℤ)
    (h : posTrace M pc k = some (q, d)) :
    -(k : ℤ) ≤ d ∧ d ≤ (k : ℤ) := by
  induction k generalizing q d with
  | zero =>
    simp only [posTrace, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | succ k ih =>
    simp only [posTrace] at h
    cases hp : posTrace M pc k with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨q₀, d₀⟩
      rw [hp, Option.bind_some] at h
      cases hs : oneCounterStepPos M q₀ with
      | none => rw [hs] at h; cases h
      | some r =>
        rcases r with ⟨q', b⟩
        rw [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        have ⟨h1, h2⟩ := ih q₀ d₀ hp
        cases b <;> simp at h <;> omega

/-- `posTrace` additive composition: `posTrace M pc (k₁ + k₂)` follows `posTrace` from `q₁`. -/
theorem posTrace_add (M : MinskyMachine 1) (pc k₁ k₂ q₁ : ℕ) (d₁ : ℤ)
    (h₁ : posTrace M pc k₁ = some (q₁, d₁)) :
    posTrace M pc (k₁ + k₂) =
      (posTrace M q₁ k₂).map fun (q₂, d₂) => (q₂, d₁ + d₂) := by
  induction k₂ with
  | zero => simp [posTrace, h₁]
  | succ k₂ ih =>
    rw [← Nat.add_assoc]
    simp only [posTrace, ih]
    cases hp : posTrace M q₁ k₂ with
    | none => simp
    | some p =>
      rcases p with ⟨q₂, d₂⟩
      simp only [Option.map_some, Option.bind_some]
      cases hs : oneCounterStepPos M q₂ with
      | none => simp
      | some r =>
        rcases r with ⟨q', b⟩
        cases b <;> simp [Int.add_assoc, Int.add_sub_assoc]

/-- Exact simulation of `posTrace` by `minskyStepN` whenever initial counter `c ≥ k`. -/
theorem posTrace_some_imp_stepN (M : MinskyMachine 1) (pc k q : ℕ) (d : ℤ) (c : ℕ)
    (hc : k ≤ c) (h : posTrace M pc k = some (q, d)) :
    minskyStepN M k (mkCfg1 pc c) = some (mkCfg1 q ((c : ℤ) + d).toNat) := by
  induction k generalizing q d with
  | zero =>
    simp only [posTrace, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [minskyStepN]
  | succ k ih =>
    simp only [posTrace] at h
    cases hp : posTrace M pc k with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨q₀, d₀⟩
      rw [hp, Option.bind_some] at h
      cases hs : oneCounterStepPos M q₀ with
      | none => rw [hs] at h; cases h
      | some r =>
        rcases r with ⟨q', b⟩
        rw [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hstepk := ih q₀ d₀ (Nat.le_of_succ_le hc) hp
        have hdrift := (posTrace_drift_bound M pc k q₀ d₀ hp).1
        have hpos : 1 ≤ ((c : ℤ) + d₀).toNat := by omega
        unfold minskyStepN at hstepk ⊢
        have hright : detStepN (minskyStep M) (k + 1) (mkCfg1 pc c) =
            (detStepN (minskyStep M) k (mkCfg1 pc c)).bind (minskyStep M) := by
          rw [detStepN_add]; simp [detStepN_one]
        rw [hright, hstepk, Option.bind_some]
        unfold oneCounterStepPos at hs
        unfold minskyStep
        cases hins : M.prog[q₀]? with
        | none => rw [hins] at hs; cases hs
        | some ins =>
          rw [hins] at hs
          cases ins with
          | halt => cases hs
          | inc reg next =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            simp only [mkCfg1, hins, ↓reduceIte, Option.some.injEq]
            congr 1
            funext x; fin_cases reg; fin_cases x
            simp only [Function.update_self]; omega
          | decJump reg nz ns =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            have hne : ((c : ℤ) + d₀).toNat ≠ 0 := by omega
            simp only [mkCfg1, hins, hne, ↓reduceIte, Bool.false_eq_true, Option.some.injEq]
            congr 1
            funext x; fin_cases reg; fin_cases x
            simp only [Function.update_self]; omega

/-- If `posTrace M pc k = none` and `c ≥ k`, then `M` halts from `(pc, c)` in `< k` steps. -/
theorem posTrace_none_imp_halts (M : MinskyMachine 1) (pc k c : ℕ)
    (hc : k ≤ c) (h : posTrace M pc k = none) :
    MinskyHaltsFrom M (mkCfg1 pc c) := by
  induction k with
  | zero => simp [posTrace] at h
  | succ k ih =>
    simp only [posTrace] at h
    cases hp : posTrace M pc k with
    | none => exact ih (Nat.le_of_succ_le hc) hp
    | some p =>
      rcases p with ⟨q₀, d₀⟩
      rw [hp, Option.bind_some] at h
      have hs : oneCounterStepPos M q₀ = none := by
        cases h' : oneCounterStepPos M q₀ with
        | none => rfl
        | some r => rw [h'] at h; cases h
      have hstepk := posTrace_some_imp_stepN M pc k q₀ d₀ c (Nat.le_of_succ_le hc) hp
      refine ⟨k, mkCfg1 q₀ ((c : ℤ) + d₀).toNat, hstepk, ?_⟩
      unfold oneCounterStepPos at hs
      unfold minskyStep
      cases hins : M.prog[q₀]? with
      | none => simp [mkCfg1, hins]
      | some ins =>
        rw [hins] at hs
        cases ins with
        | halt => simp [mkCfg1, hins]
        | inc _ _ => cases hs
        | decJump _ _ _ => cases hs

/-- If `posTrace M pc k = some (q, d)` with `oneCounterStepPos M q = none` and `c ≥ k`,
then `M` halts from `(pc, c)` at step `k`. -/
theorem posTrace_end_none_imp_halts (M : MinskyMachine 1) (pc k q : ℕ) (d : ℤ) (c : ℕ)
    (hc : k ≤ c) (h : posTrace M pc k = some (q, d)) (hs : oneCounterStepPos M q = none) :
    MinskyHaltsFrom M (mkCfg1 pc c) := by
  have hstepk := posTrace_some_imp_stepN M pc k q d c hc h
  refine ⟨k, mkCfg1 q ((c : ℤ) + d).toNat, hstepk, ?_⟩
  unfold oneCounterStepPos at hs
  unfold minskyStep
  cases hins : M.prog[q]? with
  | none => simp [mkCfg1, hins]
  | some ins =>
    rw [hins] at hs
    cases ins with
    | halt => simp [mkCfg1, hins]
    | inc _ _ => cases hs
    | decJump _ _ _ => cases hs

/-- Computable search for a pair `i < j ≤ N` sharing the same PC in `posTrace M pc`. -/
def findPosCycle (M : MinskyMachine 1) (pc N : ℕ) : Option (ℕ × ℕ) :=
  ((List.range N).flatMap fun i =>
    (List.range (N + 1)).filterMap fun j =>
      if i < j then
        match posTrace M pc i, posTrace M pc j with
        | some (q₁, _), some (q₂, _) => if q₁ = q₂ then some (i, j) else none
        | _, _ => none
      else none).head?

/-- Soundness of `findPosCycle`: any returned pair `(i, j)` satisfies `i < j ≤ N` and
both `posTrace M pc i` and `posTrace M pc j` exist with equal program counters. -/
theorem findPosCycle_sound (M : MinskyMachine 1) (pc N i j : ℕ)
    (h : findPosCycle M pc N = some (i, j)) :
    i < j ∧ j ≤ N ∧ ∃ q d₁ d₂, posTrace M pc i = some (q, d₁) ∧ posTrace M pc j = some (q, d₂) := by
  unfold findPosCycle at h
  have hmem := List.mem_of_head? h
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨i', _, hmem2⟩
  rw [List.mem_filterMap] at hmem2
  rcases hmem2 with ⟨j', hj'range, hcond⟩
  rw [List.mem_range] at hj'range
  by_cases hlt : i' < j'
  · simp only [hlt, ↓reduceIte] at hcond
    cases h1 : posTrace M pc i' with
    | none => rw [h1] at hcond; cases hcond
    | some p₁ =>
      rcases p₁ with ⟨q₁, d₁⟩
      rw [h1] at hcond
      cases h2 : posTrace M pc j' with
      | none => rw [h2] at hcond; cases hcond
      | some p₂ =>
        rcases p₂ with ⟨q₂, d₂⟩
        rw [h2] at hcond
        by_cases hqeq : q₁ = q₂
        · simp only [hqeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          exact ⟨hlt, Nat.le_of_lt_succ hj'range, q₁, d₁, d₂, h1, hqeq ▸ h2⟩
        · simp only [hqeq, ↓reduceIte] at hcond; cases hcond
  · simp only [hlt, ↓reduceIte] at hcond; cases hcond

/-- Completeness of `findPosCycle`: if `posTrace M pc k` stays defined with `pc_k < N` for
all `k ≤ N`, then by Pigeonhole `findPosCycle M pc N` returns `some (i, j)`. -/
theorem findPosCycle_complete (M : MinskyMachine 1) (pc N : ℕ)
    (hall : ∀ k ≤ N, ∃ q < N, ∃ d, posTrace M pc k = some (q, d)) :
    (findPosCycle M pc N).isSome := by
  have hne : ((List.range N).flatMap fun i =>
      (List.range (N + 1)).filterMap fun j =>
        if i < j then
          match posTrace M pc i, posTrace M pc j with
          | some (q₁, _), some (q₂, _) => if q₁ = q₂ then some (i, j) else none
          | _, _ => none
        else none) ≠ [] := by
    let f : Fin (N + 1) → Fin N := fun k =>
      ⟨(hall k.val (Nat.le_of_lt_succ k.isLt)).choose,
        (hall k.val (Nat.le_of_lt_succ k.isLt)).choose_spec.1⟩
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨k₁, k₂, hne', hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne' (Fin.ext h)
    have hex_pair : ∃ i < N, ∃ j ≤ N, i < j ∧
        ∃ q d₁ d₂, posTrace M pc i = some (q, d₁) ∧ posTrace M pc j = some (q, d₂) := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · obtain ⟨d₁, h₁⟩ := (hall k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose_spec.2
        obtain ⟨d₂, h₂⟩ := (hall k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose_spec.2
        have hqeq : (hall k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose =
            (hall k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose := congrArg Fin.val hfeq
        exact ⟨k₁.val, by omega, k₂.val, Nat.le_of_lt_succ k₂.isLt, hlt,
          _, d₁, d₂, h₁, hqeq ▸ h₂⟩
      · obtain ⟨d₁, h₁⟩ := (hall k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose_spec.2
        obtain ⟨d₂, h₂⟩ := (hall k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose_spec.2
        have hqeq : (hall k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose =
            (hall k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose := congrArg Fin.val hfeq.symm
        exact ⟨k₂.val, by omega, k₁.val, Nat.le_of_lt_succ k₁.isLt, hgt,
          _, d₁, d₂, h₁, hqeq ▸ h₂⟩
    rcases hex_pair with ⟨i, hiN, j, hjN, hij, q, d₁, d₂, h₁, h₂⟩
    intro hemp
    have hmem : (i, j) ∈ ((List.range N).flatMap fun i =>
        (List.range (N + 1)).filterMap fun j =>
          if i < j then
            match posTrace M pc i, posTrace M pc j with
            | some (q₁, _), some (q₂, _) => if q₁ = q₂ then some (i, j) else none
            | _, _ => none
          else none) := by
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hiN, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hjN), ?_⟩
      simp [hij, h₁, h₂]
    rw [hemp] at hmem; cases hmem
  unfold findPosCycle
  cases h : ((List.range N).flatMap _) with
  | nil => exact absurd h hne
  | cons _ _ => rfl

/-- Above-threshold (`c ≥ N`) classifier for a `1`-counter machine:
returns `.inl true` (definitely halts), `.inl false` (definitely loops forever), or
`.inr (pc', c')` with `pc' < N` and `c' < N` reached in `≥ 1` steps. -/
def classifyHigh (M : MinskyMachine 1) (pc c : ℕ) : Bool ⊕ (ℕ × ℕ) :=
  let N := M.prog.length
  match posTrace M pc N with
  | none => Sum.inl true
  | some (qN, _) =>
    if N ≤ qN then Sum.inl true
    else
      match findPosCycle M pc N with
      | none => Sum.inl true
      | some (i, j) =>
        match posTrace M pc i, posTrace M pc j with
        | some (qi, di), some (_, dj) =>
          let δ : ℤ := dj - di
          if 0 ≤ δ then Sum.inl false
          else
            let ci := ((c : ℤ) + di).toNat
            if ci < N then Sum.inr (qi, ci)
            else
              let stepDrop := (-δ).toNat
              let q := (ci - N) / stepDrop + 1
              Sum.inr (qi, ci - q * stepDrop)
        | _, _ => Sum.inl true

/-- Soundness specification of `classifyHigh` for any `c ≥ M.prog.length`. -/
theorem classifyHigh_spec (M : MinskyMachine 1) (pc c : ℕ) (hc : M.prog.length ≤ c) :
    match classifyHigh M pc c with
    | Sum.inl true => MinskyHaltsFrom M (mkCfg1 pc c)
    | Sum.inl false => ¬ MinskyHaltsFrom M (mkCfg1 pc c)
    | Sum.inr (pc', c') =>
        pc' < M.prog.length ∧ c' < M.prog.length ∧
          ∃ t > 0, minskyStepN M t (mkCfg1 pc c) = some (mkCfg1 pc' c') := by
  unfold classifyHigh
  dsimp only
  cases hN : posTrace M pc M.prog.length with
  | none =>
    exact posTrace_none_imp_halts M pc M.prog.length c hc hN
  | some pN =>
    rcases pN with ⟨qN, dN⟩
    have hprefix : ∀ k ≤ M.prog.length, ∃ q d, posTrace M pc k = some (q, d) := by
      intro k hk
      cases hpk : posTrace M pc k with
      | some p => exact ⟨p.1, p.2, rfl⟩
      | none =>
        exfalso
        have hnone_add : ∀ m, posTrace M pc (k + m) = none := by
          intro m; induction m with
          | zero => exact hpk
          | succ m ih => rw [← Nat.add_assoc]; simp [posTrace, ih]
        have hbad := hnone_add (M.prog.length - k)
        rw [Nat.add_sub_cancel' hk, hN] at hbad; cases hbad
    by_cases hqN : M.prog.length ≤ qN
    · simp only [hqN, ↓reduceIte]
      have hs : oneCounterStepPos M qN = none := by
        unfold oneCounterStepPos
        rw [List.getElem?_eq_none hqN]
      exact posTrace_end_none_imp_halts M pc M.prog.length qN dN c hc hN hs
    · simp only [hqN, ↓reduceIte]
      have hall_lt : ∀ k ≤ M.prog.length, ∃ q < M.prog.length, ∃ d, posTrace M pc k = some (q, d) := by
        intro k hk
        obtain ⟨q, d, hpk⟩ := hprefix k hk
        refine ⟨q, ?_, d, hpk⟩
        by_cases hkN : k = M.prog.length
        · subst hkN; rw [hN, Option.some.injEq, Prod.mk.injEq] at hpk; omega
        · by_contra hge
          have hge' : M.prog.length ≤ q := Nat.le_of_not_lt hge
          have h1 : posTrace M pc (k + 1) = none := by
            simp [posTrace, hpk, oneCounterStepPos, List.getElem?_eq_none hge']
          have h2 : ∀ m, posTrace M pc (k + 1 + m) = none := by
            intro m; induction m with
            | zero => exact h1
            | succ m ih => rw [← Nat.add_assoc]; simp [posTrace, ih]
          have hbad := h2 (M.prog.length - (k + 1))
          rw [Nat.add_sub_cancel' (by omega), hN] at hbad; cases hbad
      have hcyc_some := findPosCycle_complete M pc M.prog.length hall_lt
      cases hcyc : findPosCycle M pc M.prog.length with
      | none => rw [hcyc] at hcyc_some; cases hcyc_some
      | some ij =>
        rcases ij with ⟨i, j⟩
        obtain ⟨hij, hjN, qi, di, dj, hi, hj⟩ := findPosCycle_sound M pc M.prog.length i j hcyc
        simp only [hi, hj]
        set L := j - i
        have hLpos : 0 < L := by omega
        have hij_add : i + L = j := by omega
        have hloop : posTrace M qi L = some (qi, dj - di) := by
          have hadd := posTrace_add M pc i L qi di hi
          rw [hij_add, hj] at hadd
          cases hL : posTrace M qi L with
          | none => rw [hL] at hadd; cases hadd
          | some pL =>
            rcases pL with ⟨qL, dL⟩
            rw [hL, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hadd
            rcases hadd with ⟨rfl, hd⟩
            have hd' : dL = dj - di := by omega
            rw [hd']
        have hqi_lt : qi < M.prog.length := by
          obtain ⟨q', hq', d', h'⟩ := hall_lt i (by omega)
          rw [hi, Option.some.injEq, Prod.mk.injEq] at h'
          omega
        have hdi_bnd := posTrace_drift_bound M pc i qi di hi
        have hloop_bnd := posTrace_drift_bound M qi L qi (dj - di) hloop
        have hstep_i := posTrace_some_imp_stepN M pc i qi di c (by omega) hi
        set ci := ((c : ℤ) + di).toNat
        have hci_ge : L ≤ ci := by omega
        by_cases hδ : 0 ≤ dj - di
        · -- Nonnegative cycle delta: loops forever
          simp only [hδ, ↓reduceIte]
          have hiter : ∀ m, minskyStepN M (m * L) (mkCfg1 qi ci) =
              some (mkCfg1 qi (ci + m * (dj - di).toNat)) := by
            intro m
            induction m with
            | zero => simp [minskyStepN]
            | succ m ih =>
              rw [Nat.succ_mul]
              have h1 := posTrace_some_imp_stepN M qi L qi (dj - di)
                (ci + m * (dj - di).toNat) (by omega) hloop
              have heq : ((ci + m * (dj - di).toNat : ℕ) + (dj - di)).toNat =
                  ci + (m + 1) * (dj - di).toNat := by
                rw [Nat.succ_mul]; omega
              rw [heq] at h1
              exact detStepN_trans ih h1
          rintro ⟨t, c_end, ht, hnone⟩
          have hbig := detStepN_trans hstep_i (hiter (t + 1))
          have hle := le_of_detStepN_some_of_haltsIn hbig ⟨ht, hnone⟩
          have hgt : t < i + (t + 1) * L := by
            have : t + 1 ≤ (t + 1) * L := Nat.le_mul_of_pos_right _ hLpos
            omega
          omega
        · -- Negative cycle delta: strictly descends into the finite box `c' < N`
          simp only [hδ, ↓reduceIte]
          by_cases hci_lt : ci < M.prog.length
          · simp only [hci_lt, ↓reduceIte]
            have hipos : 0 < i := by
              by_contra hi0
              have hi0' : i = 0 := by omega
              subst hi0'
              simp only [posTrace, Option.some.injEq, Prod.mk.injEq] at hi
              rcases hi with ⟨_, rfl⟩
              have : ci = c := by simp [ci]
              omega
            exact ⟨hqi_lt, trivial, i, hipos, hstep_i⟩
          · simp only [hci_lt, ↓reduceIte]
            set stepDrop := (-(dj - di)).toNat
            have hdrop_pos : 0 < stepDrop := by omega
            have hdrop_le : stepDrop ≤ L := by omega
            set q := (ci - M.prog.length) / stepDrop + 1
            have hiter_down : ∀ m ≤ q,
                minskyStepN M (m * L) (mkCfg1 qi ci) =
                  some (mkCfg1 qi (ci - m * stepDrop)) := by
              intro m hm
              induction m with
              | zero => simp [minskyStepN]
              | succ m ih =>
                have hm_lt : m < q := Nat.lt_of_succ_le hm
                have hm_le_div : m ≤ (ci - M.prog.length) / stepDrop := by omega
                have hmul_le : m * stepDrop ≤ ci - M.prog.length :=
                  Nat.le_trans (Nat.mul_le_mul_right stepDrop hm_le_div)
                    (Nat.div_mul_le_self (ci - M.prog.length) stepDrop)
                have hcur_ge : M.prog.length ≤ ci - m * stepDrop := by omega
                have h1 := posTrace_some_imp_stepN M qi L qi (dj - di)
                  (ci - m * stepDrop) (by omega) hloop
                have heq : (((ci - m * stepDrop : ℕ) : ℤ) + (dj - di)).toNat =
                    ci - (m + 1) * stepDrop := by
                  rw [Nat.succ_mul]; omega
                rw [heq] at h1
                rw [Nat.succ_mul]
                exact detStepN_trans (ih (Nat.le_of_succ_le hm)) h1
            have hfinal := detStepN_trans hstep_i (hiter_down q (Nat.le_refl q))
            have hdiv_gt : ci - M.prog.length < q * stepDrop := by
              have hqeq : q * stepDrop = ((ci - M.prog.length) / stepDrop) * stepDrop + stepDrop := by
                simp only [q, Nat.add_mul, Nat.one_mul]
              rw [hqeq]
              exact Nat.lt_div_mul_add (a := ci - M.prog.length) hdrop_pos
            have hfinal_lt : ci - q * stepDrop < M.prog.length := by omega
            have hqpos : 0 < q := by simp only [q]; exact Nat.succ_pos _
            have hqL_pos : 0 < i + q * L := by
              have : 1 ≤ q * L := Nat.mul_pos hqpos hLpos
              omega
            exact ⟨hqi_lt, hfinal_lt, i + q * L, hqL_pos, hfinal⟩

/-- Accelerated deterministic step on the finite `N × N` box (`pc < N, c < N`) for a
`1`-counter machine: takes 1 real step, and if the counter hits `N` invokes `classifyHigh`. -/
def accelBoxStep (M : MinskyMachine 1) (s : ℕ × ℕ) : Bool ⊕ (ℕ × ℕ) :=
  let N := M.prog.length
  match minskyStep M (mkCfg1 s.1 s.2) with
  | none => Sum.inl true
  | some cfg' =>
    let pc' := cfg'.pc
    let c' := cfg'.regs 0
    if N ≤ pc' then Sum.inl true
    else if c' < N then Sum.inr (pc', c')
    else classifyHigh M pc' c'

/-- Soundness of `accelBoxStep`. -/
theorem accelBoxStep_spec (M : MinskyMachine 1) (s : ℕ × ℕ) :
    match accelBoxStep M s with
    | Sum.inl true => MinskyHaltsFrom M (mkCfg1 s.1 s.2)
    | Sum.inl false => ¬ MinskyHaltsFrom M (mkCfg1 s.1 s.2)
    | Sum.inr s' =>
        s'.1 < M.prog.length ∧ s'.2 < M.prog.length ∧
          ∃ t > 0, minskyStepN M t (mkCfg1 s.1 s.2) = some (mkCfg1 s'.1 s'.2) := by
  unfold accelBoxStep
  dsimp only
  cases hs : minskyStep M (mkCfg1 s.1 s.2) with
  | none => exact ⟨0, mkCfg1 s.1 s.2, rfl, hs⟩
  | some cfg' =>
    have h1 : minskyStepN M 1 (mkCfg1 s.1 s.2) = some (mkCfg1 cfg'.pc (cfg'.regs 0)) := by
      unfold minskyStepN; rw [detStepN_one, hs, mkCfg1_eta]
    by_cases hpc : M.prog.length ≤ cfg'.pc
    · simp only [hpc, ↓reduceIte]
      refine ⟨1, mkCfg1 cfg'.pc (cfg'.regs 0), h1, ?_⟩
      unfold minskyStep; simp [mkCfg1, List.getElem?_eq_none hpc]
    · simp only [hpc, ↓reduceIte]
      by_cases hc : cfg'.regs 0 < M.prog.length
      · simp only [hc, ↓reduceIte]
        exact ⟨Nat.lt_of_not_le hpc, trivial, 1, by decide, h1⟩
      · simp only [hc, ↓reduceIte]
        have hch := classifyHigh_spec M cfg'.pc (cfg'.regs 0) (Nat.le_of_not_lt hc)
        cases hres : classifyHigh M cfg'.pc (cfg'.regs 0) with
        | inl b =>
          rw [hres] at hch
          cases b
          · intro ⟨t, c_end, ht, hnone⟩
            cases t with
            | zero =>
              simp only [detStepN_zero, Option.some.injEq] at ht
              subst ht; rw [hs] at hnone; cases hnone
            | succ t =>
              rw [detStepN_succ, hs, Option.bind_some, ← mkCfg1_eta cfg'] at ht
              exact hch ⟨t, c_end, ht, hnone⟩
          · obtain ⟨t, c_end, ht, hnone⟩ := hch
            exact ⟨1 + t, c_end, detStepN_trans h1 ht, hnone⟩
        | inr s' =>
          rw [hres] at hch
          rcases hch with ⟨h1', h2', t, htpos, ht⟩
          exact ⟨h1', h2', 1 + t, by omega, detStepN_trans h1 ht⟩

/-- Iterated `accelBoxStep` fuel runner for `k` accelerated box steps. -/
def runAccelBox (M : MinskyMachine 1) : ℕ → (ℕ × ℕ) → Bool ⊕ (ℕ × ℕ)
  | 0, s => Sum.inr s
  | k + 1, s =>
    match accelBoxStep M s with
    | Sum.inl b => Sum.inl b
    | Sum.inr s' => runAccelBox M k s'

/-- Constructive decision procedure for halting of any `1`-counter Minsky machine `M` from any
configuration `cfg : MinskyConfig 1`. -/
def decideOneCounterHalts (M : MinskyMachine 1) (cfg : MinskyConfig 1) : Bool :=
  let N := M.prog.length
  if N ≤ cfg.pc then true
  else if cfg.regs 0 < N then
    match runAccelBox M (N * N) (cfg.pc, cfg.regs 0) with
    | Sum.inl b => b
    | Sum.inr _ => false
  else
    match classifyHigh M cfg.pc (cfg.regs 0) with
    | Sum.inl b => b
    | Sum.inr s =>
      match runAccelBox M (N * N) s with
      | Sum.inl b => b
      | Sum.inr _ => false

/-- Helper: if `runAccelBox M k s` returns `.inl true`, then `s` halts; if `.inl false`,
`s` diverges; if `.inr s'`, then `s` reaches `s'` in `≥ k` real steps (with `s'` in box for `k > 0`). -/
private theorem runAccelBox_spec (M : MinskyMachine 1) (k : ℕ) (s : ℕ × ℕ) :
    match runAccelBox M k s with
    | Sum.inl true => MinskyHaltsFrom M (mkCfg1 s.1 s.2)
    | Sum.inl false => ¬ MinskyHaltsFrom M (mkCfg1 s.1 s.2)
    | Sum.inr s' =>
        (k = 0 ∧ s' = s) ∨
          (s'.1 < M.prog.length ∧ s'.2 < M.prog.length ∧
            ∃ t > 0, minskyStepN M t (mkCfg1 s.1 s.2) = some (mkCfg1 s'.1 s'.2)) := by
  induction k generalizing s with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ k ih =>
    unfold runAccelBox
    have h1 := accelBoxStep_spec M s
    cases hstep : accelBoxStep M s with
    | inl b =>
      rw [hstep] at h1
      cases b <;> exact h1
    | inr s₁ =>
      rw [hstep] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hs1_1, hs1_2, t₁, ht₁pos, ht₁⟩
      have h2 := ih s₁
      cases hrem : runAccelBox M k s₁ with
      | inl b =>
        rw [hrem] at h2
        cases b
        · intro ⟨t, c_end, ht, hnone⟩
          have hle := le_of_detStepN_some_of_haltsIn ht₁ ⟨ht, hnone⟩
          have hadd : minskyStepN M (t₁ + (t - t₁)) (mkCfg1 s.1 s.2) = some c_end := by
            rwa [Nat.add_sub_of_le hle]
          unfold minskyStepN at hadd ht₁
          rw [detStepN_add, ht₁, Option.bind_some] at hadd
          exact h2 ⟨t - t₁, c_end, hadd, hnone⟩
        · obtain ⟨t₂, c_end, ht₂, hnone⟩ := h2
          exact ⟨t₁ + t₂, c_end, detStepN_trans ht₁ ht₂, hnone⟩
      | inr s' =>
        rw [hrem] at h2
        right
        rcases h2 with ⟨_, rfl⟩ | ⟨h1', h2', t₂, ht₂pos, ht₂⟩
        · exact ⟨hs1_1, hs1_2, t₁, ht₁pos, ht₁⟩
        · exact ⟨h1', h2', t₁ + t₂, by omega, detStepN_trans ht₁ ht₂⟩

/-- Helper: if a deterministic box run survives `N * N` accelerated steps from a box state `s`,
then by Pigeonhole on `Fin N × Fin N` it repeats a box state after `≥ 1` real steps and
therefore diverges forever. -/
private theorem runAccelBox_full_diverges (M : MinskyMachine 1) (s s_end : ℕ × ℕ)
    (hs1 : s.1 < M.prog.length) (hs2 : s.2 < M.prog.length)
    (hfull : runAccelBox M (M.prog.length * M.prog.length) s = Sum.inr s_end) :
    ¬ MinskyHaltsFrom M (mkCfg1 s.1 s.2) := by
  set N := M.prog.length
  have hcomp : ∀ a b_len u, runAccelBox M (a + b_len) u =
      match runAccelBox M a u with
      | Sum.inl r => Sum.inl r
      | Sum.inr u' => runAccelBox M b_len u' := by
    intro a; induction a with
    | zero => intro b_len u; simp [runAccelBox]
    | succ a iha =>
      intro b_len u
      rw [Nat.succ_add]
      simp only [runAccelBox]
      cases accelBoxStep M u with
      | inl r => rfl
      | inr u' => exact iha b_len u'
  have hpref : ∀ k ≤ N * N, ∃ sk, runAccelBox M k s = Sum.inr sk ∧ sk.1 < N ∧ sk.2 < N := by
    intro k hk
    cases hrun : runAccelBox M k s with
    | inl b =>
      exfalso
      have hbad := hcomp k (N * N - k) s
      rw [Nat.add_sub_cancel' hk, hrun, hfull] at hbad; cases hbad
    | inr sk =>
      have hsp := runAccelBox_spec M k s
      rw [hrun] at hsp
      rcases hsp with ⟨_, rfl⟩ | ⟨h1, h2, _⟩
      · exact ⟨sk, rfl, hs1, hs2⟩
      · exact ⟨sk, rfl, h1, h2⟩
  let f : Fin (N * N + 1) → Fin N × Fin N := fun k =>
    let hk := hpref k.val (Nat.le_of_lt_succ k.isLt)
    (⟨hk.choose.1, hk.choose_spec.2.1⟩, ⟨hk.choose.2, hk.choose_spec.2.2⟩)
  have hcard : Fintype.card (Fin N × Fin N) < Fintype.card (Fin (N * N + 1)) := by
    simp [Fintype.card_prod]
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
  have hex_cycle : ∃ a d, 0 < d ∧ ∃ sa, runAccelBox M a s = Sum.inr sa ∧
      runAccelBox M d sa = Sum.inr sa := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 := (hpref k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose_spec.1
      have h2 := (hpref k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose_spec.1
      have heq : (hpref k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose =
          (hpref k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose := by
        apply Prod.ext
        · exact congrArg (fun p => p.1.val) hfeq
        · exact congrArg (fun p => p.2.val) hfeq
      refine ⟨k₁.val, k₂.val - k₁.val, by omega,
        (hpref k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose, h1, ?_⟩
      have hcc := hcomp k₁.val (k₂.val - k₁.val) s
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt), h1, h2, ← heq] at hcc
      exact hcc.symm
    · have h1 := (hpref k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose_spec.1
      have h2 := (hpref k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose_spec.1
      have heq : (hpref k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose =
          (hpref k₁.val (Nat.le_of_lt_succ k₁.isLt)).choose := by
        apply Prod.ext
        · exact congrArg (fun p => p.1.val) hfeq.symm
        · exact congrArg (fun p => p.2.val) hfeq.symm
      refine ⟨k₂.val, k₁.val - k₂.val, by omega,
        (hpref k₂.val (Nat.le_of_lt_succ k₂.isLt)).choose, h1, ?_⟩
      have hcc := hcomp k₂.val (k₁.val - k₂.val) s
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hgt), h1, h2, ← heq] at hcc
      exact hcc.symm
  rcases hex_cycle with ⟨a, d, hdpos, sa, ha_run, hd_run⟩
  have hsp_a := runAccelBox_spec M a s
  rw [ha_run] at hsp_a
  have hreach_a : ∃ ta, minskyStepN M ta (mkCfg1 s.1 s.2) = some (mkCfg1 sa.1 sa.2) := by
    rcases hsp_a with ⟨_, rfl⟩ | ⟨_, _, ta, _, hta⟩
    · exact ⟨0, rfl⟩
    · exact ⟨ta, hta⟩
  have hsp_d := runAccelBox_spec M d sa
  rw [hd_run] at hsp_d
  have hcyc_t : ∃ td > 0, minskyStepN M td (mkCfg1 sa.1 sa.2) = some (mkCfg1 sa.1 sa.2) := by
    rcases hsp_d with ⟨hd0, _⟩ | ⟨_, _, td, htdpos, htd⟩
    · omega
    · exact ⟨td, htdpos, htd⟩
  rcases hreach_a with ⟨ta, hta⟩
  rcases hcyc_t with ⟨td, htdpos, htd⟩
  have hiter : ∀ m, minskyStepN M (m * td) (mkCfg1 sa.1 sa.2) = some (mkCfg1 sa.1 sa.2) := by
    intro m; induction m with
    | zero => simp [minskyStepN]
    | succ m ih => rw [Nat.succ_mul]; exact detStepN_trans ih htd
  rintro ⟨t, c_end, ht, hnone⟩
  have hbig := detStepN_trans hta (hiter (t + 1))
  have hle := le_of_detStepN_some_of_haltsIn hbig ⟨ht, hnone⟩
  have hgt : t < ta + (t + 1) * td := by
    have : t + 1 ≤ (t + 1) * td := Nat.le_mul_of_pos_right _ htdpos
    omega
  omega

/-- **Sharpness Contrast 2 (`1`-Counter Decidability Equivalence):**
`decideOneCounterHalts M cfg = true` if and only if the `1`-counter Minsky machine `M`
halts from `cfg`. -/
theorem decideOneCounterHalts_iff (M : MinskyMachine 1) (cfg : MinskyConfig 1) :
    decideOneCounterHalts M cfg = true ↔ MinskyHaltsFrom M cfg := by
  unfold decideOneCounterHalts
  dsimp only
  conv_rhs => rw [← mkCfg1_eta cfg]
  by_cases hpc : M.prog.length ≤ cfg.pc
  · simp only [hpc, ↓reduceIte, true_iff]
    refine ⟨0, mkCfg1 cfg.pc (cfg.regs 0), rfl, ?_⟩
    unfold minskyStep; simp [mkCfg1, List.getElem?_eq_none hpc]
  · simp only [hpc, ↓reduceIte]
    have hpc_lt : cfg.pc < M.prog.length := Nat.lt_of_not_le hpc
    by_cases hc : cfg.regs 0 < M.prog.length
    · simp only [hc, ↓reduceIte]
      have hsp := runAccelBox_spec M (M.prog.length * M.prog.length) (cfg.pc, cfg.regs 0)
      cases hrun : runAccelBox M (M.prog.length * M.prog.length) (cfg.pc, cfg.regs 0) with
      | inl b =>
        rw [hrun] at hsp
        cases b <;> simp [hsp]
      | inr s_end =>
        have hdiv := runAccelBox_full_diverges M (cfg.pc, cfg.regs 0) s_end hpc_lt hc hrun
        simp [hdiv]
    · simp only [hc, ↓reduceIte]
      have hch := classifyHigh_spec M cfg.pc (cfg.regs 0) (Nat.le_of_not_lt hc)
      cases hhi : classifyHigh M cfg.pc (cfg.regs 0) with
      | inl b =>
        rw [hhi] at hch
        cases b <;> simp [hch]
      | inr s =>
        rw [hhi] at hch
        rcases hch with ⟨hs1, hs2, t₀, _, ht₀⟩
        have hequiv : MinskyHaltsFrom M (mkCfg1 cfg.pc (cfg.regs 0)) ↔
            MinskyHaltsFrom M (mkCfg1 s.1 s.2) := by
          constructor
          · rintro ⟨t, c_end, ht, hnone⟩
            have hle := le_of_detStepN_some_of_haltsIn ht₀ ⟨ht, hnone⟩
            have hadd : minskyStepN M (t₀ + (t - t₀)) (mkCfg1 cfg.pc (cfg.regs 0)) =
                some c_end := by rwa [Nat.add_sub_of_le hle]
            unfold minskyStepN at hadd ht₀
            rw [detStepN_add, ht₀, Option.bind_some] at hadd
            exact ⟨t - t₀, c_end, hadd, hnone⟩
          · rintro ⟨t, c_end, ht, hnone⟩
            exact ⟨t₀ + t, c_end, detStepN_trans ht₀ ht, hnone⟩
        rw [hequiv]
        have hsp := runAccelBox_spec M (M.prog.length * M.prog.length) s
        cases hrun : runAccelBox M (M.prog.length * M.prog.length) s with
        | inl b =>
          rw [hrun] at hsp
          cases b <;> simp [hrun, hsp]
        | inr s_end =>
          have hdiv := runAccelBox_full_diverges M s s_end hs1 hs2 hrun
          simp [hrun, hdiv]

/-- Constructive `DecidablePred` instance for `1`-counter Minsky machine halting, sharply
contrasting with `twoCounterHalting_undecidable`. -/
instance oneCounter_halts_decidable (M : MinskyMachine 1) :
    DecidablePred (MinskyHaltsFrom M) :=
  fun cfg => decidable_of_iff (decideOneCounterHalts M cfg = true)
    (decideOneCounterHalts_iff M cfg)

/-! ## Section 5: Kernel-Verified Concrete Execution Traces -/

/-- Concrete `2`-counter adder machine: adds counter `1` into counter `0` and zeroes counter `1`. -/
def adder2CM : Minsky2CM :=
  ⟨[MinskyInstr.decJump 1 2 1, MinskyInstr.inc 0 0, MinskyInstr.halt]⟩

/-- Kernel-verified `rfl` execution trace of `adder2CM` on `(3, 4) ↦ (7, 0)` in `9` steps. -/
theorem adder2CM_trace_3_4 :
    minsky2StepNRaw adder2CM 9 (0, 3, 4) = some (2, 7, 0) ∧
      minsky2StepRaw adder2CM (2, 7, 0) = none :=
  ⟨rfl, rfl⟩

/-- Concrete `2`-counter tripler machine: triples counter `0` into counter `1` then moves back
(for input `2`: `(2, 0) ↦ (6, 0)` in `22` steps). -/
def tripler2CM : Minsky2CM :=
  ⟨[ MinskyInstr.decJump 0 4 1,
     MinskyInstr.inc 1 2,
     MinskyInstr.inc 1 3,
     MinskyInstr.inc 1 0,
     MinskyInstr.decJump 1 6 5,
     MinskyInstr.inc 0 4,
     MinskyInstr.halt ]⟩

/-- Kernel-verified `rfl` execution trace of `tripler2CM` on `(2, 0) ↦ (6, 0)` in `22` steps. -/
theorem tripler2CM_trace_2 :
    minsky2StepNRaw tripler2CM 22 (0, 2, 0) = some (6, 6, 0) ∧
      minsky2StepRaw tripler2CM (6, 6, 0) = none :=
  ⟨rfl, rfl⟩

/-- Concrete halting `2`-Tag system (`P(0) = [2]`, `P(1) = []`, `P(2) = [1]`). -/
def sampleHalting2Tag : TagSystem 2 :=
  ⟨[[2], [], [1]]⟩

/-- Kernel-verified `rfl` halting trace of `sampleHalting2Tag` on `[0, 1, 2, 1]` in `3` steps. -/
theorem sampleHalting2Tag_trace :
    TagHaltsIn sampleHalting2Tag 3 [0, 1, 2, 1] [1] :=
  ⟨rfl, rfl⟩

/-- Concrete non-halting periodic `2`-Tag system (`P(0) = [0, 0]`). -/
def sampleLoop2Tag : TagSystem 2 :=
  ⟨[[0, 0]]⟩

/-- `[0, 0]` is a `1`-step fixed point of `sampleLoop2Tag` and therefore never halts. -/
theorem sampleLoop2Tag_never_halts :
    (∀ t, tagStepN sampleLoop2Tag t [0, 0] = some [0, 0]) ∧
      ¬ TagHaltsFrom sampleLoop2Tag [0, 0] := by
  have hiter : ∀ t, tagStepN sampleLoop2Tag t [0, 0] = some [0, 0] := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold tagStepN
      rw [detStepN_succ]
      change (some [0, 0]).bind (tagStepN sampleLoop2Tag t) = some [0, 0]
      exact ih
  refine ⟨hiter, ?_⟩
  rintro ⟨t, w_end, ht, hnone⟩
  have heq : some [0, 0] = some w_end := (hiter t).symm.trans ht
  have hw : w_end = [0, 0] := (Option.some.inj heq).symm
  subst hw
  simp [tagStep] at hnone

/-- **Minsky (1961) Unified Counter-Machine & Post `2`-Tag Main Theorem:**
Combines `2`-counter / `BinaryTM` / `Nat.Partrec` universality, constructive `2`-counter → `2`-Tag
simulation, universal `2`-Tag and `TwoTagHalting` undecidability, and both threshold sharpness
contrasts (`1`-Tag and `1`-counter decidability). -/
theorem minsky61_counter_and_post_tag_main :
    (∀ f : ℕ →. ℕ, (Minsky2ComputableFn f ↔ BTMComputableFn f) ∧
      (Minsky2ComputableFn f ↔ Nat.Partrec f)) ∧
    (∀ M : Minsky2CM, ∀ c : MinskyConfig 2,
      MinskyHaltsFrom M c ↔ TagHaltsFrom (compile2CMTo2Tag M) (encodeTagCfg M c)) ∧
    (∃ T_U : TagSystem 2, ¬ ComputablePred (fun w : List ℕ => TagHaltsFrom T_U w)) ∧
    (REPred TwoTagHalting ∧ ¬ REPred TwoTagHaltingᶜ ∧ ¬ ComputablePred TwoTagHalting) ∧
    (∀ (M : MinskyMachine 1) (cfg : MinskyConfig 1),
      decideOneCounterHalts M cfg = true ↔ MinskyHaltsFrom M cfg) :=
  ⟨minsky61_tm_iff_two_counter.1,
    minsky2CM_to_2tag_simulation,
    universal_two_tag_undecidable,
    minsky61_post_two_tag_undecidable,
    decideOneCounterHalts_iff⟩

end PNP.Minsky61
