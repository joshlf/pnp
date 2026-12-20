/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25SavitchTMCore

/-!
# Binary Encoding of Max-Plus Automaton Pairs, Clamping, and `Omega` Tape Combinators

This module builds on `PNP.DaviaudPT25SavitchTMCore` to formalize the binary bit-string encoding
of pairs `(A, B)` of max-plus automata, the decision languages `BigOLang` and `SimplifiedBigOLang`,
weight clamping, and reusable `Omega`/`MProg` combinators:
1. **Binary Pair Encoding, Languages, and Weight-Clamping Equivalence (Section 1):**
   - Prefix-free binary positive-integer encoding (`encodePos`, `parsePos`), `NMax` binary weight
     encoding (`encodeNMax`, `parseNMax`), unary dimension headers (`encodeUnary`, `parseUnary`),
     `MaxPlusPair`, `encodeMaxPlusPair`, `decodeMaxPlusPair`, round-trip and injectivity theorems,
     `BigOLang`, `SimplifiedBigOLang`, `ValidPairLang`, `ValidDetPairLang`, `TotalBLang`,
     `DomSubLang`, and `{0, 1, -infty}` weight clamping (`clamp01`, `clampAut`, `bigO_clampAut_iff`,
     `prop3_3_clamp_equiv`).
2. **`Omega` Symbol Codec and `MProg` Indexing/Choice Combinators (Section 2):**
   - `omegaSym`, `omegaBarSym`, `omegaAddSym`, `omegaMaxSym`, `omegaBarMapSym`, `omegaStabSym`,
     `forIdx`, `nondetChooseIdx`, and `ParsedPairTapes`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem boolSym_ne_false {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

/-! ## Section 1: Binary Pair Encoding, Languages, and Weight-Clamping Equivalence -/

/-- Fuel-bounded structural helper for `encodePos`. -/
def encodePosFuel : Nat -> Nat -> List Bool
  | 0, _ => [false]
  | fuel + 1, k =>
    match k with
    | 0 => [false]
    | 1 => [false]
    | _ + 2 => true :: decide (k % 2 = 1) :: encodePosFuel fuel (k / 2)

/-- Prefix-free binary encoding of a positive integer `k >= 1` using `(true, bit)* ++ [false]`,
    emitting LSB-first bits and stopping at the implicit leading `1` bit. -/
def encodePos (k : Nat) : List Bool := encodePosFuel k k

/-- Exact inverse parser for `encodePos`. -/
def parsePos : List Bool -> Option (Prod Nat (List Bool))
  | false :: rest => some (1, rest)
  | true :: b :: rest =>
    match parsePos rest with
    | none => none
    | some (q, rem) => some (2 * q + (if b then 1 else 0), rem)
  | _ => none

private theorem encodePosFuel_eq_of_le : forall (f1 f2 k : Nat), k <= f1 -> k <= f2 ->
    encodePosFuel f1 k = encodePosFuel f2 k := by
  intro f1; induction f1 with
  | zero =>
    intro f2 k h1 _
    have hk : k = 0 := by omega
    subst hk; cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 k h1 h2
    cases f2 with
    | zero =>
      have hk : k = 0 := by omega
      subst hk; rfl
    | succ f2 =>
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          dsimp only [encodePosFuel]
          rw [ih f2 ((k'' + 2) / 2) (by omega) (by omega)]

private theorem encodePos_unfold (n : Nat) :
    encodePos (n + 2) = true :: decide ((n + 2) % 2 = 1) :: encodePos ((n + 2) / 2) := by
  dsimp only [encodePos]; rw [encodePosFuel]
  rw [encodePosFuel_eq_of_le (n + 1) ((n + 2) / 2) ((n + 2) / 2) (by omega) (Nat.le_refl _)]

/-- Round-trip decoding of `encodePos k` for every `k >= 1`. -/
theorem parsePos_encodePos : forall (k : Nat) (_hk : 1 <= k) (rest : List Bool),
    parsePos (encodePos k ++ rest) = some (k, rest) := by
  intro k; refine Nat.strongRecOn k ?_
  intro k ih hk rest
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ n =>
      have hrec := ih ((n + 2) / 2) (by omega) (by omega) rest
      rw [encodePos_unfold n]
      dsimp only [List.cons_append, parsePos]
      rw [hrec]; dsimp only []
      congr 1; congr 1
      by_cases hmod : (n + 2) % 2 = 1
      . rw [decide_eq_true hmod]; simp only [ite_true]; omega
      . rw [decide_eq_false hmod]; simp only [Bool.false_eq_true, ite_false]; omega

/-- Every successful `parsePos` result uniquely recovers `encodePos k ++ rem` with `k >= 1`. -/
theorem parsePos_eq_some : forall (bs : List Bool) {k : Nat} {rem : List Bool},
    parsePos bs = some (k, rem) -> 1 <= k /\ bs = encodePos k ++ rem := by
  have haux : forall (m : Nat) (bs : List Bool), bs.length <= m ->
      forall {k : Nat} {rem : List Bool}, parsePos bs = some (k, rem) -> 1 <= k /\ bs = encodePos k ++ rem := by
    intro m; induction m with
    | zero =>
      intro bs hlen _ _ hp; cases bs with | nil => cases hp | cons _ _ => simp at hlen
    | succ m ih =>
      intro bs hlen k rem hp
      cases bs with
      | nil => cases hp
      | cons b1 tl1 =>
        cases b1 with
        | false =>
          dsimp only [parsePos] at hp; injection hp with hp1; injection hp1 with hk hrem
          subst hk; subst hrem; exact And.intro (Nat.le_refl 1) rfl
        | true =>
          cases tl1 with
          | nil => cases hp
          | cons b2 rest =>
            dsimp only [parsePos] at hp
            cases hpr : parsePos rest with
            | none => rw [hpr] at hp; cases hp
            | some qr =>
              cases qr with | mk q rem0 =>
              rw [hpr] at hp; dsimp only [] at hp
              injection hp with hp1; injection hp1 with hk hrem
              subst hk; subst hrem
              have hsub : rest.length <= m := by simp only [List.length_cons] at hlen; omega
              have hih := ih rest hsub hpr
              have hq1 : 1 <= q := hih.1
              cases b2 with
              | false =>
                simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
                have h2q : 2 * q = (2 * (q - 1)) + 2 := by omega
                refine And.intro (by omega) ?_
                rw [h2q, encodePos_unfold]
                have hdiv : (2 * (q - 1) + 2) / 2 = q := by omega
                have hmod : decide ((2 * (q - 1) + 2) % 2 = 1) = false := decide_eq_false (by omega)
                rw [hdiv, hmod]; dsimp only [List.cons_append]; rw [<- hih.2]
              | true =>
                simp only [ite_true]
                have h2q : 2 * q + 1 = (2 * (q - 1) + 1) + 2 := by omega
                refine And.intro (by omega) ?_
                rw [h2q, encodePos_unfold]
                have hdiv : (2 * (q - 1) + 1 + 2) / 2 = q := by omega
                have hmod : decide ((2 * (q - 1) + 1 + 2) % 2 = 1) = true := decide_eq_true (by omega)
                rw [hdiv, hmod]; dsimp only [List.cons_append]; rw [<- hih.2]
  intro bs k rem hp; exact haux bs.length bs (Nat.le_refl _) hp

/-- Every `encodePos k` has length at least `1`. -/
theorem length_encodePos_pos (k : Nat) : 1 <= (encodePos k).length := by
  cases k with
  | zero => decide
  | succ k1 => cases k1 with
    | zero => decide
    | succ k2 => rw [encodePos_unfold]; simp only [List.length_cons]; omega

/-- Logarithmic-size guarantee for `encodePos`: `2 ^ (((encodePos k).length - 1) / 2) <= k` for `k >= 1`. -/
theorem pow_half_length_encodePos_le : forall (k : Nat), 1 <= k ->
    2 ^ (((encodePos k).length - 1) / 2) <= k := by
  intro k; refine Nat.strongRecOn k ?_
  intro k ih hk
  cases k with
  | zero => omega
  | succ k1 => cases k1 with
    | zero => decide
    | succ n =>
      have hrec := ih ((n + 2) / 2) (by omega) (by omega)
      have hpos := length_encodePos_pos ((n + 2) / 2)
      rw [encodePos_unfold]; simp only [List.length_cons]
      have hdiv : ((encodePos ((n + 2) / 2)).length + 1 + 1 - 1) / 2 =
          ((encodePos ((n + 2) / 2)).length - 1) / 2 + 1 := by omega
      rw [hdiv, Nat.pow_succ]; omega

/-- Prefix-free binary encoding of an `NMax` weight (`00` for `-infty`, `01` for `0`,
    `1 ++ encodePos (n + 1)` for `n + 1`). -/
def encodeNMax : NMax -> List Bool
  | .negInf => [false, false]
  | .fin 0 => [false, true]
  | .fin (n + 1) => true :: encodePos (n + 1)

/-- Exact inverse parser for `encodeNMax`. -/
def parseNMax : List Bool -> Option (Prod NMax (List Bool))
  | false :: false :: rest => some (.negInf, rest)
  | false :: true :: rest => some (.fin 0, rest)
  | true :: rest =>
    match parsePos rest with
    | none => none
    | some (k, rem) => some (.fin k, rem)
  | _ => none

/-- Round-trip decoding of `encodeNMax`. -/
theorem parseNMax_encodeNMax (w : NMax) (rest : List Bool) :
    parseNMax (encodeNMax w ++ rest) = some (w, rest) := by
  cases w with
  | negInf => rfl
  | fin n => cases n with
    | zero => rfl
    | succ m =>
      dsimp only [encodeNMax, List.cons_append, parseNMax]
      rw [parsePos_encodePos (m + 1) (Nat.succ_pos m) rest]

/-- Every successful `parseNMax` result uniquely recovers `encodeNMax w ++ rem`. -/
theorem parseNMax_eq_some {bs rem : List Bool} {w : NMax} (h : parseNMax bs = some (w, rem)) :
    bs = encodeNMax w ++ rem := by
  cases bs with
  | nil => cases h
  | cons b1 tl1 =>
    cases b1 with
    | false =>
      cases tl1 with
      | nil => cases h
      | cons b2 rest =>
        cases b2 with
        | false =>
          dsimp only [parseNMax] at h; injection h with h1; injection h1 with hw hrem
          subst hw; subst hrem; rfl
        | true =>
          dsimp only [parseNMax] at h; injection h with h1; injection h1 with hw hrem
          subst hw; subst hrem; rfl
    | true =>
      dsimp only [parseNMax] at h
      cases hp : parsePos tl1 with
      | none => rw [hp] at h; cases h
      | some kr =>
        cases kr with | mk k rem0 =>
        rw [hp] at h; dsimp only [] at h; injection h with h1; injection h1 with hw hrem
        subst hw; subst hrem
        have hpos := parsePos_eq_some tl1 hp
        cases k with
        | zero => omega
        | succ m => dsimp only [encodeNMax, List.cons_append]; rw [<- hpos.2]

/-- Every encoded `NMax` weight occupies at least `2` bits. -/
theorem length_encodeNMax_ge_two (w : NMax) : 2 <= (encodeNMax w).length := by
  cases w with
  | negInf => decide
  | fin n => cases n with
    | zero => decide
    | succ m => dsimp only [encodeNMax]; simp only [List.length_cons]; have := length_encodePos_pos (m + 1); omega

/-- Unary dimension encoding `1^n 0` (`true` repeated `n` times followed by `false`). -/
def encodeUnary : Nat -> List Bool
  | 0 => [false]
  | n + 1 => true :: encodeUnary n

/-- Exact inverse parser for `encodeUnary`. -/
def parseUnary : List Bool -> Option (Prod Nat (List Bool))
  | false :: rest => some (0, rest)
  | true :: rest =>
    match parseUnary rest with
    | none => none
    | some (n, rem) => some (n + 1, rem)
  | [] => none

/-- Round-trip decoding of `encodeUnary`. -/
theorem parseUnary_encodeUnary (n : Nat) (rest : List Bool) :
    parseUnary (encodeUnary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [encodeUnary, List.cons_append, parseUnary]; rw [ih]

/-- Every successful `parseUnary` result uniquely recovers `encodeUnary n ++ rem`. -/
theorem parseUnary_eq_some : forall (bs : List Bool) {n : Nat} {rem : List Bool},
    parseUnary bs = some (n, rem) -> bs = encodeUnary n ++ rem := by
  intro bs; induction bs with
  | nil => intro _ _ h; cases h
  | cons b tl ih =>
    intro n rem h; cases b with
    | false =>
      dsimp only [parseUnary] at h; injection h with h1; injection h1 with hn hrem
      subst hn; subst hrem; rfl
    | true =>
      dsimp only [parseUnary] at h
      cases hp : parseUnary tl with
      | none => rw [hp] at h; cases h
      | some nr =>
        cases nr with | mk n0 rem0 =>
        rw [hp] at h; dsimp only [] at h; injection h with h1; injection h1 with hn hrem
        subst hn; subst hrem; dsimp only [encodeUnary, List.cons_append]; rw [<- ih hp]

/-- Length of `encodeUnary n` is `n + 1`. -/
theorem length_encodeUnary (n : Nat) : (encodeUnary n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [encodeUnary, List.length_cons, ih]

/-- Concatenates `f 0 ++ f 1 ++ ... ++ f (n - 1)` for a `Fin n`-indexed bit-string family. -/
def encodeFinList : (n : Nat) -> (Fin n -> List Bool) -> List Bool
  | 0, _ => []
  | n + 1, f => f 0 ++ encodeFinList n (fun i => f i.succ)

/-- Parses `n` consecutive values via item parser `p` into a `Fin n`-indexed vector. -/
def parseFinVec {alpha : Type} (p : List Bool -> Option (Prod alpha (List Bool))) :
    (n : Nat) -> List Bool -> Option (Prod (Fin n -> alpha) (List Bool))
  | 0, bs => some (Fin.elim0, bs)
  | n + 1, bs =>
    match p bs with
    | none => none
    | some (x, rest) =>
      match parseFinVec p n rest with
      | none => none
      | some (f, rem) => some (Fin.cases x f, rem)

/-- Round-trip theorem for `parseFinVec` over any round-tripping item codec `(enc, p)`. -/
theorem parseFinVec_encodeFinList {alpha : Type} (enc : alpha -> List Bool)
    (p : List Bool -> Option (Prod alpha (List Bool)))
    (hRT : forall x rest, p (enc x ++ rest) = some (x, rest)) :
    forall (n : Nat) (f : Fin n -> alpha) (rest : List Bool),
      parseFinVec p n (encodeFinList n (fun i => enc (f i)) ++ rest) = some (f, rest) := by
  intro n; induction n with
  | zero =>
    intro f rest; dsimp only [encodeFinList, List.nil_append, parseFinVec]
    congr 1; congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro f rest; dsimp only [encodeFinList, parseFinVec]
    rw [List.append_assoc, hRT (f 0) _]; dsimp only []
    rw [ih (fun i => f i.succ) rest]; dsimp only []
    congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Uniqueness theorem for `parseFinVec` over any injective item parser `(enc, p)`. -/
theorem parseFinVec_eq_some {alpha : Type} (enc : alpha -> List Bool)
    (p : List Bool -> Option (Prod alpha (List Bool)))
    (hEq : forall bs x rem, p bs = some (x, rem) -> bs = enc x ++ rem) :
    forall (n : Nat) (bs : List Bool) {f : Fin n -> alpha} {rem : List Bool},
      parseFinVec p n bs = some (f, rem) -> bs = encodeFinList n (fun i => enc (f i)) ++ rem := by
  intro n; induction n with
  | zero =>
    intro bs f rem hp; dsimp only [parseFinVec] at hp
    cases hp; rfl
  | succ n ih =>
    intro bs f rem hp; dsimp only [parseFinVec] at hp
    cases h1 : p bs with
    | none => rw [h1] at hp; cases hp
    | some xr =>
      cases xr with | mk x rest =>
      rw [h1] at hp; dsimp only [] at hp
      cases h2 : parseFinVec p n rest with
      | none => rw [h2] at hp; cases hp
      | some fr =>
        cases fr with | mk f' rem' =>
        rw [h2] at hp; dsimp only [] at hp; injection hp with h3; injection h3 with hf hrem
        subst hf; subst hrem
        rw [hEq bs x rest h1, ih rest h2]; dsimp only [encodeFinList]; rw [List.append_assoc]; rfl

/-- Length lower bound on `encodeFinList` when every item has length `>= c`. -/
theorem length_encodeFinList_ge (c : Nat) : forall (n : Nat) (f : Fin n -> List Bool),
    (forall i, c <= (f i).length) -> n * c <= (encodeFinList n f).length := by
  intro n; induction n with
  | zero => intro _ _; simp [encodeFinList]
  | succ n ih =>
    intro f hf; dsimp only [encodeFinList]; rw [List.length_append]
    have h0 := hf 0; have hr := ih (fun i => f i.succ) (fun i => hf i.succ)
    rw [Nat.succ_mul]; omega

/-- Encodes a `Fin n -> NMax` vector in index order `0 .. n - 1`. -/
def encodeNMaxVec (n : Nat) (f : Fin n -> NMax) : List Bool :=
  encodeFinList n (fun i => encodeNMax (f i))

/-- Encodes an `m x n` `NMax` matrix in row-major order. -/
def encodeNMaxMat (m n : Nat) (M : Mat NMax m n) : List Bool :=
  encodeFinList m (fun i => encodeNMaxVec n (M i))

/-- Encodes a `Fin sigma -> Mat NMax q q` transition family in row-major `(a, p, r)` order. -/
def encodeNMaxTrans (sigma q : Nat) (T : Fin sigma -> Mat NMax q q) : List Bool :=
  encodeFinList sigma (fun a => encodeNMaxMat q q (T a))

/-- Dependent bundle packaging a same-alphabet pair `(A, B)` of max-plus automata. -/
structure MaxPlusPair where
  -- Shared alphabet size.
  sigmaSize : Nat
  -- Number of states of `autA`.
  qASize : Nat
  -- Number of states of `autB`.
  qBSize : Nat
  -- First max-plus automaton `A`.
  autA : MaxPlusAutomaton sigmaSize qASize
  -- Second max-plus automaton `B`.
  autB : MaxPlusAutomaton sigmaSize qBSize

/-- Canonical binary bit-string encoding of a pair `(A, B)` of same-alphabet max-plus automata. -/
def encodeMaxPlusPair {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) : List Bool :=
  encodeUnary sigmaSize ++ encodeUnary qASize ++ encodeUnary qBSize ++
  encodeNMaxVec qASize A.init ++ encodeNMaxVec qASize A.final ++
  encodeNMaxTrans sigmaSize qASize A.trans ++
  encodeNMaxVec qBSize B.init ++ encodeNMaxVec qBSize B.final ++
  encodeNMaxTrans sigmaSize qBSize B.trans

/-- Exact inverse decoder for `encodeMaxPlusPair`. -/
def decodeMaxPlusPair (bs : List Bool) : Option MaxPlusPair :=
  match parseUnary bs with
  | none => none
  | some (sig, r1) =>
    match parseUnary r1 with
    | none => none
    | some (qA, r2) =>
      match parseUnary r2 with
      | none => none
      | some (qB, r3) =>
        match parseFinVec parseNMax qA r3 with
        | none => none
        | some (initA, r4) =>
          match parseFinVec parseNMax qA r4 with
          | none => none
          | some (finalA, r5) =>
            match parseFinVec (parseFinVec (parseFinVec parseNMax qA) qA) sig r5 with
            | none => none
            | some (transA, r6) =>
              match parseFinVec parseNMax qB r6 with
              | none => none
              | some (initB, r7) =>
                match parseFinVec parseNMax qB r7 with
                | none => none
                | some (finalB, r8) =>
                  match parseFinVec (parseFinVec (parseFinVec parseNMax qB) qB) sig r8 with
                  | none => none
                  | some (transB, r9) =>
                    match r9 with
                    | [] => some
                      { sigmaSize := sig, qASize := qA, qBSize := qB
                        autA := { init := initA, trans := transA, final := finalA }
                        autB := { init := initB, trans := transB, final := finalB } }
                    | _ :: _ => none

/-- Round-trip decoding of `encodeMaxPlusPair A B`. -/
theorem decodeMaxPlusPair_encodeMaxPlusPair {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    decodeMaxPlusPair (encodeMaxPlusPair A B) = some
      { sigmaSize := sigmaSize, qASize := qASize, qBSize := qBSize, autA := A, autB := B } := by
  have hVec : forall n (f : Fin n -> NMax) rest,
      parseFinVec parseNMax n (encodeNMaxVec n f ++ rest) = some (f, rest) :=
    parseFinVec_encodeFinList encodeNMax parseNMax parseNMax_encodeNMax
  have hMat : forall m n (M : Mat NMax m n) rest,
      parseFinVec (parseFinVec parseNMax n) m (encodeNMaxMat m n M ++ rest) = some (M, rest) :=
    fun m n => parseFinVec_encodeFinList (encodeNMaxVec n) (parseFinVec parseNMax n) (hVec n) m
  have hTr : forall s q (T : Fin s -> Mat NMax q q) rest,
      parseFinVec (parseFinVec (parseFinVec parseNMax q) q) s (encodeNMaxTrans s q T ++ rest) = some (T, rest) :=
    fun s q => parseFinVec_encodeFinList (encodeNMaxMat q q) (parseFinVec (parseFinVec parseNMax q) q) (hMat q q) s
  dsimp only [decodeMaxPlusPair, encodeMaxPlusPair]
  simp only [List.append_assoc]
  rw [parseUnary_encodeUnary]; dsimp only []
  rw [parseUnary_encodeUnary]; dsimp only []
  rw [parseUnary_encodeUnary]; dsimp only []
  rw [hVec]; dsimp only []
  rw [hVec]; dsimp only []
  rw [hTr]; dsimp only []
  rw [hVec]; dsimp only []
  rw [hVec]; dsimp only []
  have hlast := hTr sigmaSize qBSize B.trans []
  rw [List.append_nil] at hlast
  rw [hlast]

/-- Every successfully decoded bit string equals `encodeMaxPlusPair P.autA P.autB`. -/
theorem encodeMaxPlusPair_of_decodeMaxPlusPair {bs : List Bool} {P : MaxPlusPair}
    (h : decodeMaxPlusPair bs = some P) : bs = encodeMaxPlusPair P.autA P.autB := by
  have hVec : forall n bs (f : Fin n -> NMax) rem,
      parseFinVec parseNMax n bs = some (f, rem) -> bs = encodeNMaxVec n f ++ rem :=
    fun n bs f rem hp => parseFinVec_eq_some encodeNMax parseNMax (fun _ _ _ => parseNMax_eq_some) n bs hp
  have hMat : forall m n bs (M : Mat NMax m n) rem,
      parseFinVec (parseFinVec parseNMax n) m bs = some (M, rem) -> bs = encodeNMaxMat m n M ++ rem :=
    fun m n bs M rem hp => parseFinVec_eq_some (encodeNMaxVec n) (parseFinVec parseNMax n) (hVec n) m bs hp
  have hTr : forall s q bs (T : Fin s -> Mat NMax q q) rem,
      parseFinVec (parseFinVec (parseFinVec parseNMax q) q) s bs = some (T, rem) ->
        bs = encodeNMaxTrans s q T ++ rem :=
    fun s q bs T rem hp =>
      parseFinVec_eq_some (encodeNMaxMat q q) (parseFinVec (parseFinVec parseNMax q) q) (hMat q q) s bs hp
  dsimp only [decodeMaxPlusPair] at h
  cases hu1 : parseUnary bs with
  | none => rw [hu1] at h; cases h
  | some p1 =>
    cases p1 with | mk sig r1 =>
    rw [hu1] at h; dsimp only [] at h
    cases hu2 : parseUnary r1 with
    | none => rw [hu2] at h; cases h
    | some p2 =>
      cases p2 with | mk qA r2 =>
      rw [hu2] at h; dsimp only [] at h
      cases hu3 : parseUnary r2 with
      | none => rw [hu3] at h; cases h
      | some p3 =>
        cases p3 with | mk qB r3 =>
        rw [hu3] at h; dsimp only [] at h
        cases hiA : parseFinVec parseNMax qA r3 with
        | none => rw [hiA] at h; cases h
        | some p4 =>
          cases p4 with | mk initA r4 =>
          rw [hiA] at h; dsimp only [] at h
          cases hfA : parseFinVec parseNMax qA r4 with
          | none => rw [hfA] at h; cases h
          | some p5 =>
            cases p5 with | mk finalA r5 =>
            rw [hfA] at h; dsimp only [] at h
            cases htA : parseFinVec (parseFinVec (parseFinVec parseNMax qA) qA) sig r5 with
            | none => rw [htA] at h; cases h
            | some p6 =>
              cases p6 with | mk transA r6 =>
              rw [htA] at h; dsimp only [] at h
              cases hiB : parseFinVec parseNMax qB r6 with
              | none => rw [hiB] at h; cases h
              | some p7 =>
                cases p7 with | mk initB r7 =>
                rw [hiB] at h; dsimp only [] at h
                cases hfB : parseFinVec parseNMax qB r7 with
                | none => rw [hfB] at h; cases h
                | some p8 =>
                  cases p8 with | mk finalB r8 =>
                  rw [hfB] at h; dsimp only [] at h
                  cases htB : parseFinVec (parseFinVec (parseFinVec parseNMax qB) qB) sig r8 with
                  | none => rw [htB] at h; cases h
                  | some p9 =>
                    cases p9 with | mk transB r9 =>
                    rw [htB] at h; dsimp only [] at h
                    cases r9 with
                    | cons _ _ => cases h
                    | nil =>
                      injection h with hP; subst hP
                      dsimp only [encodeMaxPlusPair]
                      simp only [List.append_assoc]
                      rw [parseUnary_eq_some bs hu1, parseUnary_eq_some r1 hu2, parseUnary_eq_some r2 hu3,
                          hVec qA r3 initA r4 hiA, hVec qA r4 finalA r5 hfA,
                          hTr sig qA r5 transA r6 htA, hVec qB r6 initB r7 hiB,
                          hVec qB r7 finalB r8 hfB, hTr sig qB r8 transB [] htB, List.append_nil]

/-- Injectivity of `encodeMaxPlusPair` into `MaxPlusPair`. -/
theorem encodeMaxPlusPair_inj {s1 qA1 qB1 s2 qA2 qB2 : Nat}
    {A1 : MaxPlusAutomaton s1 qA1} {B1 : MaxPlusAutomaton s1 qB1}
    {A2 : MaxPlusAutomaton s2 qA2} {B2 : MaxPlusAutomaton s2 qB2}
    (h : encodeMaxPlusPair A1 B1 = encodeMaxPlusPair A2 B2) :
    (MaxPlusPair.mk s1 qA1 qB1 A1 B1) = (MaxPlusPair.mk s2 qA2 qB2 A2 B2) := by
  have h1 := decodeMaxPlusPair_encodeMaxPlusPair A1 B1
  rw [h, decodeMaxPlusPair_encodeMaxPlusPair A2 B2] at h1
  exact (Option.some.inj h1).symm

/-- Size lower bounds relating `sigmaSize`, `qASize`, `qBSize`, and transition array sizes
    to `(encodeMaxPlusPair A B).length`. -/
theorem encodeMaxPlusPair_length_bounds {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    sigmaSize + qASize + qBSize + 3 +
      2 * (2 * qASize + sigmaSize * (qASize * qASize) + 2 * qBSize + sigmaSize * (qBSize * qBSize)) <=
      (encodeMaxPlusPair A B).length := by
  have hVec : forall n (f : Fin n -> NMax), n * 2 <= (encodeNMaxVec n f).length :=
    fun n f => length_encodeFinList_ge 2 n _ (fun i => length_encodeNMax_ge_two (f i))
  have hMat : forall m n (M : Mat NMax m n), m * (n * 2) <= (encodeNMaxMat m n M).length :=
    fun m n M => length_encodeFinList_ge (n * 2) m _ (fun i => hVec n (M i))
  have hTr : forall s q (T : Fin s -> Mat NMax q q), s * (q * (q * 2)) <= (encodeNMaxTrans s q T).length :=
    fun s q T => length_encodeFinList_ge (q * (q * 2)) s _ (fun a => hMat q q (T a))
  dsimp only [encodeMaxPlusPair]
  simp only [List.length_append, length_encodeUnary]
  have h1 := hVec qASize A.init
  have h2 := hVec qASize A.final
  have h3 := hTr sigmaSize qASize A.trans
  have h4 := hVec qBSize B.init
  have h5 := hVec qBSize B.final
  have h6 := hTr sigmaSize qBSize B.trans
  have hmul : forall s q : Nat, s * (q * (q * 2)) = 2 * (s * (q * q)) := by
    intro s q
    calc s * (q * (q * 2))
        = s * ((q * q) * 2) := by rw [Nat.mul_assoc]
      _ = (s * (q * q)) * 2 := by rw [<- Nat.mul_assoc]
      _ = 2 * (s * (q * q)) := Nat.mul_comm _ _
  rw [hmul] at h3 h6; omega

/-- Decision language of the general Big-O problem for max-plus automata (`Theorem 3.1`). -/
def BigOLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ MaxPlusAutomaton.BigO A B

/-- Decision language of the simplified Big-O problem (`A` deterministic, `B` total; `Theorem 3.2`). -/
def SimplifiedBigOLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ A.IsDeterministic /\ B.IsTotal /\ MaxPlusAutomaton.BigO A B

/-- Language of syntactically valid max-plus automaton pair encodings. -/
def ValidPairLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B

/-- Language of valid pair encodings whose first automaton `A` is deterministic. -/
def ValidDetPairLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ A.IsDeterministic

/-- Language of valid pair encodings whose second automaton `B` is total. -/
def TotalBLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ B.IsTotal

/-- Language of valid pair encodings satisfying support inclusion `dom(A) subseteq dom(B)`. -/
def DomSubLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ MaxPlusAutomaton.DomSub A B

/-- Membership of `encodeMaxPlusPair A B` in `BigOLang` is equivalent to `BigO A B`. -/
theorem mem_bigOLang_encode_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    BigOLang (encodeMaxPlusPair A B) <-> MaxPlusAutomaton.BigO A B := by
  constructor
  . intro h
    cases h with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
    cases h3 with | intro A' h4 => cases h4 with | intro B' h5 =>
    have heq := encodeMaxPlusPair_inj h5.1
    cases heq; exact h5.2
  . intro h
    exact Exists.intro sigmaSize (Exists.intro qASize (Exists.intro qBSize
      (Exists.intro A (Exists.intro B (And.intro rfl h)))))

/-- Membership of `encodeMaxPlusPair A B` in `SimplifiedBigOLang` when `A` is deterministic and `B` is total. -/
theorem mem_simplifiedBigOLang_encode_iff {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (hDet : A.IsDeterministic) (hTot : B.IsTotal) :
    SimplifiedBigOLang (encodeMaxPlusPair A B) <-> MaxPlusAutomaton.BigO A B := by
  constructor
  . intro h
    cases h with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
    cases h3 with | intro A' h4 => cases h4 with | intro B' h5 =>
    have heq := encodeMaxPlusPair_inj h5.1
    cases heq; exact h5.2.2.2
  . intro h
    exact Exists.intro sigmaSize (Exists.intro qASize (Exists.intro qBSize
      (Exists.intro A (Exists.intro B (And.intro rfl (And.intro hDet (And.intro hTot h)))))))

/-- Clamps an `NMax` weight to `{-infty, 0, 1}` while preserving `NMax.bar`. -/
def clamp01 : NMax -> NMax
  | .negInf => .negInf
  | .fin 0 => .fin 0
  | .fin (_ + 1) => .fin 1

/-- Clamps every weight of a max-plus automaton into `{-infty, 0, 1}`. -/
def clampAut {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    MaxPlusAutomaton sigmaSize qSize where
  init p := clamp01 (A.init p)
  trans a p q := clamp01 (A.trans a p q)
  final q := clamp01 (A.final q)

/-- `clamp01 x = .negInf` iff `x = .negInf`. -/
theorem clamp01_eq_negInf_iff (x : NMax) : clamp01 x = NMax.negInf <-> x = NMax.negInf := by
  cases x with
  | negInf => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | fin n => cases n <;> exact Iff.intro (fun h => by cases h) (fun h => by cases h)

/-- `NMax.bar (clamp01 x) = NMax.bar x`. -/
theorem nmax_bar_clamp01 (x : NMax) : NMax.bar (clamp01 x) = NMax.bar x := by
  cases x with | negInf => rfl | fin n => cases n <;> rfl

/-- `clamp01 x <= x`. -/
theorem clamp01_le (x : NMax) : NMax.le (clamp01 x) x := by
  cases x with
  | negInf => trivial
  | fin n => cases n with | zero => exact Nat.le_refl 0 | succ m => exact Nat.succ_pos m

private def nmaxVal : NMax -> Nat
  | .negInf => 0
  | .fin n => n

private theorem nmax_le_scale_clamp01 {L : Nat} (x : NMax) (hL : nmaxVal x <= L) :
    NMax.le x (NMax.scale L (clamp01 x)) := by
  cases x with
  | negInf => trivial
  | fin n => cases n with
    | zero => dsimp only [clamp01, NMax.scale, NMax.le]; omega
    | succ m => dsimp only [clamp01, NMax.scale, NMax.le, nmaxVal] at hL |-; omega

private theorem nmax_scale_add (L : Nat) (x y : NMax) :
    NMax.scale L (NMax.add x y) = NMax.add (NMax.scale L x) (NMax.scale L y) := by
  cases x <;> cases y <;> simp only [NMax.scale, NMax.add]
  congr 1; exact Nat.mul_add L _ _

private def natFinMax : (n : Nat) -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => Nat.max (f 0) (natFinMax n (fun i => f i.succ))

private theorem le_natFinMax : forall {n : Nat} (f : Fin n -> Nat) (i : Fin n), f i <= natFinMax n f := by
  intro n; induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f i; cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih (fun r => f r.succ) j) (Nat.le_max_right _ _)

/-- `(clampAut A).eval w <= A.eval w` for every word `w`. -/
theorem clampAut_eval_le {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) : NMax.le ((clampAut A).eval w) (A.eval w) := by
  have hmat : forall u p q, NMax.le ((clampAut A).evalMat u p q) (A.evalMat u p q) := by
    intro u; induction u with
    | nil => intro p q; exact NMax.le_refl _
    | cons a u ih =>
      intro p q; exact Mat.mul_le_mul srNMax (fun i j => clamp01_le (A.trans a i j)) ih p q
  refine finMax_mono srNMax _ _ (fun p => finMax_mono srNMax _ _ (fun q => ?_))
  exact NMax.add_le_add (clamp01_le (A.init p)) (NMax.add_le_add (hmat w p q) (clamp01_le (A.final q)))

/-- `A.eval w <= scale L ((clampAut A).eval w)` for a uniform constant `L >= 1` depending only on `A`. -/
theorem eval_le_scale_clampAut {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    exists L : Nat, 1 <= L /\
      forall w : List (Fin sigmaSize), NMax.le (A.eval w) (NMax.scale L ((clampAut A).eval w)) := by
  let L0 := Nat.max 1 (Nat.max (natFinMax qSize (fun p => nmaxVal (A.init p)))
    (Nat.max (natFinMax qSize (fun q => nmaxVal (A.final q)))
      (natFinMax sigmaSize (fun a => natFinMax qSize (fun p => natFinMax qSize (fun q => nmaxVal (A.trans a p q)))))))
  have hL1 : 1 <= L0 := Nat.le_max_left _ _
  have hInit : forall p, nmaxVal (A.init p) <= L0 := fun p =>
    Nat.le_trans (le_natFinMax (fun p' => nmaxVal (A.init p')) p)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hFinal : forall q, nmaxVal (A.final q) <= L0 := fun q =>
    Nat.le_trans (le_natFinMax (fun q' => nmaxVal (A.final q')) q)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hTrans : forall a p q, nmaxVal (A.trans a p q) <= L0 := fun a p q =>
    Nat.le_trans (le_natFinMax (fun q' => nmaxVal (A.trans a p q')) q)
      (Nat.le_trans (le_natFinMax (fun p' => natFinMax qSize (fun q' => nmaxVal (A.trans a p' q'))) p)
        (Nat.le_trans (le_natFinMax (fun a' => natFinMax qSize
            (fun p' => natFinMax qSize (fun q' => nmaxVal (A.trans a' p' q')))) a)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have hmat : forall u p q, NMax.le (A.evalMat u p q) (NMax.scale L0 ((clampAut A).evalMat u p q)) := by
    intro u; induction u with
    | nil =>
      intro p q; dsimp only [MaxPlusAutomaton.evalMat, Mat.idMat, srNMax]
      by_cases hpq : p = q
      . rw [ite_eq_left hpq]; dsimp only [NMax.scale, NMax.le]; omega
      . rw [ite_eq_right hpq]; trivial
    | cons a u ih =>
      intro p q; refine Mat.mul_le_entry srNMax _ _ p q _ (fun r => ?_)
      have h1 := NMax.add_le_add (nmax_le_scale_clamp01 (A.trans a p r) (hTrans a p r)) (ih r q)
      rw [<- nmax_scale_add] at h1
      exact NMax.le_trans h1 (NMax.scale_le_scale (Mat.add_le_mul srNMax ((clampAut A).trans a)
        ((clampAut A).evalMat u) p r q))
  refine Exists.intro L0 (And.intro hL1 (fun w => ?_))
  refine finMax_le srNMax _ _ (fun p => finMax_le srNMax _ _ (fun q => ?_))
  have h1 := NMax.add_le_add (nmax_le_scale_clamp01 (A.init p) (hInit p))
    (NMax.add_le_add (hmat w p q) (nmax_le_scale_clamp01 (A.final q) (hFinal q)))
  rw [<- nmax_scale_add, <- nmax_scale_add] at h1
  refine NMax.le_trans h1 (NMax.scale_le_scale ?_)
  exact NMax.le_trans (le_finMax srNMax (fun q' =>
      NMax.add ((clampAut A).init p) (NMax.add ((clampAut A).evalMat w p q') ((clampAut A).final q'))) q)
    (le_finMax srNMax (fun p' => finMax qSize NMax.negInf NMax.max
      (fun q' => NMax.add ((clampAut A).init p') (NMax.add ((clampAut A).evalMat w p' q') ((clampAut A).final q')))) p)

/-- `(clampAut A).eval w = .negInf` iff `A.eval w = .negInf`. -/
theorem clampAut_eval_eq_negInf_iff {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) : (clampAut A).eval w = NMax.negInf <-> A.eval w = NMax.negInf := by
  constructor
  . intro hc; cases eval_le_scale_clampAut A with | intro L hL =>
    have hle := hL.2 w; rw [hc] at hle
    cases ha : A.eval w with | negInf => rfl | fin _ => rw [ha] at hle; cases hle
  . intro ha; have hle := clampAut_eval_le A w; rw [ha] at hle
    cases hc : (clampAut A).eval w with | negInf => rfl | fin _ => rw [hc] at hle; cases hle

/-- Clamping preserves `IsDeterministic`. -/
theorem isDeterministic_clampAut_iff {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    (clampAut A).IsDeterministic <-> A.IsDeterministic := by
  dsimp only [MaxPlusAutomaton.IsDeterministic, clampAut]
  constructor
  . intro h; refine And.intro (fun p1 p2 h1 h2 => h.1 p1 p2 ?_ ?_) (fun a p q1 q2 h1 h2 => h.2 a p q1 q2 ?_ ?_)
    . exact fun hc => h1 ((clamp01_eq_negInf_iff _).mp hc)
    . exact fun hc => h2 ((clamp01_eq_negInf_iff _).mp hc)
    . exact fun hc => h1 ((clamp01_eq_negInf_iff _).mp hc)
    . exact fun hc => h2 ((clamp01_eq_negInf_iff _).mp hc)
  . intro h; refine And.intro (fun p1 p2 h1 h2 => h.1 p1 p2 ?_ ?_) (fun a p q1 q2 h1 h2 => h.2 a p q1 q2 ?_ ?_)
    . exact fun ha => h1 ((clamp01_eq_negInf_iff _).mpr ha)
    . exact fun ha => h2 ((clamp01_eq_negInf_iff _).mpr ha)
    . exact fun ha => h1 ((clamp01_eq_negInf_iff _).mpr ha)
    . exact fun ha => h2 ((clamp01_eq_negInf_iff _).mpr ha)

/-- Clamping preserves `IsTotal`. -/
theorem isTotal_clampAut_iff {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    (clampAut A).IsTotal <-> A.IsTotal :=
  Iff.intro (fun h w ha => h w ((clampAut_eval_eq_negInf_iff A w).mpr ha))
    (fun h w hc => h w ((clampAut_eval_eq_negInf_iff A w).mp hc))

/-- Clamping preserves `DomSub`. -/
theorem domSub_clampAut_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    MaxPlusAutomaton.DomSub (clampAut A) (clampAut B) <-> MaxPlusAutomaton.DomSub A B :=
  Iff.intro
    (fun h w ha hb => h w (fun hca => ha ((clampAut_eval_eq_negInf_iff A w).mp hca))
      ((clampAut_eval_eq_negInf_iff B w).mpr hb))
    (fun h w hca hcb => h w (fun ha => hca ((clampAut_eval_eq_negInf_iff A w).mpr ha))
      ((clampAut_eval_eq_negInf_iff B w).mp hcb))

/-- Clamping preserves `BigO`: `BigO A B <-> BigO (clampAut A) (clampAut B)`. -/
theorem bigO_clampAut_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    MaxPlusAutomaton.BigO A B <-> MaxPlusAutomaton.BigO (clampAut A) (clampAut B) := by
  cases eval_le_scale_clampAut A with | intro LA hLA =>
  cases eval_le_scale_clampAut B with | intro LB hLB =>
  constructor
  . intro hbig; cases hbig with | intro c hc =>
    refine Exists.intro (c * LB) (And.intro (Nat.mul_pos hc.1 hLB.1) (fun w => ?_))
    cases hc.2 w with
    | inl ha => left; exact (clampAut_eval_eq_negInf_iff A w).mpr ha
    | inr hfin =>
      cases hfin with | intro na h1 => cases h1 with | intro nb h2 =>
      right
      cases hca : (clampAut A).eval w with
      | negInf => exact False.elim (by have := (clampAut_eval_eq_negInf_iff A w).mp hca; rw [h2.1] at this; cases this)
      | fin nac =>
        cases hcb : (clampAut B).eval w with
        | negInf =>
          exact False.elim (by have := (clampAut_eval_eq_negInf_iff B w).mp hcb; rw [h2.2.1] at this; cases this)
        | fin nbc =>
          have hleA := clampAut_eval_le A w; rw [hca, h2.1] at hleA
          have hleB := hLB.2 w; rw [h2.2.1, hcb] at hleB
          dsimp only [NMax.le, NMax.scale] at hleA hleB
          refine Exists.intro nac (Exists.intro nbc (And.intro rfl (And.intro rfl ?_)))
          have hm1 : c * nb <= c * (LB * nbc) := Nat.mul_le_mul_left c hleB
          have hc1 : c <= c * LB := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hLB.1
          rw [<- Nat.mul_assoc] at hm1; omega
  . intro hbig; cases hbig with | intro c hc =>
    refine Exists.intro (LA * c) (And.intro (Nat.mul_pos hLA.1 hc.1) (fun w => ?_))
    cases hc.2 w with
    | inl hca => left; exact (clampAut_eval_eq_negInf_iff A w).mp hca
    | inr hfin =>
      cases hfin with | intro nac h1 => cases h1 with | intro nbc h2 =>
      right
      cases ha : A.eval w with
      | negInf => exact False.elim (by have := (clampAut_eval_eq_negInf_iff A w).mpr ha; rw [h2.1] at this; cases this)
      | fin na =>
        cases hb : B.eval w with
        | negInf =>
          exact False.elim (by have := (clampAut_eval_eq_negInf_iff B w).mpr hb; rw [h2.2.1] at this; cases this)
        | fin nb =>
          have hleA := hLA.2 w; rw [ha, h2.1] at hleA
          have hleB := clampAut_eval_le B w; rw [h2.2.1, hb] at hleB
          dsimp only [NMax.le, NMax.scale] at hleA hleB
          refine Exists.intro na (Exists.intro nb (And.intro rfl (And.intro rfl ?_)))
          have hm1 : LA * nac <= LA * (c * nbc + c) := Nat.mul_le_mul_left LA h2.2.2
          rw [Nat.mul_add, <- Nat.mul_assoc] at hm1
          have hm2 : LA * c * nbc <= LA * c * nb := Nat.mul_le_mul_left (LA * c) hleB
          omega

/-- Clamped Proposition 3.3 equivalence holding for every alphabet size (including `sigmaSize = 0`). -/
theorem prop3_3_clamp_equiv {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    let A' := clampAut (MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero (clampAut A)))
    let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero (clampAut B))
    A'.IsDeterministic /\ B'.IsTotal /\
    (MaxPlusAutomaton.BigO A B <-> (MaxPlusAutomaton.DomSub A B /\ MaxPlusAutomaton.BigO A' B')) := by
  let A' := clampAut (MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero (clampAut A)))
  let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero (clampAut B))
  have hDet : A'.IsDeterministic :=
    (isDeterministic_clampAut_iff _).mpr (MaxPlusAutomaton.detReduceA_isDeterministic _)
  have hTot : B'.IsTotal :=
    MaxPlusAutomaton.detReduceB_isTotal _ _ (MaxPlusAutomaton.totalizeZero_isTotal _)
  refine And.intro hDet (And.intro hTot ?_)
  cases Nat.eq_zero_or_pos sigmaSize with
  | inl h0 =>
    subst h0
    have hBig' : MaxPlusAutomaton.BigO A' B' := by
      have hnb : Not (B'.eval [] = NMax.negInf) := hTot []
      cases hb : B'.eval [] with
      | negInf => exact absurd hb hnb
      | fin nb =>
        cases ha : A'.eval [] with
        | negInf =>
          refine Exists.intro 1 (And.intro Nat.zero_lt_one (fun w => ?_))
          cases w with | nil => left; exact ha | cons a _ => exact Fin.elim0 (Fin.cast (Nat.zero_mul _) a)
        | fin na =>
          refine Exists.intro (na + 1) (And.intro (Nat.succ_pos na) (fun w => ?_))
          cases w with
          | nil => right; exact Exists.intro na (Exists.intro nb (And.intro ha (And.intro hb (by omega))))
          | cons a _ => exact Fin.elim0 (Fin.cast (Nat.zero_mul _) a)
    have hdom : MaxPlusAutomaton.BigO A B <-> MaxPlusAutomaton.DomSub A B := by
      constructor
      . intro hbig w ha
        cases hbig with | intro c hc =>
        cases hc.2 w with
        | inl he => exact absurd he ha
        | inr hf => cases hf with | intro na h1 => cases h1 with | intro nb h2 =>
          rw [h2.2.1]; intro h; cases h
      . intro hd
        cases ha : A.eval [] with
        | negInf =>
          refine Exists.intro 1 (And.intro Nat.zero_lt_one (fun w => ?_))
          cases w with | nil => left; exact ha | cons a _ => exact Fin.elim0 a
        | fin na =>
          have hne := hd [] (by rw [ha]; intro h; cases h)
          cases hb : B.eval [] with
          | negInf => exact absurd hb hne
          | fin nb =>
            refine Exists.intro (na + 1) (And.intro (Nat.succ_pos na) (fun w => ?_))
            cases w with
            | nil => right; exact Exists.intro na (Exists.intro nb (And.intro ha (And.intro hb (by omega))))
            | cons a _ => exact Fin.elim0 a
    exact Iff.intro (fun h => And.intro (hdom.mp h) hBig') (fun h => hdom.mpr h.1)
  | inr hpos =>
    have h1 := bigO_clampAut_iff A B
    have h2 := MaxPlusAutomaton.prop3_3_totalize hpos (clampAut A) (clampAut B)
    have h3 := MaxPlusAutomaton.prop3_3_det (MaxPlusAutomaton.totalizeZero (clampAut A))
      (MaxPlusAutomaton.totalizeZero (clampAut B))
    have h4 := bigO_clampAut_iff (MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero (clampAut A))) B'
    have hclampId : forall x : NMax, clamp01 (clamp01 x) = clamp01 x := by
      intro x; cases x with | negInf => rfl | fin n => cases n <;> rfl
    have hBclamp : clampAut B' = B' := by
      dsimp only [clampAut, B', MaxPlusAutomaton.detReduceB, MaxPlusAutomaton.totalizeZero]
      congr 1
      . funext p; cases p using Fin.cases with
        | zero => rfl
        | succ p' => exact hclampId _
      . funext a i j; cases i using Fin.cases with
        | zero => cases j using Fin.cases <;> rfl
        | succ i' => cases j using Fin.cases with | zero => rfl | succ j' => exact hclampId _
      . funext q; cases q using Fin.cases with
        | zero => rfl
        | succ q' => exact hclampId _
    rw [hBclamp] at h4
    constructor
    . intro hb; have ht := h2.mp (h1.mp hb)
      exact And.intro ((domSub_clampAut_iff A B).mp ht.1) (h4.mp (h3.mp ht.2))
    . intro h; exact h1.mpr (h2.mpr (And.intro ((domSub_clampAut_iff A B).mpr h.1) (h3.mpr (h4.mpr h.2))))

/-! ## Section 2: `Omega` Symbol Codec, `MProg` Combinators, and Pair Parser -/

/-- Encodes `Omega` into `Fin alpha` (`5 <= alpha`): `negInf -> 1`, `zero -> 2`, `one -> 3`, `infty -> 4`. -/
def omegaSym {alpha : Nat} (hA : 5 <= alpha) : Omega -> Fin alpha
  | .negInf => Fin.mk 1 (by omega)
  | .zero => Fin.mk 2 (by omega)
  | .one => Fin.mk 3 (by omega)
  | .infty => Fin.mk 4 (by omega)

/-- Encodes `OmegaBar` into `Fin alpha` (`5 <= alpha`) compatibly with `omegaSym (Omega.ofBar x)`. -/
def omegaBarSym {alpha : Nat} (hA : 5 <= alpha) (x : OmegaBar) : Fin alpha :=
  omegaSym hA (Omega.ofBar x)

/-- Decodes a tape symbol back to `Omega` (mapping out-of-range symbols to `.negInf`). -/
def omegaOfSym {alpha : Nat} (a : Fin alpha) : Omega :=
  match a.val with
  | 2 => .zero
  | 3 => .one
  | 4 => .infty
  | _ => .negInf

/-- `omegaOfSym (omegaSym hA x) = x`. -/
theorem omegaOfSym_omegaSym {alpha : Nat} (hA : 5 <= alpha) (x : Omega) :
    omegaOfSym (omegaSym hA x) = x := by
  cases x <;> rfl

/-- `omegaSym` is injective. -/
theorem omegaSym_inj {alpha : Nat} (hA : 5 <= alpha) {x y : Omega}
    (h : omegaSym hA x = omegaSym hA y) : x = y := by
  have := congrArg omegaOfSym h
  rw [omegaOfSym_omegaSym, omegaOfSym_omegaSym] at this; exact this

/-- `omegaBarSym` is injective. -/
theorem omegaBarSym_inj {alpha : Nat} (hA : 5 <= alpha) {x y : OmegaBar}
    (h : omegaBarSym hA x = omegaBarSym hA y) : x = y := by
  have h1 := omegaSym_inj hA h
  have := congrArg Omega.bar h1
  rw [Omega.bar_ofBar, Omega.bar_ofBar] at this; exact this

/-- Every `omegaSym` symbol is nonzero. -/
theorem omegaSym_ne_zero {alpha : Nat} (hA : 5 <= alpha) (x : Omega) :
    Not ((omegaSym hA x).val = 0) := by
  cases x <;> (intro h; cases h)

/-- Tape-level `Omega.add` combiner. -/
def omegaAddSym {alpha : Nat} (hA : 5 <= alpha) (a b : Fin alpha) : Fin alpha :=
  omegaSym hA (Omega.add (omegaOfSym a) (omegaOfSym b))

/-- Tape-level `Omega.max` combiner. -/
def omegaMaxSym {alpha : Nat} (hA : 5 <= alpha) (a b : Fin alpha) : Fin alpha :=
  omegaSym hA (Omega.max (omegaOfSym a) (omegaOfSym b))

/-- Tape-level `Omega.ofBar (Omega.bar _)` mapper. -/
def omegaBarMapSym {alpha : Nat} (hA : 5 <= alpha) (a : Fin alpha) : Fin alpha :=
  omegaSym hA (Omega.ofBar (Omega.bar (omegaOfSym a)))

/-- Tape-level `Omega.stab` mapper. -/
def omegaStabSym {alpha : Nat} (hA : 5 <= alpha) (a : Fin alpha) : Fin alpha :=
  omegaSym hA (Omega.stab (omegaOfSym a))

/-- `omegaAddSym` computes `Omega.add` on encoded symbols. -/
theorem omegaAddSym_spec {alpha : Nat} (hA : 5 <= alpha) (x y : Omega) :
    omegaAddSym hA (omegaSym hA x) (omegaSym hA y) = omegaSym hA (Omega.add x y) := by
  dsimp only [omegaAddSym]; rw [omegaOfSym_omegaSym, omegaOfSym_omegaSym]

/-- `omegaMaxSym` computes `Omega.max` on encoded symbols. -/
theorem omegaMaxSym_spec {alpha : Nat} (hA : 5 <= alpha) (x y : Omega) :
    omegaMaxSym hA (omegaSym hA x) (omegaSym hA y) = omegaSym hA (Omega.max x y) := by
  dsimp only [omegaMaxSym]; rw [omegaOfSym_omegaSym, omegaOfSym_omegaSym]

/-- `omegaBarMapSym` computes `Omega.ofBar (Omega.bar x)` on encoded symbols. -/
theorem omegaBarMapSym_spec {alpha : Nat} (hA : 5 <= alpha) (x : Omega) :
    omegaBarMapSym hA (omegaSym hA x) = omegaSym hA (Omega.ofBar (Omega.bar x)) := by
  dsimp only [omegaBarMapSym]; rw [omegaOfSym_omegaSym]

/-- `omegaStabSym` computes `Omega.stab` on encoded symbols. -/
theorem omegaStabSym_spec {alpha : Nat} (hA : 5 <= alpha) (x : Omega) :
    omegaStabSym hA (omegaSym hA x) = omegaSym hA (Omega.stab x) := by
  dsimp only [omegaStabSym]; rw [omegaOfSym_omegaSym]

/-- Iterates `body` for `i = 0 .. n - 1`, maintaining unary index `i` on `tIdx` (head at `0`)
    guided by unary limit `tLim` of length `n`. -/
def forIdx {k alpha : Nat} (hA : 3 <= alpha) (tLim tIdx : Fin k) (body : MProg k alpha) :
    MProg k alpha :=
  .seq (.write tIdx (Fin.mk 0 (by omega)))
    (forUnary tLim
      (.seq body
        (.seq (.whileSym tIdx (fun a => decide (Not (a.val = 0))) (.move tIdx .right))
          (.seq (.modify tIdx (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
            (.seq (.write tIdx (Fin.mk 0 (by omega))) (rewind tIdx))))))

/-- `forIdx` preserves determinism. -/
theorem forIdx_isDet {k alpha : Nat} (hA : 3 <= alpha) {tLim tIdx : Fin k} {body : MProg k alpha}
    (hdet : body.isDet = true) : (forIdx hA tLim tIdx body).isDet = true := by
  have hb : (MProg.seq body (.seq (.whileSym tIdx (fun a => decide (Not (a.val = 0))) (.move tIdx .right))
      (.seq (.modify tIdx (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
        (.seq (.write tIdx (Fin.mk 0 (by omega))) (rewind tIdx))))).isDet = true := by
    dsimp only [MProg.isDet, MProg.write, MProg.move]; rw [hdet, rewind_isDet]; rfl
  dsimp only [forIdx, MProg.isDet]; rw [forUnary_isDet hb]; rfl

private theorem walkToBlank_eval {k alpha S n : Nat} {t : Fin k} {st : MState k alpha}
    (hsp : st.InSpace S) (hh : st.heads t = 0) (hn : n < S) (hu : IsUnaryLen (st.tapes t) n) :
    EvalMProg S (.whileSym t (fun a => decide (Not (a.val = 0))) (.move t .right)) st (st.setHead t n) := by
  have haux : forall (rem i : Nat) (s : MState k alpha), i + rem = n -> s.InSpace S ->
      s.heads t = i -> s.tapes t = st.tapes t ->
      EvalMProg S (.whileSym t (fun a => decide (Not (a.val = 0))) (.move t .right)) s (s.setHead t n) := by
    intro rem; induction rem with
    | zero =>
      intro i s hi hs hhi htp; have hie : i = n := (by omega); subst hie
      have hp : decide (Not ((s.read t).val = 0)) = false :=
        decide_eq_false (fun h => h (by dsimp only [MState.read]; rw [hhi, htp]; exact hu.2))
      have heq : s.setHead t i = s := by rw [<- hhi, s.setHead_same t]
      rw [heq]; exact EvalMProg.whileSymDone hs hp
    | succ rem ih =>
      intro i s hi hs hhi htp
      have hilt : i < n := by omega
      have hp : decide (Not ((s.read t).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhi, htp]; exact hu.1 i hilt)
      have hm := EvalMProg.move (t := t) (mv := .right) hs (by dsimp only [applyMove]; omega)
      have hrest := ih (i + 1) (s.move t .right) (by omega) (evalMProg_inSpace hm).2
        (by dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl, hhi]) htp
      have heq : (s.move t .right).setHead t n = s.setHead t n := by
        dsimp only [MState.move, MState.setHead]; congr 1; funext t'
        by_cases ht : t' = t
        . subst ht; simp only [ite_true]
        . simp only [ite_eq_right ht]
      rw [heq] at hrest; exact EvalMProg.whileSymStep hs hp hm hrest
  exact haux n 0 st (Nat.zero_add n) hsp hh rfl

private theorem incUnaryTape_eval {k alpha S i : Nat} (hA : 3 <= alpha) {t : Fin k} {st : MState k alpha}
    (hsp : st.InSpace S) (hh : st.heads t = 0) (hi : i + 1 < S) (hu : IsUnaryLen (st.tapes t) i) :
    let f' := fun j => if j = i then Fin.mk 1 (by omega) else if j = i + 1 then Fin.mk 0 (by omega) else st.tapes t j
    EvalMProg S (.seq (.whileSym t (fun a => decide (Not (a.val = 0))) (.move t .right))
        (.seq (.modify t (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
          (.seq (.write t (Fin.mk 0 (by omega))) (rewind t))))
      st (st.setTape t f') /\ IsUnaryLen f' (i + 1) := by
  let f' := fun j => if j = i then Fin.mk 1 (by omega) else if j = i + 1 then Fin.mk 0 (by omega) else st.tapes t j
  have h1 := walkToBlank_eval hsp hh (by omega) hu
  have hsp1 := (evalMProg_inSpace h1).2
  have h2 := EvalMProg.modify (t := t) (w := fun _ => Fin.mk 1 (by omega)) (mv := fun _ => .right) hsp1
    (by dsimp only [MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
  have hsp2 := (evalMProg_inSpace h2).2
  have h3 := EvalMProg.write (t := t) (v := Fin.mk 0 (by omega)) hsp2
  have h4 := rewind_eval (t := t) (evalMProg_inSpace h3).2
  have hend : ((((st.setHead t i).stepTape t (Fin.mk 1 (by omega)) .right).write t
      (Fin.mk 0 (by omega))).setHead t 0) = st.setTape t f' := by
    dsimp only [MState.stepTape, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]
    congr 1
    . funext t'; by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl, hh]
      . simp only [ite_eq_right ht]
    . funext t'; by_cases ht : t' = t
      . subst ht; simp only [ite_true]; funext j; dsimp only [f']
        by_cases hj1 : j = i + 1
        . rw [hj1, writeTape_self, ite_eq_right (by omega), ite_eq_left rfl]
        . rw [writeTape_ne _ _ hj1]
          by_cases hj0 : j = i
          . rw [hj0, writeTape_self, ite_eq_left rfl]
          . rw [writeTape_ne _ _ hj0, ite_eq_right hj0, ite_eq_right hj1]
      . simp only [ite_eq_right ht]
  rw [hend] at h4
  have hu' : IsUnaryLen f' (i + 1) := by
    refine And.intro (fun j hj => ?_) (by dsimp only [f']; rw [ite_eq_right (by omega), ite_eq_left rfl])
    dsimp only [f']
    by_cases hji : j = i
    . rw [ite_eq_left hji]; intro h; cases h
    . rw [ite_eq_right hji, ite_eq_right (by omega)]; exact hu.1 j (by omega)
  exact And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq h3 h4))) hu'

/-- Big-step specification of `forIdx` parameterized by an indexed invariant `R : Nat -> MState k alpha -> Prop`
    that is independent of `tLim`'s head and `tIdx`'s tape contents. -/
theorem forIdx_eval {k alpha S n : Nat} (hA : 3 <= alpha) {tLim tIdx : Fin k} {body : MProg k alpha}
    {R : Nat -> MState k alpha -> Prop} {st : MState k alpha}
    (hne : Not (tLim = tIdx)) (hsp : st.InSpace S)
    (hhL : st.heads tLim = 0) (hhI : st.heads tIdx = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hR0 : R 0 st)
    (hIndep : forall i s1 s2,
      (forall t, Not (t = tIdx) -> s1.tapes t = s2.tapes t) ->
      (forall t, Not (t = tLim) -> s1.heads t = s2.heads t) ->
      R i s1 -> R i s2)
    (hStep : forall i s, i < n -> s.InSpace S -> s.heads tLim = i -> s.tapes tLim = st.tapes tLim ->
      s.heads tIdx = 0 -> IsUnaryLen (s.tapes tIdx) i -> R i s ->
      exists s' : MState k alpha, EvalMProg S body s s' /\ R (i + 1) s' /\
        s'.heads tLim = i /\ s'.tapes tLim = st.tapes tLim /\
        s'.heads tIdx = 0 /\ s'.tapes tIdx = s.tapes tIdx) :
    exists stEnd : MState k alpha,
      EvalMProg S (forIdx hA tLim tIdx body) st stEnd /\ R n stEnd /\
      stEnd.heads tLim = 0 /\ stEnd.tapes tLim = st.tapes tLim /\
      stEnd.heads tIdx = 0 := by
  have hwr0 := EvalMProg.write (t := tIdx) (v := Fin.mk 0 (by omega)) hsp
  have hsp0 := (evalMProg_inSpace hwr0).2
  have huI0 : IsUnaryLen ((st.write tIdx (Fin.mk 0 (by omega))).tapes tIdx) 0 :=
    And.intro (fun _ hj => by omega) (by dsimp only [MState.write]; rw [ite_eq_left rfl, hhI, writeTape_self])
  have htpL0 : (st.write tIdx (Fin.mk 0 (by omega))).tapes tLim = st.tapes tLim := by
    dsimp only [MState.write]; exact ite_eq_right hne
  have hR0' : R 0 (st.write tIdx (Fin.mk 0 (by omega))) := hIndep 0 st _
    (fun t ht => by dsimp only [MState.write]; exact (ite_eq_right ht).symm) (fun _ _ => rfl) hR0
  have hloop : forall (rem i : Nat) (s : MState k alpha), i + rem = n ->
      s.InSpace S -> s.heads tLim = i -> s.tapes tLim = st.tapes tLim ->
      s.heads tIdx = 0 -> IsUnaryLen (s.tapes tIdx) i -> R i s ->
      exists sEnd : MState k alpha,
        EvalMProg S (.whileSym tLim (fun a => decide (Not (a.val = 0)))
          (.seq (.seq body (.seq (.whileSym tIdx (fun a => decide (Not (a.val = 0))) (.move tIdx .right))
            (.seq (.modify tIdx (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
              (.seq (.write tIdx (Fin.mk 0 (by omega))) (rewind tIdx))))) (.move tLim .right)))
          s sEnd /\ R n sEnd /\ sEnd.tapes tLim = st.tapes tLim /\ sEnd.heads tIdx = 0 := by
    intro rem; induction rem with
    | zero =>
      intro i s hi hs hhLi htpL hhIi _ hRi
      have hie : i = n := (by omega); subst hie
      have hp : decide (Not ((s.read tLim).val = 0)) = false :=
        decide_eq_false (fun h => h (by dsimp only [MState.read]; rw [hhLi, htpL]; exact hu.2))
      exact Exists.intro s (And.intro (EvalMProg.whileSymDone hs hp) (And.intro hRi (And.intro htpL hhIi)))
    | succ rem ih =>
      intro i s hi hs hhLi htpL hhIi huIi hRi
      have hilt : i < n := by omega
      have hp : decide (Not ((s.read tLim).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhLi, htpL]; exact hu.1 i hilt)
      cases hStep i s hilt hs hhLi htpL hhIi huIi hRi with | intro s1 hs1 =>
      have hsp1 := (evalMProg_inSpace hs1.1).2
      have hu1 : IsUnaryLen (s1.tapes tIdx) i := by rw [hs1.2.2.2.2.2]; exact huIi
      have hinc := incUnaryTape_eval hA (t := tIdx) hsp1 hs1.2.2.2.2.1 (by omega) hu1
      have hsp2 := (evalMProg_inSpace hinc.1).2
      have hmv := EvalMProg.move (t := tLim) (mv := .right) hsp2
        (by dsimp only [MState.setTape, applyMove]; rw [hs1.2.2.1]; omega)
      have hsp3 := (evalMProg_inSpace hmv).2
      let f' : Nat -> Fin alpha := fun j =>
        if j = i then Fin.mk 1 (by omega) else if j = i + 1 then Fin.mk 0 (by omega) else s1.tapes tIdx j
      have hRnext : R (i + 1) ((s1.setTape tIdx f').move tLim .right) := hIndep (i + 1) s1 _
        (fun t ht => by dsimp only [MState.move, MState.setTape]; exact (ite_eq_right ht).symm)
        (fun t ht => by dsimp only [MState.move, MState.setTape]; exact (ite_eq_right ht).symm) hs1.2.1
      have htpL3 : ((s1.setTape tIdx f').move tLim .right).tapes tLim = st.tapes tLim := by
        dsimp only [MState.move, MState.setTape]; rw [ite_eq_right hne]; exact hs1.2.2.2.1
      have hhL3 : ((s1.setTape tIdx f').move tLim .right).heads tLim = i + 1 := by
        dsimp only [MState.move, MState.setTape, applyMove]; rw [ite_eq_left rfl, hs1.2.2.1]
      have hhI3 : ((s1.setTape tIdx f').move tLim .right).heads tIdx = 0 := by
        dsimp only [MState.move, MState.setTape]; rw [ite_eq_right (fun h => hne h.symm)]; exact hs1.2.2.2.2.1
      have huI3 : IsUnaryLen (((s1.setTape tIdx f').move tLim .right).tapes tIdx) (i + 1) := by
        dsimp only [MState.move, MState.setTape]; rw [ite_eq_left rfl]; exact hinc.2
      cases ih (i + 1) ((s1.setTape tIdx f').move tLim .right) (by omega) hsp3 hhL3 htpL3 hhI3 huI3 hRnext with
      | intro sEnd hsEnd =>
      exact Exists.intro sEnd (And.intro
        (EvalMProg.whileSymStep hs hp (EvalMProg.seq (EvalMProg.seq hs1.1 hinc.1) hmv) hsEnd.1)
        hsEnd.2)
  cases hloop n 0 _ (Nat.zero_add n) hsp0 hhL htpL0 hhI huI0 hR0' with | intro sEnd hsEnd =>
  have hrew := rewind_eval (t := tLim) (evalMProg_inSpace hsEnd.1).2
  have hRfin : R n (sEnd.setHead tLim 0) := hIndep n sEnd _
    (fun _ _ => rfl) (fun t ht => by dsimp only [MState.setHead]; exact (ite_eq_right ht).symm) hsEnd.2.1
  refine Exists.intro (sEnd.setHead tLim 0) (And.intro (EvalMProg.seq hwr0 (EvalMProg.seq hsEnd.1 hrew))
    (And.intro hRfin (And.intro (MState.setHead_heads_self _ _ _) (And.intro hsEnd.2.2.1 ?_))))
  rw [MState.setHead_heads_ne _ _ (fun h => hne h.symm)]; exact hsEnd.2.2.2

/-- Nondeterministically chooses an index `i < n` (guided by unary `tLim` of length `n`),
    writing unary `i` onto `tDst` and setting `tOk := true` (or `tOk := false` if `n = 0` or aborted). -/
def nondetChooseIdx {k alpha : Nat} (hA : 3 <= alpha) (tLim tDst tOk : Fin k) : MProg k alpha :=
  .seq (.write tOk (boolSym hA false))
    (.seq (.whileSym tLim (fun a => decide (Not (a.val = 0)))
            (.choose
              (.seq (.write tOk (boolSym hA true))
                    (.whileSym tLim (fun a => decide (Not (a.val = 0))) (.move tLim .right)))
              (.seq (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
                    (.move tLim .right))))
      (.seq (.write tDst (Fin.mk 0 (by omega)))
        (.seq (rewind tLim) (rewind tDst))))

/-- Soundness of `nondetChooseIdx`: any run ending with `tOk = true` yields a valid index `i < n`
    in unary on `tDst` while leaving all tapes other than `tDst` and `tOk` untouched. -/
theorem nondetChooseIdx_sound {k alpha S n : Nat} (hA : 3 <= alpha)
    {tLim tDst tOk : Fin k} {st stEnd : MState k alpha}
    (hLD : Not (tLim = tDst)) (hLO : Not (tLim = tOk)) (hDO : Not (tDst = tOk))
    (hhL : st.heads tLim = 0) (hhD : st.heads tDst = 0)
    (_hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hev : EvalMProg S (nondetChooseIdx hA tLim tDst tOk) st stEnd) :
    stEnd.heads tLim = 0 /\ stEnd.heads tDst = 0 /\
    (forall t, Not (t = tLim) -> Not (t = tDst) -> stEnd.heads t = st.heads t) /\
    (forall t, Not (t = tDst) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) /\
    (stEnd.read tOk = boolSym hA true -> exists i : Nat, i < n /\ IsUnaryLen (stEnd.tapes tDst) i) := by
  let walkP : MProg k alpha := .whileSym tLim (fun a => decide (Not (a.val = 0))) (.move tLim .right)
  let loopP : MProg k alpha := .whileSym tLim (fun a => decide (Not (a.val = 0)))
    (.choose (.seq (.write tOk (boolSym hA true)) walkP)
      (.seq (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)) (.move tLim .right)))
  have hwalkInv : forall (p : MProg k alpha) (s1 s2 : MState k alpha), EvalMProg S p s1 s2 -> p = walkP ->
      s2.heads tDst = s1.heads tDst /\
      (forall t, Not (t = tLim) -> s2.heads t = s1.heads t) /\ s2.tapes = s1.tapes /\
      (s2.read tLim).val = 0 := by
    intro p s1 s2 hw; induction hw with
    | @whileSymDone t' pr' _ s1' _ h0 =>
      intro heq; dsimp only [walkP] at heq; injection heq with ht hp _; subst ht; subst hp
      exact And.intro rfl (And.intro (fun _ _ => rfl)
        (And.intro rfl (Classical.byContradiction (of_decide_eq_false h0))))
    | @whileSymStep t' pr' b' s1' sM' s2' hsp _ hB _ _ ihR =>
      intro heq; dsimp only [walkP] at heq; injection heq with ht hp hb
      subst t'; subst pr'; subst b'
      have hm := evalMProg_det (p := .move tLim .right) rfl hB
        (EvalMProg.move hsp (by cases hB with | modify _ hlt => exact hlt))
      subst hm; have hr := ihR rfl
      refine And.intro (hr.1.trans (by dsimp only [MState.move]; exact ite_eq_right (fun h => hLD h.symm)))
        (And.intro (fun t ht => (hr.2.1 t ht).trans (by dsimp only [MState.move]; exact ite_eq_right ht))
          (And.intro hr.2.2.1 hr.2.2.2))
    | skip _ | modify _ _ | seq _ _ | branchSym _ _ | condStartZero _ _ _ | condStartPos _ _ _
    | whilePosDone _ _ | whilePosStep _ _ _ _ | chooseLeft _ _ | chooseRight _ _ =>
      intro heq; dsimp only [walkP] at heq; cases heq
  have hloopInv : forall (p : MProg k alpha) (s1 s2 : MState k alpha), EvalMProg S p s1 s2 -> p = loopP ->
      forall i, i <= n -> s1.heads tLim = i -> s1.heads tDst = i -> s1.tapes tLim = st.tapes tLim ->
      (forall j, j < i -> Not ((s1.tapes tDst j).val = 0)) -> s1.read tOk = boolSym hA false ->
      (forall t, Not (t = tLim) -> Not (t = tDst) -> s2.heads t = s1.heads t) /\
      (forall t, Not (t = tDst) -> Not (t = tOk) -> s2.tapes t = s1.tapes t) /\
      (s2.read tOk = boolSym hA true ->
        s2.heads tDst < n /\ forall j, j < s2.heads tDst -> Not ((s2.tapes tDst j).val = 0)) := by
    intro p s1 s2 hl; induction hl with
    | @whileSymDone t' _ _ s1' _ _ =>
      intro heq i _ _ _ _ _ hf
      refine And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ _ => rfl) (fun hok => by
        rw [hf] at hok; exact False.elim (boolSym_ne_false hA hok.symm)))
    | @whileSymStep t' pr' b' s1' sM' s2' hsp hpr hB hRest _ ihR =>
      intro heq i hle hhL1 hhD1 htpL hnz hf
      dsimp only [loopP] at heq; injection heq with ht hpred hb
      subst t'; subst pr'; subst b'
      have hilt : i < n := by
        have hnz' := of_decide_eq_true hpr
        dsimp only [MState.read] at hnz'; rw [hhL1, htpL] at hnz'
        cases Nat.eq_or_lt_of_le hle with
        | inl he => rw [he] at hnz'; exact absurd hu.2 hnz'
        | inr hlt => exact hlt
      cases hB with
      | chooseLeft _ hseq =>
        cases hseq with | @seq _ _ _ sW _ hwr hwk =>
        have hwrEq := evalMProg_det (p := .write tOk (boolSym hA true)) rfl hwr (EvalMProg.write hsp)
        subst hwrEq
        have hwkI := hwalkInv walkP _ sM' hwk rfl
        have hdone : s2' = sM' := by
          cases hRest with
          | whileSymDone _ _ => rfl
          | whileSymStep _ hpt _ _ => exact False.elim (of_decide_eq_true hpt hwkI.2.2.2)
        subst hdone
        refine And.intro (fun t htL _ => hwkI.2.1 t htL)
          (And.intro (fun t _ htO => by rw [hwkI.2.2.1]; dsimp only [MState.write]; exact ite_eq_right htO)
            (fun _ => ?_))
        rw [hwkI.1, hwkI.2.2.1]; dsimp only [MState.write]; rw [hhD1]
        refine And.intro hilt (fun j hj => ?_)
        rw [ite_eq_right hDO]; exact hnz j hj
      | chooseRight _ hseq =>
        cases hseq with | @seq _ _ _ sD _ hmod hmv =>
        have hmodEq := evalMProg_det (p := .modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)) rfl hmod
          (EvalMProg.modify hsp (by cases hmod with | modify _ hlt => exact hlt))
        subst hmodEq
        have hmvEq := evalMProg_det (p := .move tLim .right) rfl hmv
          (EvalMProg.move (evalMProg_inSpace hmod).2 (by cases hmv with | modify _ hlt => exact hlt))
        subst hmvEq
        have hhLM : ((s1'.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).heads tLim = i + 1 := by
          dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
          rw [ite_eq_left rfl, ite_eq_right hLD, hhL1]
        have hhDM : ((s1'.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).heads tDst = i + 1 := by
          dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
          rw [ite_eq_right (fun h => hLD h.symm), ite_eq_left rfl, hhD1]
        have htpLM :
            ((s1'.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).tapes tLim = st.tapes tLim := by
          dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_right hLD]; exact htpL
        have hnzM : forall j, j < i + 1 ->
            Not ((((s1'.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).tapes tDst j).val = 0) := by
          intro j hj; dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_left rfl, hhD1]
          by_cases hji : j = i
          . rw [hji, writeTape_self]; intro h; cases h
          . rw [writeTape_ne _ _ hji]; exact hnz j (by omega)
        have hflM :
            ((s1'.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).read tOk = boolSym hA false := by
          dsimp only [MState.read, MState.move, MState.stepTape, MState.write]
          rw [ite_eq_right (fun h => hDO h.symm), ite_eq_right (fun h => hLO h.symm),
              ite_eq_right (fun h => hDO h.symm)]; exact hf
        have hrec := ihR rfl (i + 1) (by omega) hhLM hhDM htpLM hnzM hflM
        refine And.intro (fun t htL htD => (hrec.1 t htL htD).trans (by
          dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_right htL, ite_eq_right htD]))
          (And.intro (fun t htD htO => (hrec.2.1 t htD htO).trans (by
            dsimp only [MState.move, MState.stepTape, MState.write]; exact ite_eq_right htD)) hrec.2.2)
    | skip _ | modify _ _ | seq _ _ | branchSym _ _ | condStartZero _ _ _ | condStartPos _ _ _
    | whilePosDone _ _ | whilePosStep _ _ _ _ | chooseLeft _ _ | chooseRight _ _ =>
      intro heq; dsimp only [loopP] at heq; cases heq
  cases hev with | @seq _ _ _ s0 _ hinit hrest1 =>
  have hinitEq := evalMProg_det (p := .write tOk (boolSym hA false)) rfl hinit
    (EvalMProg.write (evalMProg_inSpace hinit).1)
  subst hinitEq
  cases hrest1 with | @seq _ _ _ sL _ hL hrest2 =>
  cases hrest2 with | @seq _ _ _ sZ _ hZ hrest3 =>
  cases hrest3 with | @seq _ _ _ sR1 _ hR1 hR2 =>
  have hZEq := evalMProg_det (p := .write tDst (Fin.mk 0 (by omega))) rfl hZ (EvalMProg.write (evalMProg_inSpace hZ).1)
  subst hZEq
  have hR1Eq := evalMProg_det (rewind_isDet tLim) hR1 (rewind_eval (evalMProg_inSpace hZ).2)
  subst hR1Eq
  have hR2Eq := evalMProg_det (rewind_isDet tDst) hR2 (rewind_eval (evalMProg_inSpace hR1).2)
  subst hR2Eq
  have hInv := hloopInv loopP _ sL hL rfl 0 (Nat.zero_le n) hhL hhD
    (by dsimp only [MState.write]; exact ite_eq_right hLO) (fun _ hj => by omega)
    (by dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self])
  refine And.intro (by dsimp only [MState.setHead, MState.write]; rw [ite_eq_right hLD, ite_eq_left rfl])
    (And.intro (by dsimp only [MState.setHead]; exact ite_eq_left rfl) (And.intro (fun t htL htD => ?_)
      (And.intro (fun t htD htO => ?_) (fun hok => ?_))))
  . dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htD, ite_eq_right htL]; exact hInv.1 t htL htD
  . dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htD, hInv.2.1 t htD htO]
    dsimp only [MState.write]; exact ite_eq_right htO
  . have hok' : sL.read tOk = boolSym hA true := by
      dsimp only [MState.read, MState.setHead, MState.write] at hok
      rw [ite_eq_right (fun h => hDO h.symm), ite_eq_right (fun h => hDO h.symm),
          ite_eq_right (fun h => hLO h.symm)] at hok; exact hok
    have hs := hInv.2.2 hok'
    refine Exists.intro (sL.heads tDst) (And.intro hs.1 (And.intro (fun j hj => ?_) ?_))
    . dsimp only [MState.setHead, MState.write]; rw [ite_eq_left rfl, writeTape_ne _ _ (by omega)]; exact hs.2 j hj
    . dsimp only [MState.setHead, MState.write]; rw [ite_eq_left rfl, writeTape_self]

/-- Completeness of `nondetChooseIdx`: every index `i < n` is realized by a valid run setting
    `tOk = true` and writing unary `i` onto `tDst`. -/
theorem nondetChooseIdx_complete {k alpha S n i : Nat} (hA : 3 <= alpha)
    {tLim tDst tOk : Fin k} {st : MState k alpha}
    (hLD : Not (tLim = tDst)) (hLO : Not (tLim = tOk)) (hDO : Not (tDst = tOk))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhD : st.heads tDst = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) (hi : i < n) :
    exists stEnd : MState k alpha,
      EvalMProg S (nondetChooseIdx hA tLim tDst tOk) st stEnd /\
      stEnd.read tOk = boolSym hA true /\ IsUnaryLen (stEnd.tapes tDst) i /\
      stEnd.heads tLim = 0 /\ stEnd.heads tDst = 0 /\
      (forall t, Not (t = tLim) -> Not (t = tDst) -> stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tDst) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) := by
  let walkP : MProg k alpha := .whileSym tLim (fun a => decide (Not (a.val = 0))) (.move tLim .right)
  let loopP : MProg k alpha := .whileSym tLim (fun a => decide (Not (a.val = 0)))
    (.choose (.seq (.write tOk (boolSym hA true)) walkP)
      (.seq (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)) (.move tLim .right)))
  have hwalkFrom : forall (rem j : Nat) (s : MState k alpha), j + rem = n -> s.InSpace S ->
      s.heads tLim = j -> s.tapes tLim = st.tapes tLim ->
      EvalMProg S walkP s (s.setHead tLim n) := by
    intro rem; induction rem with
    | zero =>
      intro j s hj hs hhj htp; have hje : j = n := (by omega); subst hje
      have heq : s.setHead tLim j = s := by rw [<- hhj, s.setHead_same tLim]
      rw [heq]; exact EvalMProg.whileSymDone hs (decide_eq_false (fun h => h (by
        dsimp only [MState.read]; rw [hhj, htp]; exact hu.2)))
    | succ rem ih =>
      intro j s hj hs hhj htp
      have hp : decide (Not ((s.read tLim).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhj, htp]; exact hu.1 j (by omega))
      have hm := EvalMProg.move (t := tLim) (mv := .right) hs (by dsimp only [applyMove]; omega)
      have hrest := ih (j + 1) _ (by omega) (evalMProg_inSpace hm).2
        (by dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl, hhj]) htp
      have heq : (s.move tLim .right).setHead tLim n = s.setHead tLim n := by
        dsimp only [MState.move, MState.setHead]; congr 1; funext t'; by_cases ht : t' = tLim
        . subst ht; simp only [ite_true]
        . simp only [ite_eq_right ht]
      rw [heq] at hrest; exact EvalMProg.whileSymStep hs hp hm hrest
  have hrun : forall (rem j : Nat) (s : MState k alpha), j + rem = i -> s.InSpace S ->
      s.heads tLim = j -> s.heads tDst = j -> s.tapes tLim = st.tapes tLim ->
      (forall r, r < j -> Not ((s.tapes tDst r).val = 0)) ->
      exists sL : MState k alpha, EvalMProg S loopP s sL /\
        sL.read tOk = boolSym hA true /\ sL.heads tDst = i /\
        (forall r, r < i -> Not ((sL.tapes tDst r).val = 0)) /\
        (forall t, Not (t = tLim) -> Not (t = tDst) -> sL.heads t = s.heads t) /\
        (forall t, Not (t = tDst) -> Not (t = tOk) -> sL.tapes t = s.tapes t) := by
    intro rem; induction rem with
    | zero =>
      intro j s hj hs hhLj hhDj htpL hnz; have hje : j = i := (by omega); subst hje
      have hp : decide (Not ((s.read tLim).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhLj, htpL]; exact hu.1 j hi)
      have hwr := EvalMProg.write (t := tOk) (v := boolSym hA true) hs
      have hwk := hwalkFrom (n - j) j _ (by omega) (evalMProg_inSpace hwr).2 hhLj
        (by dsimp only [MState.write]; rw [ite_eq_right hLO]; exact htpL)
      have hdone := EvalMProg.whileSymDone (t := tLim)
        (pred := fun a => decide (Not (a.val = 0)))
        (body := .choose (.seq (.write tOk (boolSym hA true)) walkP)
          (.seq (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)) (.move tLim .right)))
        (evalMProg_inSpace hwk).2 (decide_eq_false (fun h => h (by
          dsimp only [MState.read, MState.setHead, MState.write]
          rw [ite_eq_left rfl, ite_eq_right hLO, htpL]; exact hu.2)))
      refine Exists.intro ((s.write tOk (boolSym hA true)).setHead tLim n)
        (And.intro (EvalMProg.whileSymStep hs hp (EvalMProg.chooseLeft hs (EvalMProg.seq hwr hwk)) hdone)
          (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      . dsimp only [MState.read, MState.setHead, MState.write]
        rw [ite_eq_left rfl, ite_eq_right (fun h => hLO h.symm), writeTape_self]
      . dsimp only [MState.setHead, MState.write]; rw [ite_eq_right (fun h => hLD h.symm)]; exact hhDj
      . intro r hr; dsimp only [MState.setHead, MState.write]; rw [ite_eq_right hDO]; exact hnz r hr
      . intro t htL _; dsimp only [MState.setHead, MState.write]; exact ite_eq_right htL
      . intro t _ htO; dsimp only [MState.setHead, MState.write]; exact ite_eq_right htO
    | succ rem ih =>
      intro j s hj hs hhLj hhDj htpL hnz
      have hp : decide (Not ((s.read tLim).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhLj, htpL]; exact hu.1 j (by omega))
      have hmod := EvalMProg.modify (t := tDst) (w := fun _ => Fin.mk 1 (by omega)) (mv := fun _ => .right)
        hs (by dsimp only [applyMove]; omega)
      have hmv := EvalMProg.move (t := tLim) (mv := .right) (evalMProg_inSpace hmod).2
        (by dsimp only [MState.stepTape, MState.move, MState.write, applyMove]; rw [ite_eq_right hLD, hhLj]; omega)
      have hnz' : forall r, r < j + 1 ->
          Not ((((s.stepTape tDst (Fin.mk 1 (by omega)) .right).move tLim .right).tapes tDst r).val = 0) := by
        intro r hr; dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_left rfl, hhDj]
        by_cases hrj : r = j
        . rw [hrj, writeTape_self]; intro h; cases h
        . rw [writeTape_ne _ _ hrj]; exact hnz r (by omega)
      cases ih (j + 1) _ (by omega) (evalMProg_inSpace hmv).2
        (by dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
            rw [ite_eq_left rfl, ite_eq_right hLD, hhLj])
        (by dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
            rw [ite_eq_right (fun h => hLD h.symm), ite_eq_left rfl, hhDj])
        (by dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_right hLD]; exact htpL)
        hnz' with | intro sL hsL =>
      refine Exists.intro sL (And.intro
        (EvalMProg.whileSymStep hs hp (EvalMProg.chooseRight hs (EvalMProg.seq hmod hmv)) hsL.1)
        (And.intro hsL.2.1 (And.intro hsL.2.2.1 (And.intro hsL.2.2.2.1
          (And.intro (fun t htL htD => (hsL.2.2.2.2.1 t htL htD).trans (by
            dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_right htL, ite_eq_right htD]))
            (fun t htD htO => (hsL.2.2.2.2.2 t htD htO).trans (by
              dsimp only [MState.move, MState.stepTape, MState.write]; exact ite_eq_right htD)))))))
  have hinit := EvalMProg.write (t := tOk) (v := boolSym hA false) hsp
  cases hrun i 0 _ (Nat.zero_add i) (evalMProg_inSpace hinit).2 hhL hhD
    (by dsimp only [MState.write]; exact ite_eq_right hLO) (fun _ hr => by omega) with | intro sL hsL =>
  have hZ := EvalMProg.write (t := tDst) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hsL.1).2
  have hR1 := rewind_eval (t := tLim) (evalMProg_inSpace hZ).2
  have hR2 := rewind_eval (t := tDst) (evalMProg_inSpace hR1).2
  refine Exists.intro _
    (And.intro (EvalMProg.seq hinit (EvalMProg.seq hsL.1 (EvalMProg.seq hZ (EvalMProg.seq hR1 hR2))))
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . dsimp only [MState.read, MState.setHead, MState.write]
    rw [ite_eq_right (fun h => hDO h.symm), ite_eq_right (fun h => hDO h.symm),
        ite_eq_right (fun h => hLO h.symm)]; exact hsL.2.1
  . refine And.intro (fun r hr => ?_) ?_
    . dsimp only [MState.setHead, MState.write]; rw [ite_eq_left rfl, hsL.2.2.1, writeTape_ne _ _ (by omega)]
      exact hsL.2.2.2.1 r hr
    . dsimp only [MState.setHead, MState.write]; rw [ite_eq_left rfl, hsL.2.2.1, writeTape_self]
  . dsimp only [MState.setHead, MState.write]; rw [ite_eq_right hLD, ite_eq_left rfl]
  . dsimp only [MState.setHead]; exact ite_eq_left rfl
  . intro t htL htD; dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htD, ite_eq_right htL]
    exact hsL.2.2.2.2.1 t htL htD
  . intro t htD htO; dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htD]
    exact (hsL.2.2.2.2.2 t htD htO).trans (by dsimp only [MState.write]; exact ite_eq_right htO)

/-- Predicate capturing that a tape tuple faithfully holds the parsed unary sizes and flat
    row-major `OmegaBar` arrays of `(A, B)` with all heads rewound to `0`. -/
structure ParsedPairTapes {k alpha : Nat} (hA : 5 <= alpha)
    (tSig tQA tQB tInitA tFinalA tTransA tInitB tFinalB tTransB : Fin k)
    (P : MaxPlusPair) (st : MState k alpha) : Prop where
  -- Heads of all 9 parsed tapes are at `0`.
  hHeads : st.heads tSig = 0 /\ st.heads tQA = 0 /\ st.heads tQB = 0 /\
    st.heads tInitA = 0 /\ st.heads tFinalA = 0 /\ st.heads tTransA = 0 /\
    st.heads tInitB = 0 /\ st.heads tFinalB = 0 /\ st.heads tTransB = 0
  -- Unary size `sigmaSize`.
  hSig : IsUnaryLen (st.tapes tSig) P.sigmaSize
  -- Unary size `qASize`.
  hQA : IsUnaryLen (st.tapes tQA) P.qASize
  -- Unary size `qBSize`.
  hQB : IsUnaryLen (st.tapes tQB) P.qBSize
  -- `bar(A.init p)` at cell `p`.
  hInitA : forall p : Fin P.qASize, st.tapes tInitA p.val = omegaBarSym hA (NMax.bar (P.autA.init p))
  -- `bar(A.final q)` at cell `q`.
  hFinalA : forall q : Fin P.qASize, st.tapes tFinalA q.val = omegaBarSym hA (NMax.bar (P.autA.final q))
  -- `bar(A.trans a p q)` at cell `(a * qA + p) * qA + q`.
  hTransA : forall (a : Fin P.sigmaSize) (p q : Fin P.qASize),
    st.tapes tTransA ((a.val * P.qASize + p.val) * P.qASize + q.val) =
      omegaBarSym hA (NMax.bar (P.autA.trans a p q))
  -- `bar(B.init i)` at cell `i`.
  hInitB : forall i : Fin P.qBSize, st.tapes tInitB i.val = omegaBarSym hA (NMax.bar (P.autB.init i))
  -- `bar(B.final j)` at cell `j`.
  hFinalB : forall j : Fin P.qBSize, st.tapes tFinalB j.val = omegaBarSym hA (NMax.bar (P.autB.final j))
  -- `bar(B.trans a i j)` at cell `(a * qB + i) * qB + j`.
  hTransB : forall (a : Fin P.sigmaSize) (i j : Fin P.qBSize),
    st.tapes tTransB ((a.val * P.qBSize + i.val) * P.qBSize + j.val) =
      omegaBarSym hA (NMax.bar (P.autB.trans a i j))


end PNP.DaviaudPT25
