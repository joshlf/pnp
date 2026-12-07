/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schöning (1983) Low and High Hierarchies Within `NP`: Core Oracle Foundation

This module establishes the concrete clocked polynomial-time oracle machine foundation and the
structural hierarchy theorems from Sections 2–3 of Uwe Schöning,
*"A low and a high hierarchy within NP"*, *Journal of Computer and System Sciences* **27**(1):14–28
(August 1983), `doi:10.1016/0022-0000(83)90027-2`.

## Main Components

1. **Words, Languages, Self-Delimiting Pairing, and Polynomial Bounds (Section 1):**
   Binary words `Word := List Bool`, total oracles `Oracle := Word → Bool`, Boolean language
   combinators (`compLang`, `unionLang`, `interLang`, `diffLang`, `disjointUnionLang`), bitwise
   `xorWord`, 2-bit-escaped self-delimiting pairing (`pairWord` / `unpairWord` / `fstWord` /
   `sndWord`), self-delimiting word lists (`packList`), and explicit monotone `PolyBound`s closed
   under addition, multiplication, and composition.
2. **Concrete Clocked Oracle Transducers (`OracleProg`, `runProg`) (Section 2):**
   A countable syntactic language of clocked oracle word transducers with exact total step-count,
   peak-width, and query-trace operational semantics (`ProgResult`, `runProg`). Core resource
   invariants prove `1 ≤ steps`, `|val| ≤ steps`, `∀ q ∈ queries, |q| ≤ steps`,
   `queries.length ≤ steps`, oracle-free invariance (`runProg_oracleFree_eq`), and exact
   query-trace extensionality (`runProg_oracle_congr`).
3. **Relativized Polynomial Hierarchy and Low/High Hierarchies (Section 3):**
   Uniformly clocked oracle classes `InPOracle` (`P^A`), `InNPOracle` (`NP^A`), `InCoNPOracle`
   (`co-NP^A`), the inductive relativized polynomial hierarchy `InSigmaP k A` (`Σ_k^{P,A}`),
   `InPiP k A` (`Π_k^{P,A}`), `InPHOracle A` (`PH^A`), polynomial-time many-one (`≤_m^p`) and
   Turing (`≤_T^p`) reducibilities, and Schöning's low and high hierarchies inside `NP`:
   `LowLevel k` (`L_k`), `HighLevel k` (`H_k`), `LowHierarchy` (`LH`), and `HighHierarchy` (`HH`).
4. **Parameterized Oracle Inlining and Query-Table Compilation (Section 4):**
   Syntactic parameterized oracle inlining `inlineOracleCtx`, query-predicate verification
   `allQueriesOkCtx`, finite-table lookup programs (`tableLookupProg`, `tableHasKeyProg`,
   `tableVerifyProg`), and finite-variation oracle patching (`patchOracleProg`).
5. **Schöning's Structural Hierarchy Theorems (Section 5):**
   - Monotonicity `L_0 ⊆ L_1 ⊆ L_2 ⊆ ...` (`lowLevel_mono`) and `H_0 ⊆ H_1 ⊆ H_2 ⊆ ...`
     (`highLevel_mono`).
   - Downward `≤_T^p`-closure of `L_k` (`lowLevel_downward_turing`) and upward `≤_T^p`-closure of
     `H_k` (`highLevel_upward_turing`).
   - Exact characterizations **`L_0 = P`** (`lowLevel_zero_iff_inP`),
     **`L_1 = NP ∩ co-NP`** (`lowLevel_one_iff_np_inter_coNP`), and
     **`H_0 = { A ∈ NP | NP ⊆ P^A }`** (`highLevel_zero_iff_np_turing_complete`,
     `highLevel_zero_of_manyOne_complete`).
   - Finite-variation invariance of `L_k`, `H_k`, `LH`, and `HH` (`finiteVarClosed_lowLevel`,
     `finiteVarClosed_highLevel`, `finiteVarClosed_lowHierarchy`, `finiteVarClosed_highHierarchy`).
-/

set_option autoImplicit false

namespace PNP.Schoning83

/-! ## Section 1: Words, Languages, Self-Delimiting Pairing, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The constant-`false` empty oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Decodes the Boolean truth value of a word by reading its leading bit (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Pointwise Boolean union of two languages. -/
def unionLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x || L₂ x

/-- Pointwise Boolean intersection of two languages. -/
def interLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && L₂ x

/-- Pointwise set difference `L₁ \ L₂`. -/
def diffLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && !L₂ x

/-- Tagged disjoint union (join) `L₁ ⊕ L₂`: `false :: x` queries `L₁ x`, `true :: x` queries `L₂ x`. -/
def disjointUnionLang (L₁ L₂ : Lang) : Lang
  | [] => false
  | false :: x => L₁ x
  | true :: x => L₂ x

/-- Double complement recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Left injection into `disjointUnionLang`. -/
@[simp] theorem disjointUnionLang_left (L₁ L₂ : Lang) (x : Word) :
    disjointUnionLang L₁ L₂ (false :: x) = L₁ x := rfl

/-- Right injection into `disjointUnionLang`. -/
@[simp] theorem disjointUnionLang_right (L₁ L₂ : Lang) (x : Word) :
    disjointUnionLang L₁ L₂ (true :: x) = L₂ x := rfl

/-- Empty word evaluation of `disjointUnionLang`. -/
@[simp] theorem disjointUnionLang_nil (L₁ L₂ : Lang) :
    disjointUnionLang L₁ L₂ [] = false := rfl

/-- Bitwise XOR of two words, truncating to the shorter length. -/
def xorWord : Word → Word → Word
  | a :: as, b :: bs => xor a b :: xorWord as bs
  | _, _ => []

/-- Length of `xorWord u v` equals `min u.length v.length`. -/
@[simp] theorem xorWord_length (u v : Word) :
    (xorWord u v).length = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [xorWord]
  | cons a as ih =>
    cases v with
    | nil => simp [xorWord]
    | cons b bs =>
      simp only [xorWord, List.length_cons, ih]
      omega

/-- Commutativity of `xorWord`. -/
theorem xorWord_comm (u v : Word) : xorWord u v = xorWord v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [xorWord, Bool.xor_comm, ih]

/-- Involutive cancellation `(u ⊕ t) ⊕ t = u` whenever `u.length ≤ t.length`. -/
theorem xorWord_involutive {u t : Word} (h : u.length ≤ t.length) :
    xorWord (xorWord u t) t = u := by
  induction u generalizing t with
  | nil => simp [xorWord]
  | cons a as ih =>
    cases t with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      have h' : as.length ≤ bs.length := by omega
      simp only [xorWord, ih h']
      cases a <;> cases b <;> rfl

/-- Unary encoding of a natural number `n` as `n` copies of `true`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n` is `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n := by
  simp [unaryWord]

/-- 2-bit escaping for self-delimiting pairing: `b ↦ [b, false]`. -/
def escapeWord : Word → Word
  | [] => []
  | b :: bs => b :: false :: escapeWord bs

/-- `escapeWord` doubles the bit-length of its argument. -/
@[simp] theorem escapeWord_length (x : Word) : (escapeWord x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [escapeWord, ih]; omega

/-- Self-delimiting pairing `pairWord x w := escapeWord x ++ [true, true] ++ w`. -/
def pairWord (x w : Word) : Word := escapeWord x ++ [true, true] ++ w

/-- Exact length of `pairWord x w`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 2 := by
  simp [pairWord]
  omega

/-- Linear-scan inverse decoder for `pairWord`. -/
def unpairWord : Word → Option (Word × Word)
  | true :: true :: rest => some ([], rest)
  | b :: false :: rest =>
    match unpairWord rest with
    | some (xs, ys) => some (b :: xs, ys)
    | none => none
  | _ => none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [pairWord, escapeWord, unpairWord] at ih ⊢ <;> rw [ih]

/-- Soundness of `unpairWord`: any successfully decoded word equals `pairWord x w`. -/
theorem unpairWord_sound : ∀ {zs x w : Word}, unpairWord zs = some (x, w) → zs = pairWord x w
  | [], _, _, h => by simp [unpairWord] at h
  | [_], _, _, h => by simp [unpairWord] at h
  | true :: true :: rest, x, w, h => by
    simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | false :: true :: _, _, _, h => by simp [unpairWord] at h
  | b :: false :: rest, x, w, h => by
    simp only [unpairWord] at h
    cases hu : unpairWord rest with
    | none => rw [hu] at h; simp at h
    | some p =>
      rcases p with ⟨xs, ys⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := unpairWord_sound hu
      simp [pairWord, escapeWord, ih]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have hu := congrArg unpairWord h
  simpa only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] using hu

/-- First projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (a, _) => a
  | none => []

/-- Second projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, b) => b
  | none => []

/-- `fstWord (pairWord x w) = x`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x w) = w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by
  simp [sndWord]

/-- Length of `fstWord w` never exceeds `w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hs := unpairWord_sound hu
    have hl := congrArg List.length hs
    simp only [pairWord_length] at hl
    dsimp only
    omega

/-- Length of `sndWord w` never exceeds `w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hs := unpairWord_sound hu
    have hl := congrArg List.length hs
    simp only [pairWord_length] at hl
    dsimp only
    omega

/-- Right-nested self-delimiting encoding of a list of words. -/
def packList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packList ws)

/-- Length upper bound for `packList`: every entry of length `≤ B` adds at most `2 * B + 2` bits. -/
theorem packList_length_le (B : Nat) : ∀ (ws : List Word),
    (∀ w ∈ ws, w.length ≤ B) → (packList ws).length ≤ ws.length * (2 * B + 2)
  | [], _ => by simp [packList]
  | w :: ws, h => by
    have hw : w.length ≤ B := h w (List.mem_cons_self ..)
    have hws : (packList ws).length ≤ ws.length * (2 * B + 2) :=
      packList_length_le B ws (fun u hu => h u (List.mem_cons_of_mem w hu))
    simp only [packList, pairWord_length, List.length_cons]
    have hmul : (ws.length + 1) * (2 * B + 2) = ws.length * (2 * B + 2) + (2 * B + 2) :=
      Nat.succ_mul ws.length (2 * B + 2)
    omega

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s (`p.eval (q.eval n) ≤ (p.comp q).eval n`). -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of `PolyBound.const c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the pointwise sum `p.eval n + q.eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  rw [Nat.add_mul]
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- Exact evaluation of `PolyBound.mul`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval
  rw [Nat.pow_add]
  ring

/-- `PolyBound.comp` upper-bounds `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have h1 : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg)) :=
        Nat.mul_le_mul_left _ h2
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by ring

/-- Scaling a `PolyBound` by a natural constant `c`. -/
def PolyBound.scale (c : Nat) (p : PolyBound) : PolyBound :=
  ⟨c * p.coeff, p.deg⟩

/-- Exact evaluation of `PolyBound.scale`. -/
theorem PolyBound.eval_scale (c : Nat) (p : PolyBound) (n : Nat) :
    (p.scale c).eval n = c * p.eval n := by
  unfold PolyBound.scale PolyBound.eval
  ring

/-- `n` is always bounded by `PolyBound.lin.eval n`. -/
theorem le_eval_lin (n : Nat) : n ≤ PolyBound.lin.eval n := by
  simp

/-! ## Section 2: Concrete Clocked Oracle Transducers (`OracleProg`, `runProg`) -/

/-- Countable syntactic language of clocked polynomial-time oracle word transducers.
Every constructor has explicit positive step cost, peak intermediate width (`maxSpace`), and
ordered oracle-query trace (`queries`) under `runProg`. -/
inductive OracleProg : Type
  -- Emit a fixed literal word `w`.
  | const (w : Word)
  -- Return the input word unchanged.
  | id
  -- Prepend bit `b` to the output of `p`.
  | cons (b : Bool) (p : OracleProg)
  -- Return `[true]` if `p` outputs `[]`, else `[false]`.
  | isNil (p : OracleProg)
  -- Return the leading bit `[headD false]` of `p`'s output.
  | head (p : OracleProg)
  -- Drop the leading bit of `p`'s output.
  | tail (p : OracleProg)
  -- Boolean negation `[!(wordToBool (p x))]`.
  | notB (p : OracleProg)
  -- Boolean conjunction `[wordToBool (p x) && wordToBool (q x)]`.
  | andB (p q : OracleProg)
  -- 2-bit escape `escapeWord (p x)` for self-delimiting pairing.
  | escape (p : OracleProg)
  -- Word concatenation `(p x) ++ (q x)`.
  | append (p q : OracleProg)
  -- First component `fstWord (p x)` of a self-delimiting pair.
  | fst (p : OracleProg)
  -- Second component `sndWord (p x)` of a self-delimiting pair.
  | snd (p : OracleProg)
  -- Exact word equality test `[p x == q x]`.
  | eqWord (p q : OracleProg)
  -- Length comparison `[|(p x)| ≤ |(q x)|]`.
  | lenLe (p q : OracleProg)
  -- Bitwise XOR `xorWord (p x) (q x)`.
  | xorWord (p q : OracleProg)
  -- Prefix truncation `(wordArg x).take |(lenArg x)|`.
  | takeLen (lenArg wordArg : OracleProg)
  -- Prefix drop `(wordArg x).drop |(lenArg x)|`.
  | dropLen (lenArg wordArg : OracleProg)
  -- Sequential composition `g (f x)`.
  | comp (g f : OracleProg)
  -- Lazy conditional branch on `wordToBool (c x)`.
  | ite (c t e : OracleProg)
  -- Bounded loop: iterate `step` on `pairWord x acc` exactly `|(bound x)|` times from `init x`.
  | iter (bound init step : OracleProg)
  -- Adaptive oracle query `[A (arg x)]`.
  | query (arg : OracleProg)
  deriving DecidableEq, Repr

/-- Boolean disjunction derived from `notB` and `andB`. -/
def OracleProg.orB (p q : OracleProg) : OracleProg :=
  .notB (.andB (.notB p) (.notB q))

/-- Self-delimiting pair constructor `pairWord (p x) (q x)` derived from `escape`, `cons`,
and `append`. -/
def OracleProg.pair (p q : OracleProg) : OracleProg :=
  .append (.escape p) (.cons true (.cons true q))

/-- Syntactic predicate certifying that an `OracleProg` contains no `.query` nodes. -/
def OracleProg.isOracleFree : OracleProg → Bool
  | .const _ => true
  | .id => true
  | .cons _ p => p.isOracleFree
  | .isNil p => p.isOracleFree
  | .head p => p.isOracleFree
  | .tail p => p.isOracleFree
  | .notB p => p.isOracleFree
  | .andB p q => p.isOracleFree && q.isOracleFree
  | .escape p => p.isOracleFree
  | .append p q => p.isOracleFree && q.isOracleFree
  | .fst p => p.isOracleFree
  | .snd p => p.isOracleFree
  | .eqWord p q => p.isOracleFree && q.isOracleFree
  | .lenLe p q => p.isOracleFree && q.isOracleFree
  | .xorWord p q => p.isOracleFree && q.isOracleFree
  | .takeLen p q => p.isOracleFree && q.isOracleFree
  | .dropLen p q => p.isOracleFree && q.isOracleFree
  | .comp g f => g.isOracleFree && f.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .iter b i s => b.isOracleFree && i.isOracleFree && s.isOracleFree
  | .query _ => false

/-- `orB` preserves oracle-freeness. -/
@[simp] theorem OracleProg.isOracleFree_orB (p q : OracleProg) :
    (OracleProg.orB p q).isOracleFree = (p.isOracleFree && q.isOracleFree) := rfl

/-- `pair` preserves oracle-freeness. -/
@[simp] theorem OracleProg.isOracleFree_pair (p q : OracleProg) :
    (OracleProg.pair p q).isOracleFree = (p.isOracleFree && q.isOracleFree) := rfl

/-- Complete execution record of an `OracleProg` on a given input and oracle. -/
structure ProgResult where
  -- Output word.
  val : Word
  -- Total elementary step count.
  steps : Nat
  -- Peak intermediate word bit-width observed during execution.
  maxSpace : Nat
  -- Ordered list of oracle queries issued during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Exact total operational semantics of `OracleProg` with oracle `A`. -/
def runProg (A : Oracle) : OracleProg → Word → ProgResult
  | .const w, x => ⟨w, w.length + 1, max x.length w.length, []⟩
  | .id, x => ⟨x, x.length + 1, x.length, []⟩
  | .cons b p, x =>
    let r := runProg A p x; ⟨b :: r.val, r.steps + 1, max r.maxSpace (r.val.length + 1), r.queries⟩
  | .isNil p, x =>
    let r := runProg A p x; ⟨[r.val.isEmpty], r.steps + 1, max r.maxSpace 1, r.queries⟩
  | .head p, x =>
    let r := runProg A p x; ⟨[r.val.headD false], r.steps + 1, max r.maxSpace 1, r.queries⟩
  | .tail p, x =>
    let r := runProg A p x; ⟨r.val.tail, r.steps + 1, r.maxSpace, r.queries⟩
  | .notB p, x =>
    let r := runProg A p x; ⟨[!wordToBool r.val], r.steps + 1, max r.maxSpace 1, r.queries⟩
  | .andB p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨[wordToBool r₁.val && wordToBool r₂.val], r₁.steps + r₂.steps + 1,
      max (max r₁.maxSpace r₂.maxSpace) 1, r₁.queries ++ r₂.queries⟩
  | .escape p, x =>
    let r := runProg A p x
    ⟨escapeWord r.val, r.steps + 2 * r.val.length + 1, max r.maxSpace (2 * r.val.length), r.queries⟩
  | .append p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨r₁.val ++ r₂.val, r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max (max r₁.maxSpace r₂.maxSpace) (r₁.val.length + r₂.val.length), r₁.queries ++ r₂.queries⟩
  | .fst p, x =>
    let r := runProg A p x; ⟨fstWord r.val, r.steps + r.val.length + 1, r.maxSpace, r.queries⟩
  | .snd p, x =>
    let r := runProg A p x; ⟨sndWord r.val, r.steps + r.val.length + 1, r.maxSpace, r.queries⟩
  | .eqWord p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨[decide (r₁.val = r₂.val)], r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max (max r₁.maxSpace r₂.maxSpace) 1, r₁.queries ++ r₂.queries⟩
  | .lenLe p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨[decide (r₁.val.length ≤ r₂.val.length)], r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max (max r₁.maxSpace r₂.maxSpace) 1, r₁.queries ++ r₂.queries⟩
  | .xorWord p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨xorWord r₁.val r₂.val, r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max r₁.maxSpace r₂.maxSpace, r₁.queries ++ r₂.queries⟩
  | .takeLen p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨r₂.val.take r₁.val.length, r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max r₁.maxSpace r₂.maxSpace, r₁.queries ++ r₂.queries⟩
  | .dropLen p q, x =>
    let r₁ := runProg A p x; let r₂ := runProg A q x
    ⟨r₂.val.drop r₁.val.length, r₁.steps + r₂.steps + r₁.val.length + r₂.val.length + 1,
      max r₁.maxSpace r₂.maxSpace, r₁.queries ++ r₂.queries⟩
  | .comp g f, x =>
    let rf := runProg A f x; let rg := runProg A g rf.val
    ⟨rg.val, rf.steps + rg.steps + 1, max rf.maxSpace rg.maxSpace, rf.queries ++ rg.queries⟩
  | .ite c t e, x =>
    let rc := runProg A c x
    if wordToBool rc.val then
      let rt := runProg A t x
      ⟨rt.val, rc.steps + rt.steps + 1, max rc.maxSpace rt.maxSpace, rc.queries ++ rt.queries⟩
    else
      let re := runProg A e x
      ⟨re.val, rc.steps + re.steps + 1, max rc.maxSpace re.maxSpace, rc.queries ++ re.queries⟩
  | .iter bound init step, x =>
    let rb := runProg A bound x; let ri := runProg A init x
    let rit := runIter A step x rb.val.length ri.val
    ⟨rit.val, rb.steps + ri.steps + rit.steps + 1,
      max (max rb.maxSpace ri.maxSpace) rit.maxSpace, rb.queries ++ ri.queries ++ rit.queries⟩
  | .query arg, x =>
    let r := runProg A arg x
    ⟨[A r.val], r.steps + r.val.length + 1, max r.maxSpace 1, r.queries ++ [r.val]⟩
where
  -- Iterates `step` on `pairWord x acc` exactly `n` times, threading the accumulator word.
  runIter (A : Oracle) (step : OracleProg) (x : Word) : Nat → Word → ProgResult
    | 0, acc => ⟨acc, acc.length + 1, max x.length acc.length, []⟩
    | n + 1, acc =>
      let rs := runProg A step (pairWord x acc)
      let rr := runIter A step x n rs.val
      ⟨rr.val, rs.steps + rr.steps + 1, max rs.maxSpace rr.maxSpace, rs.queries ++ rr.queries⟩

/-- Output value of `OracleProg.orB`. -/
@[simp] theorem runProg_orB_val (A : Oracle) (p q : OracleProg) (x : Word) :
    (runProg A (OracleProg.orB p q) x).val =
      [wordToBool (runProg A p x).val || wordToBool (runProg A q x).val] := by
  simp [OracleProg.orB, runProg]

/-- Output value of `OracleProg.pair`. -/
@[simp] theorem runProg_pair_val (A : Oracle) (p q : OracleProg) (x : Word) :
    (runProg A (OracleProg.pair p q) x).val =
      pairWord (runProg A p x).val (runProg A q x).val := by
  simp [OracleProg.pair, runProg, pairWord, List.append_assoc]

/-- Query trace of `OracleProg.pair`. -/
@[simp] theorem runProg_pair_queries (A : Oracle) (p q : OracleProg) (x : Word) :
    (runProg A (OracleProg.pair p q) x).queries =
      (runProg A p x).queries ++ (runProg A q x).queries := by
  simp [OracleProg.pair, runProg]

/-- Every execution of `runIter` takes at least 1 step and satisfies `|val| ≤ steps`. -/
private theorem runIter_resource (A : Oracle) (step : OracleProg) (x : Word)
    (hstep : ∀ y,
      1 ≤ (runProg A step y).steps ∧
      (runProg A step y).val.length ≤ (runProg A step y).steps ∧
      (∀ q ∈ (runProg A step y).queries, q.length ≤ (runProg A step y).steps) ∧
      (runProg A step y).queries.length ≤ (runProg A step y).steps) :
    ∀ n acc,
      1 ≤ (runProg.runIter A step x n acc).steps ∧
      (runProg.runIter A step x n acc).val.length ≤ (runProg.runIter A step x n acc).steps ∧
      (∀ q ∈ (runProg.runIter A step x n acc).queries,
        q.length ≤ (runProg.runIter A step x n acc).steps) ∧
      (runProg.runIter A step x n acc).queries.length ≤ (runProg.runIter A step x n acc).steps
  | 0, acc => by
    simp only [runProg.runIter, List.not_mem_nil, false_implies, implies_true, List.length_nil]
    exact ⟨by omega, by omega, trivial, by omega⟩
  | n + 1, acc => by
    have hs := hstep (pairWord x acc)
    have hr := runIter_resource A step x hstep n (runProg A step (pairWord x acc)).val
    simp only [runProg.runIter, List.mem_append, List.length_append]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rintro q (hq | hq)
    · exact Nat.le_trans (hs.2.2.1 q hq) (by omega)
    · exact Nat.le_trans (hr.2.2.1 q hq) (by omega)

/-- Fundamental resource invariants of `runProg`: strictly positive steps, output width bounded by
steps, every query width bounded by steps, and query count bounded by steps. -/
theorem runProg_resources (A : Oracle) (p : OracleProg) : ∀ x : Word,
    1 ≤ (runProg A p x).steps ∧
    (runProg A p x).val.length ≤ (runProg A p x).steps ∧
    (∀ q ∈ (runProg A p x).queries, q.length ≤ (runProg A p x).steps) ∧
    (runProg A p x).queries.length ≤ (runProg A p x).steps := by
  induction p with
  | const w => intro x; simp [runProg]
  | id => intro x; simp [runProg]
  | cons _ p ih =>
    intro x; obtain ⟨h1, h2, h3, h4⟩ := ih x
    simp only [runProg, List.length_cons]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | isNil p ih | head p ih | notB p ih =>
    intro x; obtain ⟨h1, h2, h3, h4⟩ := ih x
    simp only [runProg, List.length_singleton]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | tail p ih =>
    intro x; obtain ⟨h1, h2, h3, h4⟩ := ih x
    simp only [runProg, List.length_tail]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | escape p ih =>
    intro x
    obtain ⟨h1, h2, h3, h4⟩ := ih x
    simp only [runProg, escapeWord_length]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | fst p ih =>
    intro x
    obtain ⟨h1, h2, h3, h4⟩ := ih x
    have hf := fstWord_length_le (runProg A p x).val
    simp only [runProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | snd p ih =>
    intro x
    obtain ⟨h1, h2, h3, h4⟩ := ih x
    have hs := sndWord_length_le (runProg A p x).val
    simp only [runProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h3 q hq) (by omega), by omega⟩
  | andB p q ihp ihq | append p q ihp ihq | eqWord p q ihp ihq | lenLe p q ihp ihq
  | xorWord p q ihp ihq | takeLen p q ihp ihq | dropLen p q ihp ihq =>
    intro x
    obtain ⟨p1, p2, p3, p4⟩ := ihp x
    obtain ⟨q1, q2, q3, q4⟩ := ihq x
    simp only [runProg, List.length_singleton, List.length_append, xorWord_length,
      List.length_take, List.length_drop, List.mem_append]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rintro u (hu | hu)
    · exact Nat.le_trans (p3 u hu) (by omega)
    · exact Nat.le_trans (q3 u hu) (by omega)
  | comp g f ihg ihf =>
    intro x
    obtain ⟨f1, f2, f3, f4⟩ := ihf x
    obtain ⟨g1, g2, g3, g4⟩ := ihg (runProg A f x).val
    simp only [runProg, List.mem_append, List.length_append]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rintro u (hu | hu)
    · exact Nat.le_trans (f3 u hu) (by omega)
    · exact Nat.le_trans (g3 u hu) (by omega)
  | ite c t e ihc iht ihe =>
    intro x
    obtain ⟨c1, c2, c3, c4⟩ := ihc x
    simp only [runProg]
    split_ifs
    · obtain ⟨t1, t2, t3, t4⟩ := iht x
      simp only [List.mem_append, List.length_append]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rintro u (hu | hu)
      · exact Nat.le_trans (c3 u hu) (by omega)
      · exact Nat.le_trans (t3 u hu) (by omega)
    · obtain ⟨e1, e2, e3, e4⟩ := ihe x
      simp only [List.mem_append, List.length_append]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rintro u (hu | hu)
      · exact Nat.le_trans (c3 u hu) (by omega)
      · exact Nat.le_trans (e3 u hu) (by omega)
  | iter b i s ihb ihi ihs =>
    intro x
    obtain ⟨b1, b2, b3, b4⟩ := ihb x
    obtain ⟨i1, i2, i3, i4⟩ := ihi x
    obtain ⟨r1, r2, r3, r4⟩ := runIter_resource A s x ihs
      (runProg A b x).val.length (runProg A i x).val
    simp only [runProg, List.mem_append, List.length_append]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rintro u ((hu | hu) | hu)
    · exact Nat.le_trans (b3 u hu) (by omega)
    · exact Nat.le_trans (i3 u hu) (by omega)
    · exact Nat.le_trans (r3 u hu) (by omega)
  | query arg ih =>
    intro x
    obtain ⟨a1, a2, a3, a4⟩ := ih x
    simp only [runProg, List.length_singleton, List.mem_append, List.mem_singleton,
      List.length_append]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rintro u (hu | rfl)
    · exact Nat.le_trans (a3 u hu) (by omega)
    · omega

/-- Every `runProg` execution takes at least 1 step. -/
theorem runProg_steps_pos (A : Oracle) (p : OracleProg) (x : Word) :
    1 ≤ (runProg A p x).steps :=
  (runProg_resources A p x).1

/-- Output length of `runProg` never exceeds its step count. -/
theorem runProg_val_length_le_steps (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).val.length ≤ (runProg A p x).steps :=
  (runProg_resources A p x).2.1

/-- Every query issued during `runProg` has length bounded by the total step count. -/
theorem runProg_query_length_le_steps (A : Oracle) (p : OracleProg) (x : Word)
    {q : Word} (hq : q ∈ (runProg A p x).queries) :
    q.length ≤ (runProg A p x).steps :=
  (runProg_resources A p x).2.2.1 q hq

/-- Number of queries issued during `runProg` never exceeds the total step count. -/
theorem runProg_queries_length_le_steps (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).queries.length ≤ (runProg A p x).steps :=
  (runProg_resources A p x).2.2.2

/-- Exact query-trace extensionality for `runIter`: if `A` and `B` agree on all queries issued by
`runIter`, the two executions are identical. -/
private theorem runIter_oracle_congr (A B : Oracle) (step : OracleProg) (x : Word)
    (hstep : ∀ y, (∀ q ∈ (runProg A step y).queries, A q = B q) →
      runProg A step y = runProg B step y) :
    ∀ n acc, (∀ q ∈ (runProg.runIter A step x n acc).queries, A q = B q) →
      runProg.runIter A step x n acc = runProg.runIter B step x n acc
  | 0, _, _ => by simp [runProg.runIter]
  | n + 1, acc, h => by
    simp only [runProg.runIter, List.mem_append] at h
    have hs : runProg A step (pairWord x acc) = runProg B step (pairWord x acc) :=
      hstep (pairWord x acc) (fun q hq => h q (Or.inl hq))
    have h1 := runIter_oracle_congr A B step x hstep n (runProg A step (pairWord x acc)).val
      (fun q hq => h q (Or.inr hq))
    simp only [runProg.runIter]
    rw [hs] at h1 ⊢
    rw [h1]

/-- Exact query-trace extensionality: if oracles `A` and `B` agree on every query actually issued
during `runProg A p x`, then `runProg A p x = runProg B p x`. -/
theorem runProg_oracle_congr (A B : Oracle) (p : OracleProg) : ∀ x : Word,
    (∀ q ∈ (runProg A p x).queries, A q = B q) → runProg A p x = runProg B p x := by
  induction p with
  | const _ | id => intro _ _; simp [runProg]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | notB p ih | escape p ih | fst p ih | snd p ih =>
    intro x h; simp only [runProg] at h ⊢; rw [ih x h]
  | andB p q ihp ihq | append p q ihp ihq | eqWord p q ihp ihq | lenLe p q ihp ihq
  | xorWord p q ihp ihq | takeLen p q ihp ihq | dropLen p q ihp ihq =>
    intro x h; simp only [runProg, List.mem_append] at h ⊢
    rw [ihp x (fun u hu => h u (Or.inl hu)), ihq x (fun u hu => h u (Or.inr hu))]
  | comp g f ihg ihf =>
    intro x h; simp only [runProg, List.mem_append] at h ⊢
    have hf := ihf x (fun u hu => h u (Or.inl hu))
    have hg := ihg (runProg A f x).val (fun u hu => h u (Or.inr hu))
    rw [hf] at hg ⊢; rw [hg]
  | ite c t e ihc iht ihe =>
    intro x h; simp only [runProg] at h ⊢
    cases hc : wordToBool (runProg A c x).val
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      have hce := ihc x (fun u hu => h u (Or.inl hu))
      have hee := ihe x (fun u hu => h u (Or.inr hu))
      simp only [← hce, hc, Bool.false_eq_true, ↓reduceIte, hee]
    · simp only [hc, ↓reduceIte, List.mem_append] at h
      have hce := ihc x (fun u hu => h u (Or.inl hu))
      have hte := iht x (fun u hu => h u (Or.inr hu))
      simp only [← hce, hc, ↓reduceIte, hte]
  | iter b i s ihb ihi ihs =>
    intro x h; simp only [runProg, List.mem_append] at h ⊢
    have hb := ihb x (fun u hu => h u (Or.inl (Or.inl hu)))
    have hi := ihi x (fun u hu => h u (Or.inl (Or.inr hu)))
    have hr := runIter_oracle_congr A B s x ihs (runProg A b x).val.length
      (runProg A i x).val (fun u hu => h u (Or.inr hu))
    rw [hb, hi] at hr ⊢; rw [hr]
  | query arg ih =>
    intro x h; simp only [runProg, List.mem_append, List.mem_singleton] at h ⊢
    have ha := ih x (fun u hu => h u (Or.inl hu))
    have hq := h (runProg A arg x).val (Or.inr rfl)
    rw [ha] at hq ⊢; rw [hq]

/-- An oracle-free program issues no queries on any input. -/
theorem runProg_oracleFree_queries (A : Oracle) (p : OracleProg)
    (hf : p.isOracleFree = true) : ∀ x : Word, (runProg A p x).queries = [] := by
  induction p with
  | const _ | id => intro _; simp [runProg]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | notB p ih | escape p ih | fst p ih | snd p ih =>
    intro x; simp [runProg, ih hf x]
  | andB p q ihp ihq | append p q ihp ihq | eqWord p q ihp ihq | lenLe p q ihp ihq
  | xorWord p q ihp ihq | takeLen p q ihp ihq | dropLen p q ihp ihq =>
    intro x; simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    simp [runProg, ihp hf.1 x, ihq hf.2 x]
  | comp g f ihg ihf =>
    intro x; simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    simp [runProg, ihf hf.2 x, ihg hf.1 _]
  | ite c t e ihc iht ihe =>
    intro x; simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    simp only [runProg]; split_ifs <;> simp [ihc hf.1.1 x, iht hf.1.2 x, ihe hf.2 x]
  | iter b i s ihb ihi ihs =>
    intro x; simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    have hiter : ∀ n acc, (runProg.runIter A s x n acc).queries = [] := by
      intro n; induction n with
      | zero => intro _; simp [runProg.runIter]
      | succ n ihn => intro acc; simp [runProg.runIter, ihs hf.2 _, ihn _]
    simp [runProg, ihb hf.1.1 x, ihi hf.1.2 x, hiter]
  | query _ => simp [OracleProg.isOracleFree] at hf

/-- Oracle-free programs execute identically under every oracle. -/
theorem runProg_oracleFree_eq (A B : Oracle) (p : OracleProg)
    (hf : p.isOracleFree = true) (x : Word) :
    runProg A p x = runProg B p x := by
  apply runProg_oracle_congr
  intro q hq
  rw [runProg_oracleFree_queries A p hf x] at hq
  cases hq

/-! ## Section 3: Relativized Polynomial Hierarchy and Low/High Hierarchies -/

/-- Uniform oracle-independent polynomial clocking of an `OracleProg`: every run under any
oracle `O` on any input `x` halts within `t.eval x.length` elementary steps. -/
def UniformPolyClocked (p : OracleProg) (t : PolyBound) : Prop :=
  ∀ (O : Oracle) (x : Word), (runProg O p x).steps ≤ t.eval x.length

/-- Relativized deterministic polynomial time `P^A`: `L` is decided by a uniformly clocked
`OracleProg` with oracle `A`. -/
def InPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (t : PolyBound),
    UniformPolyClocked p t ∧ ∀ x : Word, wordToBool (runProg A p x).val = L x

/-- Unrelativized deterministic polynomial time `P := P^∅`. -/
def InP (L : Lang) : Prop := InPOracle emptyOracle L

/-- Relativized nondeterministic polynomial time `NP^A`: `L x = true` iff some polynomially
bounded witness `w` is accepted by a uniformly clocked oracle verifier `v` on `pairWord x w`. -/
def InNPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (v : OracleProg) (t wBound : PolyBound),
    UniformPolyClocked v t ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ wBound.eval x.length ∧
        wordToBool (runProg A v (pairWord x w)).val = true

/-- Unrelativized nondeterministic polynomial time `NP := NP^∅`. -/
def InNP (L : Lang) : Prop := InNPOracle emptyOracle L

/-- Relativized co-nondeterministic polynomial time `co-NP^A`. -/
def InCoNPOracle (A : Oracle) (L : Lang) : Prop := InNPOracle A (compLang L)

/-- Unrelativized `co-NP := co-NP^∅`. -/
def InCoNP (L : Lang) : Prop := InCoNPOracle emptyOracle L

/-- Polynomial-time many-one reducibility `A ≤_m^p B` via an oracle-free `OracleProg`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ (f : OracleProg) (t : PolyBound),
    f.isOracleFree = true ∧ UniformPolyClocked f t ∧
    ∀ x : Word, A x = B (runProg emptyOracle f x).val

/-- Polynomial-time Turing reducibility `A ≤_T^p B` (`A ∈ P^B`). -/
def PolyTuringRed (A B : Lang) : Prop := InPOracle B A

/-- Relativized polynomial hierarchy `Σ_k^{P,A}` (Stockmeyer 1976 / Schöning 1983):
`Σ_0^{P,A} = P^A` and `Σ_{k+1}^{P,A} = NP^{Σ_k^{P,A}}`. -/
def InSigmaP : Nat → Oracle → Lang → Prop
  | 0, A, L => InPOracle A L
  | k + 1, A, L => ∃ B : Oracle, InSigmaP k A B ∧ InNPOracle B L

/-- Relativized `Π_k^{P,A} := co-Σ_k^{P,A}`. -/
def InPiP (k : Nat) (A : Oracle) (L : Lang) : Prop :=
  InSigmaP k A (compLang L)

/-- Relativized polynomial hierarchy `PH^A := ⋃_k Σ_k^{P,A}`. -/
def InPHOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ k : Nat, InSigmaP k A L

/-- Unrelativized polynomial hierarchy `PH := PH^∅`. -/
def InPH (L : Lang) : Prop := InPHOracle emptyOracle L

/-- Schöning's `k`-th Low Level inside `NP`: `L_k := { A ∈ NP | Σ_k^{P,A} ⊆ Σ_k^P }`. -/
def LowLevel (k : Nat) (A : Lang) : Prop :=
  InNP A ∧ ∀ L : Lang, InSigmaP k A L → InSigmaP k emptyOracle L

/-- Schöning's `k`-th High Level inside `NP`: `H_k := { A ∈ NP | Σ_{k+1}^P ⊆ Σ_k^{P,A} }`. -/
def HighLevel (k : Nat) (A : Lang) : Prop :=
  InNP A ∧ ∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k A L

/-- Schöning's Low Hierarchy `LH := ⋃_k L_k`. -/
def LowHierarchy (A : Lang) : Prop := ∃ k : Nat, LowLevel k A

/-- Schöning's High Hierarchy `HH := ⋃_k H_k`. -/
def HighHierarchy (A : Lang) : Prop := ∃ k : Nat, HighLevel k A

/-- Two languages are finite variations of each other if they agree on all sufficiently long words. -/
def FiniteVar (A B : Lang) : Prop :=
  ∃ N : Nat, ∀ x : Word, N ≤ x.length → A x = B x

/-- A language class is closed under finite variations. -/
def FiniteVarClosed (C : Lang → Prop) : Prop :=
  ∀ A B : Lang, FiniteVar A B → C A → C B

/-! ## Section 4: Parameterized Oracle Inlining, Query-Table Programs, and Patching -/

/-- Replaces every `.query arg` node in `p` by a parameterized subroutine `q` taking
`pairWord ctx (arg x)`, while threading a read-only context `ctx` through `pairWord ctx x`. -/
def inlineOracleCtx (q : OracleProg) : OracleProg → OracleProg
  | .const w => .const w
  | .id => .snd .id
  | .cons b p => .cons b (inlineOracleCtx q p)
  | .isNil p => .isNil (inlineOracleCtx q p)
  | .head p => .head (inlineOracleCtx q p)
  | .tail p => .tail (inlineOracleCtx q p)
  | .notB p => .notB (inlineOracleCtx q p)
  | .andB p₁ p₂ => .andB (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .escape p => .escape (inlineOracleCtx q p)
  | .append p₁ p₂ => .append (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .fst p => .fst (inlineOracleCtx q p)
  | .snd p => .snd (inlineOracleCtx q p)
  | .eqWord p₁ p₂ => .eqWord (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .lenLe p₁ p₂ => .lenLe (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .xorWord p₁ p₂ => .xorWord (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .takeLen p₁ p₂ => .takeLen (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .dropLen p₁ p₂ => .dropLen (inlineOracleCtx q p₁) (inlineOracleCtx q p₂)
  | .comp g f => .comp (inlineOracleCtx q g) (OracleProg.pair (.fst .id) (inlineOracleCtx q f))
  | .ite c t e => .ite (inlineOracleCtx q c) (inlineOracleCtx q t) (inlineOracleCtx q e)
  | .iter b i s =>
    .iter (inlineOracleCtx q b) (inlineOracleCtx q i)
      (.comp (inlineOracleCtx q s)
        (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))))
  | .query arg => .comp q (OracleProg.pair (.fst .id) (inlineOracleCtx q arg))

/-- If `q` is oracle-free, then `inlineOracleCtx q p` is oracle-free for every `p`. -/
theorem inlineOracleCtx_isOracleFree (q : OracleProg) (hq : q.isOracleFree = true) :
    ∀ p : OracleProg, (inlineOracleCtx q p).isOracleFree = true
  | .const _ | .id => rfl
  | .cons _ p | .isNil p | .head p | .tail p | .notB p | .escape p | .fst p | .snd p =>
    inlineOracleCtx_isOracleFree q hq p
  | .andB p₁ p₂ | .append p₁ p₂ | .eqWord p₁ p₂ | .lenLe p₁ p₂
  | .xorWord p₁ p₂ | .takeLen p₁ p₂ | .dropLen p₁ p₂ => by
    simp [inlineOracleCtx, OracleProg.isOracleFree,
      inlineOracleCtx_isOracleFree q hq p₁, inlineOracleCtx_isOracleFree q hq p₂]
  | .comp g f => by
    simp [inlineOracleCtx, OracleProg.isOracleFree,
      inlineOracleCtx_isOracleFree q hq g, inlineOracleCtx_isOracleFree q hq f]
  | .ite c t e => by
    simp [inlineOracleCtx, OracleProg.isOracleFree,
      inlineOracleCtx_isOracleFree q hq c, inlineOracleCtx_isOracleFree q hq t,
      inlineOracleCtx_isOracleFree q hq e]
  | .iter b i s => by
    simp [inlineOracleCtx, OracleProg.isOracleFree,
      inlineOracleCtx_isOracleFree q hq b, inlineOracleCtx_isOracleFree q hq i,
      inlineOracleCtx_isOracleFree q hq s]
  | .query arg => by
    simp [inlineOracleCtx, OracleProg.isOracleFree, hq, inlineOracleCtx_isOracleFree q hq arg]

/-- Effective oracle induced by running `q` with host oracle `O` and fixed context `ctx`. -/
def inducedOracle (O : Oracle) (q : OracleProg) (ctx : Word) : Oracle :=
  fun w => wordToBool (runProg O q (pairWord ctx w)).val

/-- Exact output-value preservation for `inlineOracleCtx` on `runIter`. -/
private theorem runIter_inlineOracleCtx_val (O : Oracle) (q step : OracleProg) (ctx x : Word)
    (hstep : ∀ y, (runProg O (inlineOracleCtx q step) (pairWord ctx y)).val =
      (runProg (inducedOracle O q ctx) step y).val) :
    ∀ n acc,
      (runProg.runIter O
        (.comp (inlineOracleCtx q step)
          (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))))
        (pairWord ctx x) n acc).val =
      (runProg.runIter (inducedOracle O q ctx) step x n acc).val
  | 0, _ => by simp [runProg.runIter]
  | n + 1, acc => by
    simp only [runProg.runIter, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord]
    rw [hstep (pairWord x acc)]
    exact runIter_inlineOracleCtx_val O q step ctx x hstep n _

/-- Exact output-value semantics of `inlineOracleCtx`: running `inlineOracleCtx q p` on
`pairWord ctx x` under oracle `O` produces the exact same output word as running `p` on `x`
under the induced oracle `inducedOracle O q ctx` whenever `q` outputs canonical 1-bit words. -/
theorem runProg_inlineOracleCtx_val (O : Oracle) (q : OracleProg) (ctx : Word)
    (hbit : ∀ w, (runProg O q (pairWord ctx w)).val = [inducedOracle O q ctx w]) :
    ∀ (p : OracleProg) (x : Word),
      (runProg O (inlineOracleCtx q p) (pairWord ctx x)).val =
        (runProg (inducedOracle O q ctx) p x).val := by
  intro p
  induction p with
  | const _ => intro _; simp [inlineOracleCtx, runProg]
  | id => intro _; simp [inlineOracleCtx, runProg]
  | cons _ p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | isNil p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | head p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | tail p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | notB p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | andB p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | escape p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | append p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | fst p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | snd p ih => intro x; simp [inlineOracleCtx, runProg, ih]
  | eqWord p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | lenLe p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | xorWord p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | takeLen p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | dropLen p₁ p₂ ih₁ ih₂ => intro x; simp [inlineOracleCtx, runProg, ih₁, ih₂]
  | comp g f ihg ihf =>
    intro x
    simp only [inlineOracleCtx, runProg, runProg_pair_val, fstWord_pairWord]
    rw [ihf x, ihg _]
  | ite c t e ihc iht ihe =>
    intro x
    simp only [inlineOracleCtx, runProg, ihc x]
    split_ifs <;> simp [iht, ihe]
  | iter b i s ihb ihi ihs =>
    intro x
    simp only [inlineOracleCtx, runProg, ihb x, ihi x]
    exact runIter_inlineOracleCtx_val O q s ctx x ihs _ _
  | query arg ih =>
    intro x
    simp only [inlineOracleCtx, runProg, runProg_pair_val, fstWord_pairWord, ih x]
    exact hbit _

/-- Normalizes any `OracleProg` `q` into a canonical 1-bit Boolean output `[wordToBool (q x)]`. -/
def normalizeBoolProg (q : OracleProg) : OracleProg :=
  .notB (.notB q)

/-- `normalizeBoolProg` preserves oracle-freeness. -/
@[simp] theorem normalizeBoolProg_isOracleFree (q : OracleProg) :
    (normalizeBoolProg q).isOracleFree = q.isOracleFree := rfl

/-- `normalizeBoolProg q` always outputs the 1-bit singleton `[wordToBool (runProg O q x).val]`. -/
@[simp] theorem runProg_normalizeBoolProg_val (O : Oracle) (q : OracleProg) (x : Word) :
    (runProg O (normalizeBoolProg q) x).val = [wordToBool (runProg O q x).val] := by
  simp [normalizeBoolProg, runProg]

/-- Step count of `normalizeBoolProg q` is `(runProg O q x).steps + 2`. -/
@[simp] theorem runProg_normalizeBoolProg_steps (O : Oracle) (q : OracleProg) (x : Word) :
    (runProg O (normalizeBoolProg q) x).steps = (runProg O q x).steps + 2 := by
  simp [normalizeBoolProg, runProg]

/-- Auxiliary exact step-count identity for `OracleProg.pair`. -/
private theorem runProg_pair_steps (O : Oracle) (p q : OracleProg) (x : Word) :
    (runProg O (OracleProg.pair p q) x).steps =
      (runProg O p x).steps + (runProg O q x).steps +
        4 * (runProg O p x).val.length + (runProg O q x).val.length + 6 := by
  simp only [OracleProg.pair, runProg, escapeWord_length, List.length_cons]
  omega

/-- Monotone helper for product step bounds `a ≤ C * M₁ * S₁ → a ≤ C * M₂ * S₂`. -/
private theorem step_mul_mono {a C M₁ M₂ S₁ S₂ : Nat}
    (ha : a ≤ C * M₁ * S₁) (hM : M₁ ≤ M₂) (hS : S₁ ≤ S₂) :
    a ≤ C * M₂ * S₂ :=
  Nat.le_trans ha (Nat.mul_le_mul (Nat.mul_le_mul_left C hM) hS)

/-- Arithmetic helper combining a recursive sub-bound `a ≤ C * M₁ * S₁` with an additive overhead
`d` when `M₁ ≤ M₂`, `1 ≤ M₂`, and `S₁ + d ≤ S₂`. -/
private theorem step_unary_combine {a C M₁ M₂ S₁ d : Nat}
    (ha : a ≤ C * M₁ * S₁) (hM : M₁ ≤ M₂) (hMpos : 1 ≤ M₂) :
    a + d ≤ (C + 1) * M₂ * (S₁ + d) := by
  have h1 : a ≤ C * M₂ * S₁ := step_mul_mono ha hM (Nat.le_refl _)
  have h2 : d ≤ M₂ * d := Nat.le_mul_of_pos_left d hMpos
  have h3 : C * M₂ * S₁ + M₂ * d ≤ (C + 1) * M₂ * (S₁ + d) := by
    have : (C + 1) * M₂ * (S₁ + d) =
        C * M₂ * S₁ + M₂ * d + (C * M₂ * d + M₂ * S₁) := by ring
    omega
  omega

/-- Arithmetic helper combining two recursive sub-bounds `a₁ ≤ C₁ * M₁ * S₁` and
`a₂ ≤ C₂ * M₂ * S₂` with an additive overhead `d`. -/
private theorem step_binary_combine {a₁ a₂ C₁ C₂ M₁ M₂ M S₁ S₂ d : Nat}
    (h1 : a₁ ≤ C₁ * M₁ * S₁) (h2 : a₂ ≤ C₂ * M₂ * S₂)
    (hM1 : M₁ ≤ M) (hM2 : M₂ ≤ M) (hMpos : 1 ≤ M) :
    a₁ + a₂ + d ≤ (C₁ + C₂ + 1) * M * (S₁ + S₂ + d) := by
  have ha1 : a₁ ≤ C₁ * M * S₁ := step_mul_mono h1 hM1 (Nat.le_refl _)
  have ha2 : a₂ ≤ C₂ * M * S₂ := step_mul_mono h2 hM2 (Nat.le_refl _)
  have hd : d ≤ M * d := Nat.le_mul_of_pos_left d hMpos
  have hexp : (C₁ + C₂ + 1) * M * (S₁ + S₂ + d) =
      C₁ * M * S₁ + C₂ * M * S₂ + M * d +
      (C₁ * M * S₂ + C₁ * M * d + C₂ * M * S₁ + C₂ * M * d + M * S₁ + M * S₂) := by ring
  omega

/-- Overhead factor for `inlineOracleCtx` step bounds: depends on host query clock `tq`,
context length, input length, and simulated step count `S`. -/
def inlineStepFactor (tq : PolyBound) (ctxLen xLen S : Nat) : Nat :=
  tq.eval (2 * ctxLen + S + 2) + ctxLen + xLen + S + 1

private theorem inlineStepFactor_mono (tq : PolyBound) {c₁ c₂ x₁ x₂ s₁ s₂ : Nat}
    (hc : c₁ ≤ c₂) (hx : x₁ ≤ x₂) (hs : s₁ ≤ s₂) :
    inlineStepFactor tq c₁ x₁ s₁ ≤ inlineStepFactor tq c₂ x₂ s₂ := by
  unfold inlineStepFactor
  have h1 : tq.eval (2 * c₁ + s₁ + 2) ≤ tq.eval (2 * c₂ + s₂ + 2) := tq.mono (by omega)
  omega

/-- Step bound for `runIter` inside `inlineOracleCtx`. -/
private theorem runIter_inlineOracleCtx_steps (O : Oracle) (q s : OracleProg)
    (tq : PolyBound) (ctx x : Word)
    (hs_val : ∀ y, (runProg O (inlineOracleCtx q s) (pairWord ctx y)).val =
      (runProg (inducedOracle O q ctx) s y).val)
    (Cs : Nat)
    (hs_steps : ∀ y, (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps ≤
      Cs * inlineStepFactor tq ctx.length y.length
        (runProg (inducedOracle O q ctx) s y).steps *
        (runProg (inducedOracle O q ctx) s y).steps) :
    ∀ n acc S,
      acc.length ≤ S →
      (runProg.runIter (inducedOracle O q ctx) s x n acc).steps ≤ S →
      (runProg.runIter O
        (.comp (inlineOracleCtx q s)
          (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))))
        (pairWord ctx x) n acc).steps ≤
        (3 * Cs + 120) * inlineStepFactor tq ctx.length x.length S *
          (runProg.runIter (inducedOracle O q ctx) s x n acc).steps
  | 0, acc, S, _, _ => by
    simp only [runProg.runIter]
    have hM : 1 ≤ inlineStepFactor tq ctx.length x.length S := by
      unfold inlineStepFactor; omega
    have hpos : 1 ≤ (3 * Cs + 120) * inlineStepFactor tq ctx.length x.length S :=
      Nat.mul_pos (by omega) hM
    exact Nat.le_mul_of_pos_left _ hpos
  | n + 1, acc, S, hacc, htot => by
    let A := inducedOracle O q ctx
    let y := pairWord x acc
    let rs := runProg A s y
    let rr := runProg.runIter A s x n rs.val
    let M := inlineStepFactor tq ctx.length x.length S
    have htot' : rs.steps + rr.steps + 1 ≤ S := by simpa [runProg.runIter, A, y, rs, rr] using htot
    have hrs_le : rs.steps ≤ S := by omega
    have hrr_le : rr.steps ≤ S := by omega
    have hrs_pos : 1 ≤ rs.steps := runProg_steps_pos A s y
    have hrs_val_le : rs.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A s y) hrs_le
    have hMy : inlineStepFactor tq ctx.length y.length rs.steps ≤ 3 * M := by
      dsimp only [M, inlineStepFactor]
      have ht : tq.eval (2 * ctx.length + rs.steps + 2) ≤ tq.eval (2 * ctx.length + S + 2) :=
        tq.mono (by omega)
      have hy : y.length = 2 * x.length + acc.length + 2 := pairWord_length x acc
      rw [hy]
      omega
    have hstep_s : (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps ≤
        3 * Cs * M * rs.steps := by
      calc
        (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps
          ≤ Cs * inlineStepFactor tq ctx.length y.length rs.steps * rs.steps := hs_steps y
        _ ≤ Cs * (3 * M) * rs.steps :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMy)
        _ = 3 * Cs * M * rs.steps := by ring
    let reshape : OracleProg :=
      OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))
    have hreshape_val : (runProg O reshape (pairWord (pairWord ctx x) acc)).val =
        pairWord ctx y := by
      simp [reshape, runProg, runProg_pair_val, y]
    have hreshape_steps : (runProg O reshape (pairWord (pairWord ctx x) acc)).steps ≤ 100 * M := by
      have hlen : (pairWord (pairWord ctx x) acc).length =
          4 * ctx.length + 2 * x.length + acc.length + 6 := by
        simp [pairWord_length]; omega
      simp only [reshape, runProg_pair_steps, runProg_pair_val, runProg, fstWord_pairWord,
        sndWord_pairWord, pairWord_length, hlen]
      dsimp only [M]
      unfold inlineStepFactor
      omega
    have hih := runIter_inlineOracleCtx_steps O q s tq ctx x hs_val Cs hs_steps
      n rs.val S hrs_val_le hrr_le
    have hcomp_val : (runProg O (.comp (inlineOracleCtx q s) reshape)
        (pairWord (pairWord ctx x) acc)).val = rs.val := by
      simp only [runProg, hreshape_val]
      exact hs_val y
    have hcomp_steps : (runProg O (.comp (inlineOracleCtx q s) reshape)
        (pairWord (pairWord ctx x) acc)).steps ≤ (3 * Cs + 100) * M * rs.steps + 1 := by
      simp only [runProg, hreshape_val]
      have h100 : 100 * M ≤ 100 * M * rs.steps := Nat.le_mul_of_pos_right _ hrs_pos
      calc
        (runProg O reshape (pairWord (pairWord ctx x) acc)).steps +
          (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps + 1
          ≤ 100 * M + 3 * Cs * M * rs.steps + 1 := by omega
        _ ≤ 100 * M * rs.steps + 3 * Cs * M * rs.steps + 1 := by omega
        _ = (3 * Cs + 100) * M * rs.steps + 1 := by ring
    have hMpos : 1 ≤ M := by dsimp only [M, inlineStepFactor]; omega
    simp only [runProg.runIter]
    change (runProg O (.comp (inlineOracleCtx q s) reshape)
        (pairWord (pairWord ctx x) acc)).steps +
      (runProg.runIter O (.comp (inlineOracleCtx q s) reshape) (pairWord ctx x) n
        (runProg O (.comp (inlineOracleCtx q s) reshape)
          (pairWord (pairWord ctx x) acc)).val).steps + 1 ≤
      (3 * Cs + 120) * M * (rs.steps + rr.steps + 1)
    rw [hcomp_val]
    have h2 : 2 ≤ (3 * Cs + 120) * M := by nlinarith
    have hexp : (3 * Cs + 120) * M * (rs.steps + rr.steps + 1) =
        (3 * Cs + 100) * M * rs.steps + (3 * Cs + 120) * M * rr.steps +
        20 * M * rs.steps + (3 * Cs + 120) * M := by ring
    have hih' : (runProg.runIter O (.comp (inlineOracleCtx q s) reshape) (pairWord ctx x) n rs.val).steps ≤
        (3 * Cs + 120) * M * rr.steps := hih
    omega

/-- Uniform polynomial step overhead theorem for `inlineOracleCtx`: for every fixed AST `p`,
there exists a constant `C` such that running `inlineOracleCtx q p` on `pairWord ctx x` takes
at most `C * inlineStepFactor tq |ctx| |x| S * S` steps, where `S` is the step count of `p`
under the induced oracle. -/
theorem runProg_inlineOracleCtx_steps (p : OracleProg) :
    ∃ C : Nat, ∀ (O : Oracle) (q : OracleProg) (tq : PolyBound) (ctx x : Word),
      UniformPolyClocked q tq →
      (∀ w, (runProg O q (pairWord ctx w)).val = [inducedOracle O q ctx w]) →
      (runProg O (inlineOracleCtx q p) (pairWord ctx x)).steps ≤
        C * inlineStepFactor tq ctx.length x.length
          (runProg (inducedOracle O q ctx) p x).steps *
          (runProg (inducedOracle O q ctx) p x).steps := by
  induction p with
  | const w =>
    refine ⟨1, fun O q tq ctx x _ _ => ?_⟩
    simp only [inlineOracleCtx, runProg, Nat.one_mul]
    have hM : 1 ≤ inlineStepFactor tq ctx.length x.length (w.length + 1) := by
      unfold inlineStepFactor; omega
    exact Nat.le_mul_of_pos_left _ hM
  | id =>
    refine ⟨6, fun O q tq ctx x _ _ => ?_⟩
    simp only [inlineOracleCtx, runProg, pairWord_length]
    unfold inlineStepFactor
    nlinarith
  | cons _ p ih | isNil p ih | head p ih | tail p ih | notB p ih =>
    rcases ih with ⟨Cp, hCp⟩
    refine ⟨Cp + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg]
    exact step_unary_combine (hCp O q tq ctx x htq hbit)
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _))
      (by unfold inlineStepFactor; omega)
  | escape p ih =>
    rcases ih with ⟨Cp, hCp⟩
    refine ⟨Cp + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg, runProg_inlineOracleCtx_val O q ctx hbit p x]
    let sp := (runProg (inducedOracle O q ctx) p x).steps
    let dp := 2 * (runProg (inducedOracle O q ctx) p x).val.length + 1
    have h := step_unary_combine (d := dp) (hCp O q tq ctx x htq hbit)
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_right sp dp))
      (by unfold inlineStepFactor; omega)
    have h1 : sp + 2 * (runProg (inducedOracle O q ctx) p x).val.length + 1 = sp + dp := by
      dsimp only [dp]; omega
    rw [show (runProg (inducedOracle O q ctx) p x).steps +
        2 * (runProg (inducedOracle O q ctx) p x).val.length + 1 = sp + dp from h1]
    exact Nat.le_trans (by dsimp only [dp]; omega) h
  | fst p ih | snd p ih =>
    rcases ih with ⟨Cp, hCp⟩
    refine ⟨Cp + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg, runProg_inlineOracleCtx_val O q ctx hbit p x]
    let sp := (runProg (inducedOracle O q ctx) p x).steps
    let dp := (runProg (inducedOracle O q ctx) p x).val.length + 1
    have h := step_unary_combine (d := dp) (hCp O q tq ctx x htq hbit)
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_right sp dp))
      (by unfold inlineStepFactor; omega)
    have h1 : sp + (runProg (inducedOracle O q ctx) p x).val.length + 1 = sp + dp := by
      dsimp only [dp]; omega
    rw [show (runProg (inducedOracle O q ctx) p x).steps +
        (runProg (inducedOracle O q ctx) p x).val.length + 1 = sp + dp from h1]
    exact Nat.le_trans (by dsimp only [dp]; omega) h
  | andB p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂ + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg]
    exact step_binary_combine (d := 1) (hC₁ O q tq ctx x htq hbit) (hC₂ O q tq ctx x htq hbit)
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (by omega))
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (by omega))
      (by unfold inlineStepFactor; omega)
  | append p₁ p₂ ih₁ ih₂ | eqWord p₁ p₂ ih₁ ih₂ | lenLe p₁ p₂ ih₁ ih₂
  | xorWord p₁ p₂ ih₁ ih₂ | takeLen p₁ p₂ ih₁ ih₂ | dropLen p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂ + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg, runProg_inlineOracleCtx_val O q ctx hbit p₁ x,
      runProg_inlineOracleCtx_val O q ctx hbit p₂ x]
    let s₁ := (runProg (inducedOracle O q ctx) p₁ x).steps
    let s₂ := (runProg (inducedOracle O q ctx) p₂ x).steps
    let d := (runProg (inducedOracle O q ctx) p₁ x).val.length +
      (runProg (inducedOracle O q ctx) p₂ x).val.length + 1
    have h := step_binary_combine (d := d) (hC₁ O q tq ctx x htq hbit) (hC₂ O q tq ctx x htq hbit)
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show s₁ ≤ s₁ + s₂ + d by omega))
      (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show s₂ ≤ s₁ + s₂ + d by omega))
      (by unfold inlineStepFactor; omega)
    rw [show (runProg (inducedOracle O q ctx) p₁ x).steps +
        (runProg (inducedOracle O q ctx) p₂ x).steps +
        (runProg (inducedOracle O q ctx) p₁ x).val.length +
        (runProg (inducedOracle O q ctx) p₂ x).val.length + 1 = s₁ + s₂ + d by dsimp only [s₁, s₂, d]; omega]
    exact Nat.le_trans (by dsimp only [d]; omega) h
  | comp g f ihg ihf =>
    rcases ihg with ⟨Cg, hCg⟩; rcases ihf with ⟨Cf, hCf⟩
    refine ⟨Cf + 2 * Cg + 24, fun O q tq ctx x htq hbit => ?_⟩
    let A := inducedOracle O q ctx
    let rf := runProg A f x
    let rg := runProg A g rf.val
    let S := rf.steps + rg.steps + 1
    let M := inlineStepFactor tq ctx.length x.length S
    have hvf := runProg_inlineOracleCtx_val O q ctx hbit f x
    have hf : (runProg O (inlineOracleCtx q f) (pairWord ctx x)).steps ≤ Cf * M * rf.steps :=
      step_mul_mono (hCf O q tq ctx x htq hbit)
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show rf.steps ≤ S by omega))
        (Nat.le_refl _)
    have hfv_le : rf.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A f x) (show rf.steps ≤ S by omega)
    have hmg : inlineStepFactor tq ctx.length rf.val.length rg.steps ≤ 2 * M := by
      dsimp only [M]; unfold inlineStepFactor
      have ht : tq.eval (2 * ctx.length + rg.steps + 2) ≤ tq.eval (2 * ctx.length + S + 2) :=
        tq.mono (show 2 * ctx.length + rg.steps + 2 ≤ 2 * ctx.length + S + 2 by omega)
      have hrg : rg.steps ≤ S := by dsimp only [S]; omega
      omega
    have hg : (runProg O (inlineOracleCtx q g) (pairWord ctx rf.val)).steps ≤
        2 * Cg * M * rg.steps := by
      calc
        (runProg O (inlineOracleCtx q g) (pairWord ctx rf.val)).steps
          ≤ Cg * inlineStepFactor tq ctx.length rf.val.length rg.steps * rg.steps :=
            hCg O q tq ctx rf.val htq hbit
        _ ≤ Cg * (2 * M) * rg.steps := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmg)
        _ = 2 * Cg * M * rg.steps := by ring
    have hpair_ov : (pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        4 * ctx.length + rf.val.length + 7 ≤ 24 * M := by
      rw [pairWord_length]
      dsimp only [M]
      unfold inlineStepFactor
      omega
    simp only [inlineOracleCtx, runProg, runProg_pair_val, runProg_pair_steps, fstWord_pairWord,
      hvf]
    have hexp : (Cf + 2 * Cg + 24) * M * (rf.steps + rg.steps + 1) =
        Cf * M * rf.steps + 2 * Cg * M * rg.steps + 24 * M +
        (Cf * M * rg.steps + Cf * M + 2 * Cg * M * rf.steps + 2 * Cg * M +
          24 * M * rf.steps + 24 * M * rg.steps) := by ring
    have hgoal : ((pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        (runProg O (inlineOracleCtx q f) (pairWord ctx x)).steps +
        4 * ctx.length + rf.val.length + 6) +
        (runProg O (inlineOracleCtx q g) (pairWord ctx rf.val)).steps + 1 ≤
        (Cf + 2 * Cg + 24) * M * (rf.steps + rg.steps + 1) := by omega
    simpa only [A, rf, rg, S, M] using hgoal
  | ite c t e ihc iht ihe =>
    rcases ihc with ⟨Cc, hCc⟩; rcases iht with ⟨Ct, hCt⟩; rcases ihe with ⟨Ce, hCe⟩
    refine ⟨Cc + Ct + Ce + 1, fun O q tq ctx x htq hbit => ?_⟩
    simp only [inlineOracleCtx, runProg, runProg_inlineOracleCtx_val O q ctx hbit c x]
    split_ifs <;>
    · dsimp only
      exact Nat.le_trans (step_binary_combine (d := 1) (hCc O q tq ctx x htq hbit)
        (by first | exact hCt O q tq ctx x htq hbit | exact hCe O q tq ctx x htq hbit)
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (by omega))
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (by omega))
        (by unfold inlineStepFactor; omega))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  | iter b i s ihb ihi ihs =>
    rcases ihb with ⟨Cb, hCb⟩; rcases ihi with ⟨Ci, hCi⟩; rcases ihs with ⟨Cs, hCs⟩
    refine ⟨Cb + Ci + 3 * Cs + 125, fun O q tq ctx x htq hbit => ?_⟩
    let A := inducedOracle O q ctx
    let rb := runProg A b x
    let ri := runProg A i x
    let rit := runProg.runIter A s x rb.val.length ri.val
    let S := rb.steps + ri.steps + rit.steps + 1
    let M := inlineStepFactor tq ctx.length x.length S
    have hvb := runProg_inlineOracleCtx_val O q ctx hbit b x
    have hvi := runProg_inlineOracleCtx_val O q ctx hbit i x
    have hb : (runProg O (inlineOracleCtx q b) (pairWord ctx x)).steps ≤ Cb * M * rb.steps :=
      step_mul_mono (hCb O q tq ctx x htq hbit)
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show rb.steps ≤ S by omega))
        (Nat.le_refl _)
    have hi : (runProg O (inlineOracleCtx q i) (pairWord ctx x)).steps ≤ Ci * M * ri.steps :=
      step_mul_mono (hCi O q tq ctx x htq hbit)
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show ri.steps ≤ S by omega))
        (Nat.le_refl _)
    have hri_len : ri.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A i x) (show ri.steps ≤ S by omega)
    have hit := runIter_inlineOracleCtx_steps O q s tq ctx x
      (runProg_inlineOracleCtx_val O q ctx hbit s) Cs
      (fun y => hCs O q tq ctx y htq hbit) rb.val.length ri.val S hri_len
      (show rit.steps ≤ S by omega)
    have hM : 1 ≤ M := by unfold M inlineStepFactor; omega
    simp only [inlineOracleCtx, runProg, hvb, hvi]
    have h1 : Cb * M * rb.steps + Ci * M * ri.steps + (3 * Cs + 120) * M * rit.steps + M ≤
        (Cb + Ci + 3 * Cs + 125) * M * (rb.steps + ri.steps + rit.steps + 1) := by
      have hexp : (Cb + Ci + 3 * Cs + 125) * M * (rb.steps + ri.steps + rit.steps + 1) =
          Cb * M * rb.steps + Ci * M * ri.steps + (3 * Cs + 120) * M * rit.steps + M +
          (Cb * M * (ri.steps + rit.steps + 1) + Ci * M * (rb.steps + rit.steps + 1) +
            (3 * Cs + 120) * M * (rb.steps + ri.steps + 1) +
            5 * M * (rb.steps + ri.steps + rit.steps) + 4 * M) := by ring
      omega
    have hit' : (runProg.runIter O (.comp (inlineOracleCtx q s)
        (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))))
        (pairWord ctx x) rb.val.length ri.val).steps ≤ (3 * Cs + 120) * M * rit.steps := hit
    have hgoal : (runProg O (inlineOracleCtx q b) (pairWord ctx x)).steps +
        (runProg O (inlineOracleCtx q i) (pairWord ctx x)).steps +
        (runProg.runIter O (.comp (inlineOracleCtx q s)
          (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.snd .id))))
          (pairWord ctx x) rb.val.length ri.val).steps + 1 ≤
        (Cb + Ci + 3 * Cs + 125) * M * (rb.steps + ri.steps + rit.steps + 1) := by omega
    simpa only [A, rb, ri, rit, S, M] using hgoal
  | query arg ih =>
    rcases ih with ⟨Ca, hCa⟩
    refine ⟨Ca + 25, fun O q tq ctx x htq hbit => ?_⟩
    let A := inducedOracle O q ctx
    let ra := runProg A arg x
    let S := ra.steps + ra.val.length + 1
    let M := inlineStepFactor tq ctx.length x.length S
    have hva := runProg_inlineOracleCtx_val O q ctx hbit arg x
    have ha : (runProg O (inlineOracleCtx q arg) (pairWord ctx x)).steps ≤ Ca * M * ra.steps :=
      step_mul_mono (hCa O q tq ctx x htq hbit)
        (inlineStepFactor_mono tq (Nat.le_refl _) (Nat.le_refl _) (show ra.steps ≤ S by omega))
        (Nat.le_refl _)
    have hq_steps : (runProg O q (pairWord ctx ra.val)).steps ≤ M := by
      have h1 := htq O (pairWord ctx ra.val)
      have h2 : (pairWord ctx ra.val).length ≤ 2 * ctx.length + S + 2 := by
        simp only [pairWord_length]; dsimp only [S]; omega
      have h3 := tq.mono h2
      unfold M inlineStepFactor
      omega
    have hpair_ov : (pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        4 * ctx.length + ra.val.length + 7 ≤ 24 * M := by
      rw [pairWord_length]
      have hral : ra.val.length ≤ S := by dsimp only [S]; omega
      unfold M inlineStepFactor
      omega
    simp only [inlineOracleCtx, runProg, runProg_pair_val, runProg_pair_steps, fstWord_pairWord,
      hva]
    have hexp : (Ca + 25) * M * (ra.steps + ra.val.length + 1) =
        Ca * M * ra.steps + 25 * M +
        (Ca * M * (ra.val.length + 1) + 25 * M * (ra.steps + ra.val.length)) := by ring
    have hgoal : ((pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        (runProg O (inlineOracleCtx q arg) (pairWord ctx x)).steps +
        4 * ctx.length + ra.val.length + 6) +
        (runProg O q (pairWord ctx ra.val)).steps + 1 ≤
        (Ca + 25) * M * (ra.steps + ra.val.length + 1) := by omega
    simpa only [A, ra, S, M] using hgoal

/-- Convenient wrapper turning a uniform polynomial bound on `p` and `q` into a single `PolyBound`
for `inlineOracleCtx q p` applied to `pairWord (ctxProg z) (argProg z)`. -/
theorem uniformPolyClocked_inlineOracleCtx {p q ctxProg argProg : OracleProg}
    {tp tq tc ta : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq)
    (hc : UniformPolyClocked ctxProg tc) (ha : UniformPolyClocked argProg ta)
    (hbit : ∀ O z w, (runProg O q (pairWord (runProg O ctxProg z).val w)).val =
      [inducedOracle O q (runProg O ctxProg z).val w]) :
    ∃ T : PolyBound,
      UniformPolyClocked (.comp (inlineOracleCtx q p) (OracleProg.pair ctxProg argProg)) T := by
  obtain ⟨C, hC⟩ := runProg_inlineOracleCtx_steps p
  let sBound : PolyBound := tp.comp ta
  let qArgBound : PolyBound := (tc.scale 2).add (sBound.add (PolyBound.const 2))
  let mBound : PolyBound :=
    (tq.comp qArgBound).add (tc.add (ta.add (sBound.add (PolyBound.const 1))))
  let pairBound : PolyBound := (tc.scale 5).add ((ta.scale 2).add (PolyBound.const 7))
  let T : PolyBound := pairBound.add ((mBound.mul sBound).scale C)
  refine ⟨T, fun O z => ?_⟩
  let ctx := (runProg O ctxProg z).val
  let x := (runProg O argProg z).val
  have hcz : (runProg O ctxProg z).steps ≤ tc.eval z.length := hc O z
  have haz : (runProg O argProg z).steps ≤ ta.eval z.length := ha O z
  have hctx_len : ctx.length ≤ tc.eval z.length :=
    Nat.le_trans (runProg_val_length_le_steps O ctxProg z) hcz
  have hx_len : x.length ≤ ta.eval z.length :=
    Nat.le_trans (runProg_val_length_le_steps O argProg z) haz
  have hS_le : (runProg (inducedOracle O q ctx) p x).steps ≤ sBound.eval z.length :=
    Nat.le_trans (hp _ x) (Nat.le_trans (tp.mono hx_len) (tp.eval_comp_le ta z.length))
  have hqArg : 2 * ctx.length + (runProg (inducedOracle O q ctx) p x).steps + 2 ≤
      qArgBound.eval z.length := by
    have h1 := (tc.scale 2).eval_add_le (sBound.add (PolyBound.const 2)) z.length
    have h2 := sBound.eval_add_le (PolyBound.const 2) z.length
    rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2; dsimp only [qArgBound]; omega
  have hM_le : inlineStepFactor tq ctx.length x.length (runProg (inducedOracle O q ctx) p x).steps ≤
      mBound.eval z.length := by
    have htq' := Nat.le_trans (tq.mono hqArg) (tq.eval_comp_le qArgBound z.length)
    have h1 := (tq.comp qArgBound).eval_add_le (tc.add (ta.add (sBound.add (PolyBound.const 1)))) z.length
    have h2 := tc.eval_add_le (ta.add (sBound.add (PolyBound.const 1))) z.length
    have h3 := ta.eval_add_le (sBound.add (PolyBound.const 1)) z.length
    have h4 := sBound.eval_add_le (PolyBound.const 1) z.length
    rw [PolyBound.eval_const] at h4; unfold inlineStepFactor; dsimp only [mBound]; omega
  have hpair_le : (runProg O (OracleProg.pair ctxProg argProg) z).steps + 1 ≤
      pairBound.eval z.length := by
    rw [runProg_pair_steps]
    have h1 := (tc.scale 5).eval_add_le ((ta.scale 2).add (PolyBound.const 7)) z.length
    have h2 := (ta.scale 2).eval_add_le (PolyBound.const 7) z.length
    rw [PolyBound.eval_scale] at h1 h2; rw [PolyBound.eval_const] at h2
    dsimp only [pairBound, ctx, x] at hctx_len hx_len ⊢; omega
  have hinl := hC O q tq ctx x hq (hbit O z)
  have hmul_le : C * inlineStepFactor tq ctx.length x.length
      (runProg (inducedOracle O q ctx) p x).steps * (runProg (inducedOracle O q ctx) p x).steps ≤
      ((mBound.mul sBound).scale C).eval z.length := by
    rw [PolyBound.eval_scale, PolyBound.eval_mul]
    calc _ ≤ C * mBound.eval z.length * sBound.eval z.length :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hM_le) hS_le
      _ = C * (mBound.eval z.length * sBound.eval z.length) := by ring
  have hsum := pairBound.eval_add_le ((mBound.mul sBound).scale C) z.length
  simp only [runProg, runProg_pair_val]
  change (runProg O (OracleProg.pair ctxProg argProg) z).steps +
      (runProg O (inlineOracleCtx q p) (pairWord ctx x)).steps + 1 ≤
    (pairBound.add ((mBound.mul sBound).scale C)).eval z.length
  omega

/-- Parameterless oracle inlining: replaces every `.query arg` in `p` by `normalizeBoolProg q`
applied to `arg`. -/
def inlineOracle (q p : OracleProg) : OracleProg :=
  .comp (inlineOracleCtx (.comp (normalizeBoolProg q) (.snd .id)) p) (OracleProg.pair (.const []) .id)

/-- If `q` is oracle-free, `inlineOracle q p` is oracle-free. -/
theorem inlineOracle_isOracleFree (q p : OracleProg) (hq : q.isOracleFree = true) :
    (inlineOracle q p).isOracleFree = true := by
  unfold inlineOracle
  simp only [OracleProg.isOracleFree, OracleProg.isOracleFree_pair, Bool.and_true]
  exact inlineOracleCtx_isOracleFree _ (by simp [OracleProg.isOracleFree, hq]) p

/-- Exact output value of `inlineOracle q p`. -/
theorem runProg_inlineOracle_val (O : Oracle) (q p : OracleProg) (x : Word) :
    (runProg O (inlineOracle q p) x).val =
      (runProg (fun w => wordToBool (runProg O q w).val) p x).val := by
  unfold inlineOracle
  simp only [runProg, runProg_pair_val]
  have hbit : ∀ w, (runProg O (.comp (normalizeBoolProg q) (.snd .id)) (pairWord [] w)).val =
      [inducedOracle O (.comp (normalizeBoolProg q) (.snd .id)) [] w] := by
    intro w
    simp [inducedOracle, runProg]
  have h := runProg_inlineOracleCtx_val O (.comp (normalizeBoolProg q) (.snd .id)) [] hbit p x
  have hind : inducedOracle O (.comp (normalizeBoolProg q) (.snd .id)) [] =
      fun w => wordToBool (runProg O q w).val := by
    funext w; simp [inducedOracle, runProg]
  rw [hind] at h
  exact h

/-- Uniform polynomial clocking of `inlineOracle q p`. -/
theorem uniformPolyClocked_inlineOracle {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    ∃ T : PolyBound, UniformPolyClocked (inlineOracle q p) T := by
  let q' : OracleProg := .comp (normalizeBoolProg q) (.snd .id)
  have hq' : UniformPolyClocked q' ((PolyBound.lin.scale 3).add (tq.add (PolyBound.const 4))) := by
    intro O u
    simp only [q', runProg, runProg_normalizeBoolProg_steps]
    have h1 := hq O (sndWord u)
    have h2 : tq.eval (sndWord u).length ≤ tq.eval u.length := tq.mono (sndWord_length_le u)
    have h3 := (PolyBound.lin.scale 3).eval_add_le (tq.add (PolyBound.const 4)) u.length
    have h4 := tq.eval_add_le (PolyBound.const 4) u.length
    rw [PolyBound.eval_scale, PolyBound.eval_lin] at h3
    rw [PolyBound.eval_const] at h4
    omega
  have hc : UniformPolyClocked (.const []) (PolyBound.const 1) := by
    intro O u; simp [runProg]
  have ha : UniformPolyClocked .id PolyBound.lin := by
    intro O u; simp [runProg]
  have hbit : ∀ O z w,
      (runProg O q' (pairWord (runProg O (.const []) z).val w)).val =
        [inducedOracle O q' (runProg O (.const []) z).val w] := by
    intro O z w; simp [q', inducedOracle, runProg]
  exact uniformPolyClocked_inlineOracleCtx hp hq' hc ha hbit

/-- Syntactic companion to `inlineOracleCtx`: returns `[true]` iff every oracle query `w` issued
by `p` under `inducedOracle O q ctx` satisfies `wordToBool (runProg O pred (pairWord ctx w)).val = true`. -/
def allQueriesOkCtx (q pred : OracleProg) : OracleProg → OracleProg
  | .const _ => .const [true]
  | .id => .const [true]
  | .cons _ p => allQueriesOkCtx q pred p
  | .isNil p => allQueriesOkCtx q pred p
  | .head p => allQueriesOkCtx q pred p
  | .tail p => allQueriesOkCtx q pred p
  | .notB p => allQueriesOkCtx q pred p
  | .andB p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .escape p => allQueriesOkCtx q pred p
  | .append p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .fst p => allQueriesOkCtx q pred p
  | .snd p => allQueriesOkCtx q pred p
  | .eqWord p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .lenLe p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .xorWord p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .takeLen p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .dropLen p₁ p₂ => .andB (allQueriesOkCtx q pred p₁) (allQueriesOkCtx q pred p₂)
  | .comp g f =>
    .andB (allQueriesOkCtx q pred f)
      (.comp (allQueriesOkCtx q pred g) (OracleProg.pair (.fst .id) (inlineOracleCtx q f)))
  | .ite c t e =>
    .andB (allQueriesOkCtx q pred c)
      (.ite (inlineOracleCtx q c) (allQueriesOkCtx q pred t) (allQueriesOkCtx q pred e))
  | .iter b i s =>
    let reshape : OracleProg :=
      OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))
    let stepPair : OracleProg :=
      OracleProg.pair (.comp (inlineOracleCtx q s) reshape)
        (.andB (.snd (.snd .id)) (.comp (allQueriesOkCtx q pred s) reshape))
    .andB (.andB (allQueriesOkCtx q pred b) (allQueriesOkCtx q pred i))
      (.snd (.iter (inlineOracleCtx q b) (OracleProg.pair (inlineOracleCtx q i) (.const [true]))
        stepPair))
  | .query arg =>
    .andB (allQueriesOkCtx q pred arg)
      (.comp pred (OracleProg.pair (.fst .id) (inlineOracleCtx q arg)))

/-- If `q` and `pred` are oracle-free, `allQueriesOkCtx q pred p` is oracle-free. -/
theorem allQueriesOkCtx_isOracleFree (q pred : OracleProg)
    (hq : q.isOracleFree = true) (hpred : pred.isOracleFree = true) :
    ∀ p : OracleProg, (allQueriesOkCtx q pred p).isOracleFree = true
  | .const _ | .id => rfl
  | .cons _ p | .isNil p | .head p | .tail p | .notB p | .escape p | .fst p | .snd p =>
    allQueriesOkCtx_isOracleFree q pred hq hpred p
  | .andB p₁ p₂ | .append p₁ p₂ | .eqWord p₁ p₂ | .lenLe p₁ p₂
  | .xorWord p₁ p₂ | .takeLen p₁ p₂ | .dropLen p₁ p₂ => by
    simp [allQueriesOkCtx, OracleProg.isOracleFree,
      allQueriesOkCtx_isOracleFree q pred hq hpred p₁,
      allQueriesOkCtx_isOracleFree q pred hq hpred p₂]
  | .comp g f => by
    simp [allQueriesOkCtx, OracleProg.isOracleFree,
      allQueriesOkCtx_isOracleFree q pred hq hpred f,
      allQueriesOkCtx_isOracleFree q pred hq hpred g,
      inlineOracleCtx_isOracleFree q hq f]
  | .ite c t e => by
    simp [allQueriesOkCtx, OracleProg.isOracleFree,
      allQueriesOkCtx_isOracleFree q pred hq hpred c,
      allQueriesOkCtx_isOracleFree q pred hq hpred t,
      allQueriesOkCtx_isOracleFree q pred hq hpred e,
      inlineOracleCtx_isOracleFree q hq c]
  | .iter b i s => by
    simp [allQueriesOkCtx, OracleProg.isOracleFree,
      allQueriesOkCtx_isOracleFree q pred hq hpred b,
      allQueriesOkCtx_isOracleFree q pred hq hpred i,
      allQueriesOkCtx_isOracleFree q pred hq hpred s,
      inlineOracleCtx_isOracleFree q hq b,
      inlineOracleCtx_isOracleFree q hq i,
      inlineOracleCtx_isOracleFree q hq s]
  | .query arg => by
    simp [allQueriesOkCtx, OracleProg.isOracleFree, hpred,
      allQueriesOkCtx_isOracleFree q pred hq hpred arg,
      inlineOracleCtx_isOracleFree q hq arg]

private theorem runIter_allQueriesOkCtx_val (O : Oracle) (q pred s : OracleProg) (ctx x : Word)
    (hs_val : ∀ y, (runProg O (inlineOracleCtx q s) (pairWord ctx y)).val =
      (runProg (inducedOracle O q ctx) s y).val)
    (hs_ok : ∀ y, (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).val =
      [(runProg (inducedOracle O q ctx) s y).queries.all
        (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)]) :
    ∀ n acc ok,
      (runProg.runIter O
        (OracleProg.pair
          (.comp (inlineOracleCtx q s)
            (OracleProg.pair (.fst (.fst .id))
              (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))))
          (.andB (.snd (.snd .id))
            (.comp (allQueriesOkCtx q pred s)
              (OracleProg.pair (.fst (.fst .id))
                (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))))))
        (pairWord ctx x) n (pairWord acc [ok])).val =
      pairWord (runProg.runIter (inducedOracle O q ctx) s x n acc).val
        [ok && (runProg.runIter (inducedOracle O q ctx) s x n acc).queries.all
          (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)]
  | 0, acc, ok => by simp [runProg.runIter]
  | n + 1, acc, ok => by
    simp only [runProg.runIter, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, hs_val, hs_ok, List.all_append]
    rw [runIter_allQueriesOkCtx_val O q pred s ctx x hs_val hs_ok n _ _]
    simp [Bool.and_assoc]

/-- Exact output value of `allQueriesOkCtx`: checks whether every query made by `p` under
`inducedOracle O q ctx` satisfies `pred` with context `ctx`. -/
theorem runProg_allQueriesOkCtx_val (O : Oracle) (q pred : OracleProg) (ctx : Word)
    (hbit : ∀ w, (runProg O q (pairWord ctx w)).val = [inducedOracle O q ctx w]) :
    ∀ (p : OracleProg) (x : Word),
      (runProg O (allQueriesOkCtx q pred p) (pairWord ctx x)).val =
        [(runProg (inducedOracle O q ctx) p x).queries.all
          (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)] := by
  intro p
  induction p with
  | const _ => intro _; simp [allQueriesOkCtx, runProg]
  | id => intro _; simp [allQueriesOkCtx, runProg]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | notB p ih | escape p ih | fst p ih | snd p ih =>
    intro x; simp [allQueriesOkCtx, runProg, ih x]
  | andB p₁ p₂ ih₁ ih₂ | append p₁ p₂ ih₁ ih₂ | eqWord p₁ p₂ ih₁ ih₂ | lenLe p₁ p₂ ih₁ ih₂
  | xorWord p₁ p₂ ih₁ ih₂ | takeLen p₁ p₂ ih₁ ih₂ | dropLen p₁ p₂ ih₁ ih₂ =>
    intro x; simp [allQueriesOkCtx, runProg, ih₁ x, ih₂ x]
  | comp g f ihg ihf =>
    intro x
    simp only [allQueriesOkCtx, runProg, runProg_pair_val, fstWord_pairWord,
      runProg_inlineOracleCtx_val O q ctx hbit f x, ihf x, ihg _, wordToBool_singleton,
      List.all_append]
  | ite c t e ihc iht ihe =>
    intro x
    simp only [allQueriesOkCtx, runProg, runProg_inlineOracleCtx_val O q ctx hbit c x, ihc x]
    split_ifs <;> simp [iht, ihe]
  | iter b i s ihb ihi ihs =>
    intro x
    simp only [allQueriesOkCtx, runProg, runProg_pair_val,
      runProg_inlineOracleCtx_val O q ctx hbit b x,
      runProg_inlineOracleCtx_val O q ctx hbit i x, ihb x, ihi x]
    rw [runIter_allQueriesOkCtx_val O q pred s ctx x
      (runProg_inlineOracleCtx_val O q ctx hbit s) ihs _ _ true]
    simp [Bool.and_assoc]
  | query arg ih =>
    intro x
    simp only [allQueriesOkCtx, runProg, runProg_pair_val, fstWord_pairWord,
      runProg_inlineOracleCtx_val O q ctx hbit arg x, ih x, wordToBool_singleton,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- Combined step overhead factor for `allQueriesOkCtx`. -/
def allQueriesStepFactor (tq tpred : PolyBound) (ctxLen xLen S : Nat) : Nat :=
  tq.eval (2 * ctxLen + S + 2) + tpred.eval (2 * ctxLen + S + 2) + ctxLen + xLen + S + 1

private theorem allQueriesStepFactor_mono (tq tpred : PolyBound) {c₁ c₂ x₁ x₂ s₁ s₂ : Nat}
    (hc : c₁ ≤ c₂) (hx : x₁ ≤ x₂) (hs : s₁ ≤ s₂) :
    allQueriesStepFactor tq tpred c₁ x₁ s₁ ≤ allQueriesStepFactor tq tpred c₂ x₂ s₂ := by
  unfold allQueriesStepFactor
  have h1 := tq.mono (show 2 * c₁ + s₁ + 2 ≤ 2 * c₂ + s₂ + 2 by omega)
  have h2 := tpred.mono (show 2 * c₁ + s₁ + 2 ≤ 2 * c₂ + s₂ + 2 by omega)
  omega

private theorem inlineStepFactor_le_allQueriesStepFactor (tq tpred : PolyBound) (c x s : Nat) :
    inlineStepFactor tq c x s ≤ allQueriesStepFactor tq tpred c x s := by
  unfold inlineStepFactor allQueriesStepFactor; omega

private theorem runIter_allQueriesOkCtx_steps (O : Oracle) (q pred s : OracleProg)
    (tq tpred : PolyBound) (ctx x : Word)
    (hs_val : ∀ y, (runProg O (inlineOracleCtx q s) (pairWord ctx y)).val =
      (runProg (inducedOracle O q ctx) s y).val)
    (hs_ok : ∀ y, (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).val =
      [(runProg (inducedOracle O q ctx) s y).queries.all
        (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)])
    (Cs Cok : Nat)
    (hs_steps : ∀ y, (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps ≤
      Cs * inlineStepFactor tq ctx.length y.length
        (runProg (inducedOracle O q ctx) s y).steps *
        (runProg (inducedOracle O q ctx) s y).steps)
    (hok_steps : ∀ y, (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).steps ≤
      Cok * allQueriesStepFactor tq tpred ctx.length y.length
        (runProg (inducedOracle O q ctx) s y).steps *
        (runProg (inducedOracle O q ctx) s y).steps) :
    ∀ n acc ok S,
      acc.length ≤ S →
      (runProg.runIter (inducedOracle O q ctx) s x n acc).steps ≤ S →
      (runProg.runIter O
        (OracleProg.pair
          (.comp (inlineOracleCtx q s)
            (OracleProg.pair (.fst (.fst .id))
              (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))))
          (.andB (.snd (.snd .id))
            (.comp (allQueriesOkCtx q pred s)
              (OracleProg.pair (.fst (.fst .id))
                (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))))))
        (pairWord ctx x) n (pairWord acc [ok])).steps ≤
        (3 * Cs + 3 * Cok + 400) * allQueriesStepFactor tq tpred ctx.length x.length S *
          (runProg.runIter (inducedOracle O q ctx) s x n acc).steps
  | 0, acc, ok, S, _, _ => by
    simp only [runProg.runIter, pairWord_length, List.length_singleton]
    have hM : 1 ≤ allQueriesStepFactor tq tpred ctx.length x.length S := by
      unfold allQueriesStepFactor; omega
    have h1 : 2 * acc.length + 4 ≤ (3 * Cs + 3 * Cok + 400) * (acc.length + 1) := by nlinarith
    exact Nat.le_trans h1
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hM))
  | n + 1, acc, ok, S, hacc, htot => by
    let A := inducedOracle O q ctx
    let y := pairWord x acc
    let rs := runProg A s y
    let rr := runProg.runIter A s x n rs.val
    let M := allQueriesStepFactor tq tpred ctx.length x.length S
    have htot' : rs.steps + rr.steps + 1 ≤ S := by simpa [runProg.runIter, A, y, rs, rr] using htot
    have hrs_le : rs.steps ≤ S := by omega
    have hrr_le : rr.steps ≤ S := by omega
    have hrs_pos : 1 ≤ rs.steps := runProg_steps_pos A s y
    have hrs_val_le : rs.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A s y) hrs_le
    have hMy : allQueriesStepFactor tq tpred ctx.length y.length rs.steps ≤ 3 * M := by
      dsimp only [M, allQueriesStepFactor]
      have ht1 := tq.mono (show 2 * ctx.length + rs.steps + 2 ≤ 2 * ctx.length + S + 2 by omega)
      have ht2 := tpred.mono (show 2 * ctx.length + rs.steps + 2 ≤ 2 * ctx.length + S + 2 by omega)
      have hy : y.length = 2 * x.length + acc.length + 2 := pairWord_length x acc
      rw [hy]
      omega
    have hM_inl : inlineStepFactor tq ctx.length y.length rs.steps ≤ 3 * M :=
      Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _) hMy
    have hstep_s : (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps ≤
        3 * Cs * M * rs.steps := by
      calc
        (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps
          ≤ Cs * inlineStepFactor tq ctx.length y.length rs.steps * rs.steps := hs_steps y
        _ ≤ Cs * (3 * M) * rs.steps := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_inl)
        _ = 3 * Cs * M * rs.steps := by ring
    have hstep_ok : (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).steps ≤
        3 * Cok * M * rs.steps := by
      calc
        (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).steps
          ≤ Cok * allQueriesStepFactor tq tpred ctx.length y.length rs.steps * rs.steps :=
            hok_steps y
        _ ≤ Cok * (3 * M) * rs.steps := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMy)
        _ = 3 * Cok * M * rs.steps := by ring
    let reshape : OracleProg :=
      OracleProg.pair (.fst (.fst .id))
        (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))
    let inp := pairWord (pairWord ctx x) (pairWord acc [ok])
    have hreshape_val : (runProg O reshape inp).val = pairWord ctx y := by
      simp [reshape, inp, runProg, runProg_pair_val, y]
    have hreshape_steps : (runProg O reshape inp).steps ≤ 150 * M := by
      simp only [reshape, runProg_pair_steps, runProg_pair_val, runProg, inp, fstWord_pairWord,
        sndWord_pairWord, pairWord_length, List.length_singleton]
      dsimp only [M]
      unfold allQueriesStepFactor
      omega
    let stepPair : OracleProg :=
      OracleProg.pair (.comp (inlineOracleCtx q s) reshape)
        (.andB (.snd (.snd .id)) (.comp (allQueriesOkCtx q pred s) reshape))
    have hsp_val : (runProg O stepPair inp).val =
        pairWord rs.val
          [ok && rs.queries.all (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)] := by
      simp only [stepPair, runProg_pair_val, runProg, hreshape_val, hs_val y, hs_ok y,
        wordToBool_singleton]
      simp [inp, rs, A]
    have hsp_steps : (runProg O stepPair inp).steps ≤
        (3 * Cs + 3 * Cok + 380) * M * rs.steps := by
      have hsnd_steps : (runProg O (.snd (.snd .id)) inp).steps ≤ 40 * M := by
        simp only [runProg, inp, sndWord_pairWord, pairWord_length, List.length_singleton]
        dsimp only [M]; unfold allQueriesStepFactor; omega
      have hMpos : 1 ≤ M := by dsimp only [M]; unfold allQueriesStepFactor; omega
      have hsp_eq : (runProg O stepPair inp).steps =
          (runProg O reshape inp).steps + (runProg O (inlineOracleCtx q s) (pairWord ctx y)).steps + 1 +
          ((runProg O (.snd (.snd .id)) inp).steps +
            ((runProg O reshape inp).steps +
              (runProg O (allQueriesOkCtx q pred s) (pairWord ctx y)).steps + 1) + 1) +
          4 * rs.val.length + 1 + 6 := by
        simp only [stepPair, runProg_pair_steps, runProg, hreshape_val, hs_val y,
          List.length_singleton]
        rfl
      rw [hsp_eq]
      have hrs_val_M : rs.val.length ≤ M := by dsimp only [M, allQueriesStepFactor]; omega
      have h380 : 380 * M ≤ 380 * M * rs.steps := Nat.le_mul_of_pos_right _ hrs_pos
      have hexp : (3 * Cs + 3 * Cok + 380) * M * rs.steps =
          3 * Cs * M * rs.steps + 3 * Cok * M * rs.steps + 380 * M * rs.steps := by ring
      omega
    have hih := runIter_allQueriesOkCtx_steps O q pred s tq tpred ctx x hs_val hs_ok Cs Cok
      hs_steps hok_steps n rs.val
      (ok && rs.queries.all (fun w => wordToBool (runProg O pred (pairWord ctx w)).val))
      S hrs_val_le hrr_le
    simp only [runProg.runIter]
    change (runProg O stepPair inp).steps +
      (runProg.runIter O stepPair (pairWord ctx x) n (runProg O stepPair inp).val).steps + 1 ≤
      (3 * Cs + 3 * Cok + 400) * M * (rs.steps + rr.steps + 1)
    rw [hsp_val]
    have hMpos : 1 ≤ M := by dsimp only [M, allQueriesStepFactor]; omega
    have h2 : 1 ≤ (3 * Cs + 3 * Cok + 400) * M := by nlinarith
    have hexp : (3 * Cs + 3 * Cok + 400) * M * (rs.steps + rr.steps + 1) =
        (3 * Cs + 3 * Cok + 380) * M * rs.steps + (3 * Cs + 3 * Cok + 400) * M * rr.steps +
        20 * M * rs.steps + (3 * Cs + 3 * Cok + 400) * M := by ring
    have hih' : (runProg.runIter O stepPair (pairWord ctx x) n
        (pairWord rs.val
          [ok && rs.queries.all (fun w => wordToBool (runProg O pred (pairWord ctx w)).val)])).steps ≤
        (3 * Cs + 3 * Cok + 400) * M * rr.steps := hih
    omega

/-- Helper for `allQueriesOkCtx` unary-op step bounds. -/
private theorem allQueries_unary_step {a C : Nat} {tq tpred : PolyBound} {c x s d : Nat}
    (h : a ≤ C * allQueriesStepFactor tq tpred c x s * s) :
    a ≤ C * allQueriesStepFactor tq tpred c x (s + d) * (s + d) :=
  step_mul_mono h
    (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (Nat.le_add_right s d))
    (Nat.le_add_right s d)

/-- Helper for `allQueriesOkCtx` binary-op step bounds (avoids duplicating proofs across 6 ops). -/
private theorem allQueries_bin_step {a₁ a₂ C₁ C₂ : Nat} {tq tpred : PolyBound}
    {c x s₁ s₂ v₁ v₂ : Nat}
    (h1 : a₁ ≤ C₁ * allQueriesStepFactor tq tpred c x s₁ * s₁)
    (h2 : a₂ ≤ C₂ * allQueriesStepFactor tq tpred c x s₂ * s₂) :
    a₁ + a₂ + 1 ≤
      (C₁ + C₂ + 1) * allQueriesStepFactor tq tpred c x (s₁ + s₂ + v₁ + v₂ + 1) *
        (s₁ + s₂ + v₁ + v₂ + 1) := by
  let S := s₁ + s₂ + v₁ + v₂ + 1
  have h := step_binary_combine (d := 1) h1 h2
    (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (show s₁ ≤ S by dsimp [S]; omega))
    (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (show s₂ ≤ S by dsimp [S]; omega))
    (by unfold allQueriesStepFactor; omega)
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (show s₁ + s₂ + 1 ≤ S by dsimp [S]; omega))

/-- Helper for `allQueriesOkCtx` `ite`-branch step bounds. -/
private theorem allQueries_ite_branch {ac aci ab Cc Cci Cb Ce : Nat} {tq tpred : PolyBound}
    {c x sc sb : Nat}
    (hc : ac ≤ Cc * allQueriesStepFactor tq tpred c x sc * sc)
    (hci : aci ≤ Cci * inlineStepFactor tq c x sc * sc)
    (hb : ab ≤ Cb * allQueriesStepFactor tq tpred c x sb * sb) :
    ac + (aci + ab + 1) + 1 ≤
      (Cc + Cci + Cb + Ce + 2) * allQueriesStepFactor tq tpred c x (sc + sb + 1) * (sc + sb + 1) := by
  let M := allQueriesStepFactor tq tpred c x (sc + sb + 1)
  have hc' : ac ≤ Cc * M * sc := step_mul_mono hc
    (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (by omega)) (Nat.le_refl _)
  have hci' : aci ≤ Cci * M * sc := step_mul_mono hci
    (Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _)
      (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (by omega))) (Nat.le_refl _)
  have hb' : ab ≤ Cb * M * sb := step_mul_mono hb
    (allQueriesStepFactor_mono tq tpred (Nat.le_refl c) (Nat.le_refl x) (by omega)) (Nat.le_refl _)
  have hM : 1 ≤ M := by dsimp only [M]; unfold allQueriesStepFactor; omega
  have hexp : (Cc + Cci + Cb + Ce + 2) * M * (sc + sb + 1) =
      Cc * M * sc + Cci * M * sc + Cb * M * sb + 2 * M +
      ((Cc + Cci) * M * (sb + 1) + Cb * M * (sc + 1) + Ce * M * (sc + sb + 1) + 2 * M * (sc + sb)) := by
    ring
  dsimp only [M] at hc' hci' hb' hM hexp; omega

/-- Uniform polynomial step bound for `allQueriesOkCtx`. -/
theorem runProg_allQueriesOkCtx_steps (p : OracleProg) :
    ∃ C : Nat, ∀ (O : Oracle) (q pred : OracleProg) (tq tpred : PolyBound) (ctx x : Word),
      UniformPolyClocked q tq →
      UniformPolyClocked pred tpred →
      (∀ w, (runProg O q (pairWord ctx w)).val = [inducedOracle O q ctx w]) →
      (runProg O (allQueriesOkCtx q pred p) (pairWord ctx x)).steps ≤
        C * allQueriesStepFactor tq tpred ctx.length x.length
          (runProg (inducedOracle O q ctx) p x).steps *
          (runProg (inducedOracle O q ctx) p x).steps := by
  induction p with
  | const w =>
    exact ⟨2, fun O q pred tq tpred ctx x _ _ _ => by
      simp only [allQueriesOkCtx, runProg, List.length_singleton]
      have : 1 ≤ allQueriesStepFactor tq tpred ctx.length x.length (w.length + 1) := by
        unfold allQueriesStepFactor; omega
      nlinarith⟩
  | id =>
    exact ⟨2, fun O q pred tq tpred ctx x _ _ _ => by
      simp only [allQueriesOkCtx, runProg, List.length_singleton]
      have : 1 ≤ allQueriesStepFactor tq tpred ctx.length x.length (x.length + 1) := by
        unfold allQueriesStepFactor; omega
      nlinarith⟩
  | cons _ p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_unary_step (d := 1) (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | isNil p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_unary_step (d := 1) (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | head p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_unary_step (d := 1) (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | tail p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_unary_step (d := 1) (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | notB p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_unary_step (d := 1) (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | escape p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      rw [Nat.add_assoc]
      exact allQueries_unary_step (d := 2 * (runProg (inducedOracle O q ctx) p x).val.length + 1)
        (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | fst p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      rw [Nat.add_assoc]
      exact allQueries_unary_step (d := (runProg (inducedOracle O q ctx) p x).val.length + 1)
        (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | snd p ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      rw [Nat.add_assoc]
      exact allQueries_unary_step (d := (runProg (inducedOracle O q ctx) p x).val.length + 1)
        (hC O q pred tq tpred ctx x htq htp hbit)⟩
  | andB p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (v₁ := 0) (v₂ := 0)
        (hC₁ O q pred tq tpred ctx x htq htp hbit) (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | append p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | eqWord p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | lenLe p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | xorWord p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | takeLen p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | dropLen p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁⟩; rcases ih₂ with ⟨C₂, hC₂⟩
    exact ⟨C₁ + C₂ + 1, fun O q pred tq tpred ctx x htq htp hbit => by
      simp only [allQueriesOkCtx, runProg]
      exact allQueries_bin_step (hC₁ O q pred tq tpred ctx x htq htp hbit)
        (hC₂ O q pred tq tpred ctx x htq htp hbit)⟩
  | comp g f ihg ihf =>
    rcases ihg with ⟨Cg, hCg⟩; rcases ihf with ⟨Cf, hCf⟩
    obtain ⟨Cfi, hCfi⟩ := runProg_inlineOracleCtx_steps f
    refine ⟨Cf + Cfi + 2 * Cg + 30, fun O q pred tq tpred ctx x htq htp hbit => ?_⟩
    let A := inducedOracle O q ctx
    let rf := runProg A f x; let rg := runProg A g rf.val
    let S := rf.steps + rg.steps + 1
    let M := allQueriesStepFactor tq tpred ctx.length x.length S
    have hvf := runProg_inlineOracleCtx_val O q ctx hbit f x
    have hf : (runProg O (allQueriesOkCtx q pred f) (pairWord ctx x)).steps ≤ Cf * M * rf.steps :=
      step_mul_mono (hCf O q pred tq tpred ctx x htq htp hbit)
        (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show rf.steps ≤ S by omega))
        (Nat.le_refl _)
    have hfi : (runProg O (inlineOracleCtx q f) (pairWord ctx x)).steps ≤ Cfi * M * rf.steps :=
      step_mul_mono (hCfi O q tq ctx x htq hbit)
        (Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _)
          (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show rf.steps ≤ S by omega)))
        (Nat.le_refl _)
    have hfv_le : rf.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A f x) (show rf.steps ≤ S by omega)
    have hmg : allQueriesStepFactor tq tpred ctx.length rf.val.length rg.steps ≤ 2 * M := by
      dsimp only [M]; unfold allQueriesStepFactor
      have ht1 := tq.mono (show 2 * ctx.length + rg.steps + 2 ≤ 2 * ctx.length + S + 2 by omega)
      have ht2 := tpred.mono (show 2 * ctx.length + rg.steps + 2 ≤ 2 * ctx.length + S + 2 by omega)
      have hrg : rg.steps ≤ S := by dsimp only [S]; omega
      omega
    have hg : (runProg O (allQueriesOkCtx q pred g) (pairWord ctx rf.val)).steps ≤ 2 * Cg * M * rg.steps := by
      calc (runProg O (allQueriesOkCtx q pred g) (pairWord ctx rf.val)).steps
          ≤ Cg * allQueriesStepFactor tq tpred ctx.length rf.val.length rg.steps * rg.steps :=
            hCg O q pred tq tpred ctx rf.val htq htp hbit
        _ ≤ Cg * (2 * M) * rg.steps := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmg)
        _ = 2 * Cg * M * rg.steps := by ring
    have hpair_ov : (pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        4 * ctx.length + rf.val.length + 8 ≤ 28 * M := by
      rw [pairWord_length]; dsimp only [M]; unfold allQueriesStepFactor; omega
    simp only [allQueriesOkCtx, runProg, runProg_pair_val, runProg_pair_steps, fstWord_pairWord, hvf]
    have hexp : (Cf + Cfi + 2 * Cg + 30) * M * (rf.steps + rg.steps + 1) =
        Cf * M * rf.steps + Cfi * M * rf.steps + 2 * Cg * M * rg.steps + 30 * M +
        ((Cf + Cfi) * M * (rg.steps + 1) + 2 * Cg * M * (rf.steps + 1) +
          30 * M * (rf.steps + rg.steps)) := by ring
    have hgoal : (runProg O (allQueriesOkCtx q pred f) (pairWord ctx x)).steps +
        (((pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
          (runProg O (inlineOracleCtx q f) (pairWord ctx x)).steps +
          4 * ctx.length + rf.val.length + 6) +
          (runProg O (allQueriesOkCtx q pred g) (pairWord ctx rf.val)).steps + 1) + 1 ≤
        (Cf + Cfi + 2 * Cg + 30) * M * (rf.steps + rg.steps + 1) := by omega
    simpa only [A, rf, rg, S, M] using hgoal
  | ite c t e ihc iht ihe =>
    rcases ihc with ⟨Cc, hCc⟩; rcases iht with ⟨Ct, hCt⟩; rcases ihe with ⟨Ce, hCe⟩
    obtain ⟨Cci, hCci⟩ := runProg_inlineOracleCtx_steps c
    refine ⟨Cc + Cci + Ct + Ce + 2, fun O q pred tq tpred ctx x htq htp hbit => ?_⟩
    have hvc := runProg_inlineOracleCtx_val O q ctx hbit c x
    simp only [allQueriesOkCtx, runProg, hvc]
    split_ifs
    · exact allQueries_ite_branch (Ce := Ce) (hCc O q pred tq tpred ctx x htq htp hbit)
        (hCci O q tq ctx x htq hbit) (hCt O q pred tq tpred ctx x htq htp hbit)
    · have h := allQueries_ite_branch (Ce := Ct) (hCc O q pred tq tpred ctx x htq htp hbit)
        (hCci O q tq ctx x htq hbit) (hCe O q pred tq tpred ctx x htq htp hbit)
      have heq : Cc + Cci + Ce + Ct + 2 = Cc + Cci + Ct + Ce + 2 := by omega
      rwa [heq] at h
  | iter b i s ihb ihi ihs =>
    rcases ihb with ⟨Cb, hCb⟩; rcases ihi with ⟨Ci, hCi⟩; rcases ihs with ⟨Cs, hCs⟩
    obtain ⟨Cbi, hCbi⟩ := runProg_inlineOracleCtx_steps b
    obtain ⟨Cii, hCii⟩ := runProg_inlineOracleCtx_steps i
    obtain ⟨Csi, hCsi⟩ := runProg_inlineOracleCtx_steps s
    refine ⟨Cb + Ci + Cbi + Cii + 3 * Csi + 3 * Cs + 430,
      fun O q pred tq tpred ctx x htq htp hbit => ?_⟩
    let A := inducedOracle O q ctx
    let rb := runProg A b x
    let ri := runProg A i x
    let rit := runProg.runIter A s x rb.val.length ri.val
    let S := rb.steps + ri.steps + rit.steps + 1
    let M := allQueriesStepFactor tq tpred ctx.length x.length S
    have hvb := runProg_inlineOracleCtx_val O q ctx hbit b x
    have hvi := runProg_inlineOracleCtx_val O q ctx hbit i x
    have hb : (runProg O (allQueriesOkCtx q pred b) (pairWord ctx x)).steps ≤ Cb * M * rb.steps :=
      step_mul_mono (hCb O q pred tq tpred ctx x htq htp hbit)
        (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show rb.steps ≤ S by omega))
        (Nat.le_refl _)
    have hi : (runProg O (allQueriesOkCtx q pred i) (pairWord ctx x)).steps ≤ Ci * M * ri.steps :=
      step_mul_mono (hCi O q pred tq tpred ctx x htq htp hbit)
        (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show ri.steps ≤ S by omega))
        (Nat.le_refl _)
    have hbi : (runProg O (inlineOracleCtx q b) (pairWord ctx x)).steps ≤ Cbi * M * rb.steps :=
      step_mul_mono (hCbi O q tq ctx x htq hbit)
        (Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _)
          (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show rb.steps ≤ S by omega)))
        (Nat.le_refl _)
    have hii : (runProg O (inlineOracleCtx q i) (pairWord ctx x)).steps ≤ Cii * M * ri.steps :=
      step_mul_mono (hCii O q tq ctx x htq hbit)
        (Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _)
          (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show ri.steps ≤ S by omega)))
        (Nat.le_refl _)
    have hri_len : ri.val.length ≤ S :=
      Nat.le_trans (runProg_val_length_le_steps A i x) (show ri.steps ≤ S by omega)
    have hrit_len : rit.val.length ≤ S :=
      Nat.le_trans (runIter_resource A s x (runProg_resources A s) rb.val.length ri.val).2.1
        (show rit.steps ≤ S by omega)
    have hit_val := runIter_allQueriesOkCtx_val O q pred s ctx x
      (runProg_inlineOracleCtx_val O q ctx hbit s)
      (runProg_allQueriesOkCtx_val O q pred ctx hbit s) rb.val.length ri.val true
    have hit_steps := runIter_allQueriesOkCtx_steps O q pred s tq tpred ctx x
      (runProg_inlineOracleCtx_val O q ctx hbit s)
      (runProg_allQueriesOkCtx_val O q pred ctx hbit s) Csi Cs
      (fun y => hCsi O q tq ctx y htq hbit)
      (fun y => hCs O q pred tq tpred ctx y htq htp hbit)
      rb.val.length ri.val true S hri_len (show rit.steps ≤ S by omega)
    have hM : 1 ≤ M := by unfold M allQueriesStepFactor; omega
    have hri_M : ri.val.length ≤ M := by unfold M allQueriesStepFactor; omega
    have hrit_M : rit.val.length ≤ M := by unfold M allQueriesStepFactor; omega
    simp only [allQueriesOkCtx, runProg, runProg_pair_val, runProg_pair_steps, hvb, hvi,
      pairWord_length, List.length_singleton]
    rw [hit_val]
    simp only [pairWord_length, List.length_singleton]
    have hsum_le : (Cb + Cbi) * M * rb.steps + (Ci + Cii) * M * ri.steps +
        (3 * Csi + 3 * Cs + 400) * M * rit.steps + 25 * M ≤
        (Cb + Ci + Cbi + Cii + 3 * Csi + 3 * Cs + 430) * M * (rb.steps + ri.steps + rit.steps + 1) := by
      have hexp : (Cb + Ci + Cbi + Cii + 3 * Csi + 3 * Cs + 430) * M *
          (rb.steps + ri.steps + rit.steps + 1) =
          (Cb + Cbi) * M * rb.steps + (Ci + Cii) * M * ri.steps +
          (3 * Csi + 3 * Cs + 400) * M * rit.steps + 25 * M +
          ((Cb + Cbi) * M * (ri.steps + rit.steps + 1) +
            (Ci + Cii) * M * (rb.steps + rit.steps + 1) +
            (3 * Csi + 3 * Cs + 400) * M * (rb.steps + ri.steps + 1) +
            30 * M * (rb.steps + ri.steps + rit.steps) + 5 * M) := by ring
      omega
    let stepPair : OracleProg :=
      OracleProg.pair
        (.comp (inlineOracleCtx q s)
          (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id)))))
        (.andB (.snd (.snd .id))
          (.comp (allQueriesOkCtx q pred s)
            (OracleProg.pair (.fst (.fst .id)) (OracleProg.pair (.snd (.fst .id)) (.fst (.snd .id))))))
    have hit_steps' :
        (runProg.runIter O stepPair (pairWord ctx x) rb.val.length (pairWord ri.val [true])).steps ≤
        (3 * Csi + 3 * Cs + 400) * M * rit.steps := hit_steps
    have hcb : (Cb + Cbi) * M * rb.steps = Cb * M * rb.steps + Cbi * M * rb.steps := by ring
    have hci : (Ci + Cii) * M * ri.steps = Ci * M * ri.steps + Cii * M * ri.steps := by ring
    have hgoal : ((runProg O (allQueriesOkCtx q pred b) (pairWord ctx x)).steps +
        (runProg O (allQueriesOkCtx q pred i) (pairWord ctx x)).steps + 1) +
        (((runProg O (inlineOracleCtx q b) (pairWord ctx x)).steps +
          ((runProg O (inlineOracleCtx q i) (pairWord ctx x)).steps + 2 +
            4 * ri.val.length + 1 + 6) +
          (runProg.runIter O stepPair (pairWord ctx x) rb.val.length
            (pairWord ri.val [true])).steps + 1) +
          (2 * rit.val.length + 1 + 2) + 1) + 1 ≤
        (Cb + Ci + Cbi + Cii + 3 * Csi + 3 * Cs + 430) * M * (rb.steps + ri.steps + rit.steps + 1) := by
      omega
    simpa only [A, rb, ri, rit, S, M, stepPair] using hgoal
  | query arg ih =>
    rcases ih with ⟨Ca, hCa⟩
    obtain ⟨Cai, hCai⟩ := runProg_inlineOracleCtx_steps arg
    refine ⟨Ca + Cai + 30, fun O q pred tq tpred ctx x htq htp hbit => ?_⟩
    let A := inducedOracle O q ctx
    let ra := runProg A arg x
    let S := ra.steps + ra.val.length + 1
    let M := allQueriesStepFactor tq tpred ctx.length x.length S
    have hva := runProg_inlineOracleCtx_val O q ctx hbit arg x
    have ha : (runProg O (allQueriesOkCtx q pred arg) (pairWord ctx x)).steps ≤ Ca * M * ra.steps :=
      step_mul_mono (hCa O q pred tq tpred ctx x htq htp hbit)
        (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show ra.steps ≤ S by omega))
        (Nat.le_refl _)
    have hai : (runProg O (inlineOracleCtx q arg) (pairWord ctx x)).steps ≤ Cai * M * ra.steps :=
      step_mul_mono (hCai O q tq ctx x htq hbit)
        (Nat.le_trans (inlineStepFactor_le_allQueriesStepFactor tq tpred _ _ _)
          (allQueriesStepFactor_mono tq tpred (Nat.le_refl _) (Nat.le_refl _) (show ra.steps ≤ S by omega)))
        (Nat.le_refl _)
    have hp_steps : (runProg O pred (pairWord ctx ra.val)).steps ≤ M := by
      have h1 := htp O (pairWord ctx ra.val)
      have h2 : (pairWord ctx ra.val).length ≤ 2 * ctx.length + S + 2 := by
        simp only [pairWord_length]; dsimp only [S]; omega
      have h3 := tpred.mono h2
      unfold M allQueriesStepFactor; omega
    have hpair_ov : (pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
        4 * ctx.length + ra.val.length + 8 ≤ 28 * M := by
      rw [pairWord_length]
      have hral : ra.val.length ≤ S := by dsimp only [S]; omega
      unfold M allQueriesStepFactor; omega
    simp only [allQueriesOkCtx, runProg, runProg_pair_val, runProg_pair_steps, fstWord_pairWord,
      hva]
    have hexp : (Ca + Cai + 30) * M * (ra.steps + ra.val.length + 1) =
        Ca * M * ra.steps + Cai * M * ra.steps + 30 * M +
        ((Ca + Cai) * M * (ra.val.length + 1) + 30 * M * (ra.steps + ra.val.length)) := by ring
    have hgoal : (runProg O (allQueriesOkCtx q pred arg) (pairWord ctx x)).steps +
        (((pairWord ctx x).length + 1 + (pairWord ctx x).length + 1 +
          (runProg O (inlineOracleCtx q arg) (pairWord ctx x)).steps +
          4 * ctx.length + ra.val.length + 6) +
          (runProg O pred (pairWord ctx ra.val)).steps + 1) + 1 ≤
        (Ca + Cai + 30) * M * (ra.steps + ra.val.length + 1) := by omega
    simpa only [A, ra, S, M] using hgoal

/-- Uniform polynomial clocking of `allQueriesOkCtx` composed with `pair ctxProg argProg`. -/
theorem uniformPolyClocked_allQueriesOkCtx {p q pred ctxProg argProg : OracleProg}
    {tp tq tpred tc ta : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq)
    (hpred : UniformPolyClocked pred tpred)
    (hc : UniformPolyClocked ctxProg tc) (ha : UniformPolyClocked argProg ta)
    (hbit : ∀ O z w, (runProg O q (pairWord (runProg O ctxProg z).val w)).val =
      [inducedOracle O q (runProg O ctxProg z).val w]) :
    ∃ T : PolyBound,
      UniformPolyClocked
        (.comp (allQueriesOkCtx q pred p) (OracleProg.pair ctxProg argProg)) T := by
  obtain ⟨C, hC⟩ := runProg_allQueriesOkCtx_steps p
  let sBound : PolyBound := tp.comp ta
  let qArgBound : PolyBound := (tc.scale 2).add (sBound.add (PolyBound.const 2))
  let mBound : PolyBound :=
    (tq.comp qArgBound).add
      ((tpred.comp qArgBound).add (tc.add (ta.add (sBound.add (PolyBound.const 1)))))
  let pairBound : PolyBound := (tc.scale 5).add ((ta.scale 2).add (PolyBound.const 7))
  let T : PolyBound := pairBound.add ((mBound.mul sBound).scale C)
  refine ⟨T, fun O z => ?_⟩
  let ctx := (runProg O ctxProg z).val
  let x := (runProg O argProg z).val
  have hcz := hc O z
  have haz := ha O z
  have hctx_len : ctx.length ≤ tc.eval z.length :=
    Nat.le_trans (runProg_val_length_le_steps O ctxProg z) hcz
  have hx_len : x.length ≤ ta.eval z.length :=
    Nat.le_trans (runProg_val_length_le_steps O argProg z) haz
  have hS_le : (runProg (inducedOracle O q ctx) p x).steps ≤ sBound.eval z.length :=
    Nat.le_trans (hp _ x) (Nat.le_trans (tp.mono hx_len) (tp.eval_comp_le ta z.length))
  have hqArg : 2 * ctx.length + (runProg (inducedOracle O q ctx) p x).steps + 2 ≤
      qArgBound.eval z.length := by
    have h1 := (tc.scale 2).eval_add_le (sBound.add (PolyBound.const 2)) z.length
    have h2 := sBound.eval_add_le (PolyBound.const 2) z.length
    rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2; dsimp only [qArgBound]; omega
  have hM_le : allQueriesStepFactor tq tpred ctx.length x.length
      (runProg (inducedOracle O q ctx) p x).steps ≤ mBound.eval z.length := by
    have htq' := Nat.le_trans (tq.mono hqArg) (tq.eval_comp_le qArgBound z.length)
    have htp' := Nat.le_trans (tpred.mono hqArg) (tpred.eval_comp_le qArgBound z.length)
    have h1 := (tq.comp qArgBound).eval_add_le
      ((tpred.comp qArgBound).add (tc.add (ta.add (sBound.add (PolyBound.const 1))))) z.length
    have h2 := (tpred.comp qArgBound).eval_add_le (tc.add (ta.add (sBound.add (PolyBound.const 1)))) z.length
    have h3 := tc.eval_add_le (ta.add (sBound.add (PolyBound.const 1))) z.length
    have h4 := ta.eval_add_le (sBound.add (PolyBound.const 1)) z.length
    have h5 := sBound.eval_add_le (PolyBound.const 1) z.length
    rw [PolyBound.eval_const] at h5; unfold allQueriesStepFactor; dsimp only [mBound]; omega
  have hpair_le : (runProg O (OracleProg.pair ctxProg argProg) z).steps + 1 ≤
      pairBound.eval z.length := by
    rw [runProg_pair_steps]
    have h1 := (tc.scale 5).eval_add_le ((ta.scale 2).add (PolyBound.const 7)) z.length
    have h2 := (ta.scale 2).eval_add_le (PolyBound.const 7) z.length
    rw [PolyBound.eval_scale] at h1 h2; rw [PolyBound.eval_const] at h2
    dsimp only [pairBound, ctx, x] at hctx_len hx_len ⊢; omega
  have hok := hC O q pred tq tpred ctx x hq hpred (hbit O z)
  have hmul_le : C * allQueriesStepFactor tq tpred ctx.length x.length
      (runProg (inducedOracle O q ctx) p x).steps * (runProg (inducedOracle O q ctx) p x).steps ≤
      ((mBound.mul sBound).scale C).eval z.length := by
    rw [PolyBound.eval_scale, PolyBound.eval_mul]
    calc _ ≤ C * mBound.eval z.length * sBound.eval z.length :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hM_le) hS_le
      _ = C * (mBound.eval z.length * sBound.eval z.length) := by ring
  have hsum := pairBound.eval_add_le ((mBound.mul sBound).scale C) z.length
  simp only [runProg, runProg_pair_val]
  change (runProg O (OracleProg.pair ctxProg argProg) z).steps +
      (runProg O (allQueriesOkCtx q pred p) (pairWord ctx x)).steps + 1 ≤
    (pairBound.add ((mBound.mul sBound).scale C)).eval z.length
  omega

/-! ## Section 5: Structural Foundations of Schöning's Low & High Hierarchies (§2–§3) -/

/-- Helper: uniform polynomial clocking for `OracleProg.pair p q`. -/
theorem uniformPolyClocked_pair {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (OracleProg.pair p q)
      ((tp.scale 5).add ((tq.scale 2).add (PolyBound.const 6))) := by
  intro O x
  rw [runProg_pair_steps]
  have hpx := hp O x
  have hqx := hq O x
  have hpl := Nat.le_trans (runProg_val_length_le_steps O p x) hpx
  have hql := Nat.le_trans (runProg_val_length_le_steps O q x) hqx
  have h1 := (tp.scale 5).eval_add_le ((tq.scale 2).add (PolyBound.const 6)) x.length
  have h2 := (tq.scale 2).eval_add_le (PolyBound.const 6) x.length
  rw [PolyBound.eval_scale] at h1 h2
  rw [PolyBound.eval_const] at h2
  omega

/-- Helper: uniform polynomial clocking for `OracleProg.comp g f`. -/
theorem uniformPolyClocked_comp {g f : OracleProg} {tg tf : PolyBound}
    (hg : UniformPolyClocked g tg) (hf : UniformPolyClocked f tf) :
    UniformPolyClocked (.comp g f) (tf.add ((tg.comp tf).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have hfx := hf O x
  have hfl := Nat.le_trans (runProg_val_length_le_steps O f x) hfx
  have hgx := Nat.le_trans (hg O _) (Nat.le_trans (tg.mono hfl) (tg.eval_comp_le tf x.length))
  have h1 := tf.eval_add_le ((tg.comp tf).add (PolyBound.const 1)) x.length
  have h2 := (tg.comp tf).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at h2
  omega

/-- Helper: uniform polynomial clocking for `OracleProg.andB p q`. -/
theorem uniformPolyClocked_andB {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.andB p q) (tp.add (tq.add (PolyBound.const 1))) := by
  intro O x; simp only [runProg]; have := hp O x; have := hq O x
  have := tp.eval_add_le (tq.add (PolyBound.const 1)) x.length
  have h2 := tq.eval_add_le (PolyBound.const 1) x.length; rw [PolyBound.eval_const] at h2; omega

/-- Helper: uniform polynomial clocking for `OracleProg.orB p q`. -/
theorem uniformPolyClocked_orB {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (OracleProg.orB p q) (tp.add (tq.add (PolyBound.const 4))) := by
  intro O x; simp only [OracleProg.orB, runProg]; have := hp O x; have := hq O x
  have := tp.eval_add_le (tq.add (PolyBound.const 4)) x.length
  have h2 := tq.eval_add_le (PolyBound.const 4) x.length; rw [PolyBound.eval_const] at h2; omega

/-- Helper: uniform polynomial clocking for `OracleProg.notB p`. -/
theorem uniformPolyClocked_notB {p : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked p tp) : UniformPolyClocked (.notB p) (tp.add (PolyBound.const 1)) := by
  intro O x; simp only [runProg]; have := hp O x
  have h1 := tp.eval_add_le (PolyBound.const 1) x.length; rw [PolyBound.eval_const] at h1; omega

/-- Helper: uniform polynomial clocking for `OracleProg.ite c t e`. -/
theorem uniformPolyClocked_ite {c t e : OracleProg} {tc tt te : PolyBound}
    (hc : UniformPolyClocked c tc) (ht : UniformPolyClocked t tt) (he : UniformPolyClocked e te) :
    UniformPolyClocked (.ite c t e) (tc.add (tt.add (te.add (PolyBound.const 1)))) := by
  intro O x; simp only [runProg]; have := hc O x; have := ht O x; have := he O x
  have := tc.eval_add_le (tt.add (te.add (PolyBound.const 1))) x.length
  have := tt.eval_add_le (te.add (PolyBound.const 1)) x.length
  have h3 := te.eval_add_le (PolyBound.const 1) x.length; rw [PolyBound.eval_const] at h3
  split_ifs <;> simp only [] <;> omega

/-- Helper: uniform polynomial clocking for `OracleProg.fst p`. -/
theorem uniformPolyClocked_fst {p : OracleProg} {tp : PolyBound} (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.fst p) ((tp.scale 2).add (PolyBound.const 1)) := by
  intro O z; simp only [runProg]
  have h1 := hp O z; have := Nat.le_trans (runProg_val_length_le_steps O p z) h1
  have ha := (tp.scale 2).eval_add_le (PolyBound.const 1) z.length
  rw [PolyBound.eval_scale, PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `OracleProg.snd p`. -/
theorem uniformPolyClocked_snd {p : OracleProg} {tp : PolyBound} (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.snd p) ((tp.scale 2).add (PolyBound.const 1)) := by
  intro O z; simp only [runProg]
  have h1 := hp O z; have := Nat.le_trans (runProg_val_length_le_steps O p z) h1
  have ha := (tp.scale 2).eval_add_le (PolyBound.const 1) z.length
  rw [PolyBound.eval_scale, PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `OracleProg.isNil p`. -/
theorem uniformPolyClocked_isNil {p : OracleProg} {tp : PolyBound} (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.isNil p) (tp.add (PolyBound.const 1)) := by
  intro O z; simp only [runProg]; have := hp O z
  have ha := tp.eval_add_le (PolyBound.const 1) z.length; rw [PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `normalizeBoolProg p`. -/
theorem uniformPolyClocked_normalizeBool {p : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (normalizeBoolProg p) (tp.add (PolyBound.const 2)) := by
  intro O z; rw [runProg_normalizeBoolProg_steps]; have := hp O z
  have ha := tp.eval_add_le (PolyBound.const 2) z.length; rw [PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `OracleProg.id`. -/
theorem uniformPolyClocked_id : UniformPolyClocked .id PolyBound.lin := fun _ _ => by simp [runProg]

/-- Helper: uniform polynomial clocking for `.fst .id`. -/
theorem uniformPolyClocked_fst_id : UniformPolyClocked (.fst .id) (PolyBound.lin.scale 2) := by
  intro O x; simp [runProg, PolyBound.eval_scale]; omega

/-- Helper: uniform polynomial clocking for `.snd .id`. -/
theorem uniformPolyClocked_snd_id : UniformPolyClocked (.snd .id) (PolyBound.lin.scale 2) := by
  intro O x; simp [runProg, PolyBound.eval_scale]; omega

/-- Helper: uniform polynomial clocking for `.const w`. -/
theorem uniformPolyClocked_const (w : Word) :
    UniformPolyClocked (.const w) (PolyBound.const (w.length + 1)) := fun _ _ => by simp [runProg]

/-- Helper: uniform polynomial clocking for `.query .id`. -/
theorem uniformPolyClocked_query_id : UniformPolyClocked (.query .id) (PolyBound.lin.scale 2) := by
  intro O x; simp [runProg, PolyBound.eval_scale]; omega

/-- Every oracle `A` is decidable in `P^A` via a single identity query. -/
theorem inPOracle_self (A : Oracle) : InPOracle A A :=
  ⟨.query .id, PolyBound.lin.scale 2, uniformPolyClocked_query_id, fun x => by simp [runProg]⟩

/-- The constant-`false` empty language lies in `P^A` for every oracle `A`. -/
theorem inPOracle_emptyOracle (A : Oracle) : InPOracle A emptyOracle :=
  ⟨.const [false], PolyBound.const 2, uniformPolyClocked_const [false], fun _ => by
    simp [runProg, emptyOracle]⟩

/-- `InP L` is equivalent to decidability by an oracle-free uniformly clocked `OracleProg`. -/
theorem inP_iff_oracleFree (L : Lang) :
    InP L ↔ ∃ (p : OracleProg) (t : PolyBound),
      p.isOracleFree = true ∧ UniformPolyClocked p t ∧
      ∀ x : Word, wordToBool (runProg emptyOracle p x).val = L x := by
  constructor
  · rintro ⟨p, tp, htp, hval⟩
    obtain ⟨T, hT⟩ := uniformPolyClocked_inlineOracle htp (uniformPolyClocked_const [false])
    refine ⟨inlineOracle (.const [false]) p, T, inlineOracle_isOracleFree _ p rfl, hT, fun x => ?_⟩
    rw [runProg_inlineOracle_val]
    have hfun : (fun w => wordToBool (runProg emptyOracle (.const [false]) w).val) = emptyOracle := by
      funext w; simp [runProg, emptyOracle]
    rw [hfun]
    exact hval x
  · rintro ⟨p, t, _, ht, hv⟩
    exact ⟨p, t, ht, hv⟩

/-- Transitivity of `P^(-)`: if `B ∈ P^A` and `L ∈ P^B`, then `L ∈ P^A` (`P^{P^A} = P^A`). -/
theorem inPOracle_trans {A B L : Lang} (hBA : InPOracle A B) (hLB : InPOracle B L) :
    InPOracle A L := by
  rcases hBA with ⟨q, tq, htq, hqval⟩
  rcases hLB with ⟨p, tp, htp, hpval⟩
  obtain ⟨T, hT⟩ := uniformPolyClocked_inlineOracle htp htq
  refine ⟨inlineOracle q p, T, hT, fun x => ?_⟩
  rw [runProg_inlineOracle_val]
  have hfun : (fun w => wordToBool (runProg A q w).val) = B := funext hqval
  rw [hfun]
  exact hpval x

/-- `P^A` is closed under complementation. -/
theorem inPOracle_comp {A L : Lang} (h : InPOracle A L) : InPOracle A (compLang L) := by
  rcases h with ⟨p, tp, htp, hval⟩
  exact ⟨.notB p, tp.add (PolyBound.const 1), uniformPolyClocked_notB htp, fun x => by
    simp [runProg, compLang, hval]⟩

/-- `P^A` is closed under union. -/
theorem inPOracle_union {A L₁ L₂ : Lang} (h₁ : InPOracle A L₁) (h₂ : InPOracle A L₂) :
    InPOracle A (unionLang L₁ L₂) := by
  rcases h₁ with ⟨p₁, t₁, ht₁, hv₁⟩
  rcases h₂ with ⟨p₂, t₂, ht₂, hv₂⟩
  exact ⟨OracleProg.orB p₁ p₂, t₁.add (t₂.add (PolyBound.const 4)),
    uniformPolyClocked_orB ht₁ ht₂, fun x => by simp [unionLang, hv₁, hv₂]⟩

/-- `P^A` is closed under intersection. -/
theorem inPOracle_inter {A L₁ L₂ : Lang} (h₁ : InPOracle A L₁) (h₂ : InPOracle A L₂) :
    InPOracle A (interLang L₁ L₂) := by
  rcases h₁ with ⟨p₁, t₁, ht₁, hv₁⟩
  rcases h₂ with ⟨p₂, t₂, ht₂, hv₂⟩
  exact ⟨.andB p₁ p₂, t₁.add (t₂.add (PolyBound.const 1)),
    uniformPolyClocked_andB ht₁ ht₂, fun x => by simp [runProg, interLang, hv₁, hv₂]⟩

/-- Left projection `A ≤_T^p A ⊕ B`. -/
theorem polyTuringRed_left_disjointUnion (A B : Lang) :
    PolyTuringRed A (disjointUnionLang A B) := by
  refine ⟨.query (.cons false .id), (PolyBound.lin.scale 2).add (PolyBound.const 4), ?_, fun x => ?_⟩
  · intro O x; simp only [runProg, List.length_cons]
    have h := (PolyBound.lin.scale 2).eval_add_le (PolyBound.const 4) x.length
    rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h; omega
  · simp [runProg, disjointUnionLang]

/-- Right projection `B ≤_T^p A ⊕ B`. -/
theorem polyTuringRed_right_disjointUnion (A B : Lang) :
    PolyTuringRed B (disjointUnionLang A B) := by
  refine ⟨.query (.cons true .id), (PolyBound.lin.scale 2).add (PolyBound.const 4), ?_, fun x => ?_⟩
  · intro O x; simp only [runProg, List.length_cons]
    have h := (PolyBound.lin.scale 2).eval_add_le (PolyBound.const 4) x.length
    rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h; omega
  · simp [runProg, disjointUnionLang]

/-- `≤_m^p` implies `≤_T^p`: every polynomial-time many-one reduction is a Turing reduction. -/
theorem polyTuringRed_of_manyOne {A B : Lang} (h : PolyManyOneRed A B) : PolyTuringRed A B := by
  rcases h with ⟨f, tf, hff, htf, hval⟩
  refine ⟨.query f, (tf.scale 2).add (PolyBound.const 1), ?_, fun x => ?_⟩
  · intro O x
    simp only [runProg]
    have hfx := htf O x
    have hfl := Nat.le_trans (runProg_val_length_le_steps O f x) hfx
    have h1 := (tf.scale 2).eval_add_le (PolyBound.const 1) x.length
    rw [PolyBound.eval_scale, PolyBound.eval_const] at h1
    omega
  · simp only [runProg, wordToBool_singleton]
    rw [runProg_oracleFree_eq B emptyOracle f hff x]
    exact (hval x).symm

/-- `NP^{P^A} = NP^A`: oracle inlining reduces any `NP^B` verifier with `B ∈ P^A` to `NP^A`. -/
theorem inNPOracle_of_inPOracle {A B L : Lang} (hBA : InPOracle A B) (hLB : InNPOracle B L) :
    InNPOracle A L := by
  rcases hBA with ⟨q, tq, htq, hqval⟩
  rcases hLB with ⟨v, tv, wb, htv, hv⟩
  obtain ⟨T, hT⟩ := uniformPolyClocked_inlineOracle htv htq
  refine ⟨inlineOracle q v, T, wb, hT, fun x => ?_⟩
  rw [hv x]
  have hfun : (fun w => wordToBool (runProg A q w).val) = B := funext hqval
  constructor
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, hw, by rw [runProg_inlineOracle_val, hfun]; exact hacc⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, hw, by rw [runProg_inlineOracle_val, hfun] at hacc; exact hacc⟩

/-- `P^A ⊆ NP^A`: every deterministic oracle decider yields a trivial-witness `NP^A` verifier. -/
theorem inPOracle_sub_inNPOracle {A L : Lang} (h : InPOracle A L) : InNPOracle A L := by
  rcases h with ⟨p, tp, htp, hval⟩
  refine ⟨.comp p (.fst .id), _, PolyBound.const 0,
    uniformPolyClocked_comp htp uniformPolyClocked_fst_id, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, by simp [runProg, hval x, hx]⟩
  · rintro ⟨w, _, hacc⟩
    simpa [runProg, hval x] using hacc

/-- Uniform polynomial clocking helper for bounded loops whose accumulator length stays bounded
by `accBound` throughout all iterations. -/
theorem uniformPolyClocked_iter_bounded {b i s : OracleProg} {tb ti ts accBound : PolyBound}
    (hb : UniformPolyClocked b tb) (hi : UniformPolyClocked i ti) (hs : UniformPolyClocked s ts)
    (hinv : ∀ (O : Oracle) (x : Word) (k : Nat),
      k ≤ (runProg O b x).val.length →
      (runProg.runIter O s x k (runProg O i x).val).val.length ≤ accBound.eval x.length) :
    ∃ T : PolyBound, UniformPolyClocked (.iter b i s) T := by
  let argB : PolyBound := (PolyBound.lin.scale 2).add (accBound.add (PolyBound.const 2))
  let stepB : PolyBound := (ts.comp argB).add (PolyBound.const 1)
  let baseB : PolyBound := accBound.add (PolyBound.const 1)
  let iterB : PolyBound := (tb.mul stepB).add baseB
  let T : PolyBound := tb.add (ti.add (iterB.add (PolyBound.const 1)))
  refine ⟨T, fun O x => ?_⟩
  have hrun : ∀ k acc,
      (∀ j ≤ k, (runProg.runIter O s x j acc).val.length ≤ accBound.eval x.length) →
      (runProg.runIter O s x k acc).steps ≤ k * stepB.eval x.length + baseB.eval x.length := by
    intro k
    induction k with
    | zero =>
      intro acc hacc
      have h0 : acc.length ≤ accBound.eval x.length := by
        simpa [runProg.runIter] using hacc 0 (Nat.le_refl 0)
      have hb0 := accBound.eval_add_le (PolyBound.const 1) x.length
      rw [PolyBound.eval_const] at hb0
      simp only [runProg.runIter, Nat.zero_mul, Nat.zero_add]
      dsimp only [baseB]; omega
    | succ k ih =>
      intro acc hacc
      have h0 : acc.length ≤ accBound.eval x.length := by
        simpa [runProg.runIter] using hacc 0 (Nat.zero_le _)
      have harg : (pairWord x acc).length ≤ argB.eval x.length := by
        rw [pairWord_length]
        have h1 := (PolyBound.lin.scale 2).eval_add_le (accBound.add (PolyBound.const 2)) x.length
        have h2 := accBound.eval_add_le (PolyBound.const 2) x.length
        rw [PolyBound.eval_scale, PolyBound.eval_lin] at h1
        rw [PolyBound.eval_const] at h2
        dsimp only [argB]; omega
      have hs1 : (runProg O s (pairWord x acc)).steps + 1 ≤ stepB.eval x.length := by
        have h1 := Nat.le_trans (hs O _) (Nat.le_trans (ts.mono harg) (ts.eval_comp_le argB x.length))
        have h2 := (ts.comp argB).eval_add_le (PolyBound.const 1) x.length
        rw [PolyBound.eval_const] at h2
        dsimp only [stepB]; omega
      have hsub : ∀ j ≤ k,
          (runProg.runIter O s x j (runProg O s (pairWord x acc)).val).val.length ≤
            accBound.eval x.length := by
        intro j hj
        have := hacc (j + 1) (Nat.succ_le_succ hj)
        simpa [runProg.runIter] using this
      have hrest := ih _ hsub
      simp only [runProg.runIter]
      have hmul : (k + 1) * stepB.eval x.length = k * stepB.eval x.length + stepB.eval x.length :=
        Nat.succ_mul k _
      omega
  have hbx := hb O x
  have hbl := Nat.le_trans (runProg_val_length_le_steps O b x) hbx
  have hix := hi O x
  have hit := hrun (runProg O b x).val.length (runProg O i x).val (fun j hj => hinv O x j hj)
  have hit' : (runProg.runIter O s x (runProg O b x).val.length (runProg O i x).val).steps ≤
      iterB.eval x.length := by
    have h1 := (tb.mul stepB).eval_add_le baseB x.length
    rw [PolyBound.eval_mul] at h1
    have h2 : (runProg O b x).val.length * stepB.eval x.length ≤
        tb.eval x.length * stepB.eval x.length := Nat.mul_le_mul_right _ hbl
    dsimp only [iterB]; omega
  have h1 := tb.eval_add_le (ti.add (iterB.add (PolyBound.const 1))) x.length
  have h2 := ti.eval_add_le (iterB.add (PolyBound.const 1)) x.length
  have h3 := iterB.eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at h3
  simp only [runProg]
  dsimp only [T]; omega

/-- Multiplies word lengths in unary: outputs `List.replicate (|(p x)| * |(q x)|) true` when
`q x` is unary, or `|(p x)|` copies of `q x` in general. -/
def repeatAppendProg (p q : OracleProg) : OracleProg :=
  .iter p (.const []) (.append (.snd .id) (.comp q (.fst .id)))

/-- `repeatAppendProg` preserves oracle-freeness. -/
theorem repeatAppendProg_isOracleFree {p q : OracleProg}
    (hp : p.isOracleFree = true) (hq : q.isOracleFree = true) :
    (repeatAppendProg p q).isOracleFree = true := by
  simp [repeatAppendProg, OracleProg.isOracleFree, hp, hq]

private theorem runIter_repeatAppend_val (O : Oracle) (q : OracleProg) (x : Word) :
    ∀ n acc,
      (runProg.runIter O (.append (.snd .id) (.comp q (.fst .id))) x n acc).val.length =
        acc.length + n * (runProg O q x).val.length
  | 0, acc => by simp [runProg.runIter]
  | n + 1, acc => by
    simp only [runProg.runIter, runProg, sndWord_pairWord, fstWord_pairWord]
    rw [runIter_repeatAppend_val O q x n _, List.length_append]
    have hmul : (n + 1) * (runProg O q x).val.length =
        n * (runProg O q x).val.length + (runProg O q x).val.length := Nat.succ_mul n _
    omega

/-- Output length of `repeatAppendProg p q` equals `|(p x)| * |(q x)|`. -/
theorem runProg_repeatAppend_length (O : Oracle) (p q : OracleProg) (x : Word) :
    (runProg O (repeatAppendProg p q) x).val.length =
      (runProg O p x).val.length * (runProg O q x).val.length := by
  simp [repeatAppendProg, runProg, runIter_repeatAppend_val]

/-- Uniform polynomial clocking for `repeatAppendProg`. -/
theorem uniformPolyClocked_repeatAppend {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    ∃ T : PolyBound, UniformPolyClocked (repeatAppendProg p q) T := by
  have hs : ∃ ts, UniformPolyClocked (.append (.snd .id) (.comp q (.fst .id))) ts := by
    let t1 := PolyBound.lin.scale 2
    let t2 := (PolyBound.lin.scale 2).add ((tq.comp (PolyBound.lin.scale 2)).add (PolyBound.const 1))
    refine ⟨(t1.scale 2).add ((t2.scale 2).add (PolyBound.const 1)), fun O z => ?_⟩
    have h1 : (runProg O (.snd .id) z).steps ≤ t1.eval z.length := uniformPolyClocked_snd_id O z
    have h2 : (runProg O (.comp q (.fst .id)) z).steps ≤ t2.eval z.length :=
      uniformPolyClocked_comp hq uniformPolyClocked_fst_id O z
    have hl1 := Nat.le_trans (runProg_val_length_le_steps O (.snd .id) z) h1
    have hl2 := Nat.le_trans (runProg_val_length_le_steps O (.comp q (.fst .id)) z) h2
    have ha1 := (t1.scale 2).eval_add_le ((t2.scale 2).add (PolyBound.const 1)) z.length
    have ha2 := (t2.scale 2).eval_add_le (PolyBound.const 1) z.length
    rw [PolyBound.eval_scale] at ha1 ha2
    rw [PolyBound.eval_const] at ha2
    rw [runProg]
    dsimp only
    omega
  rcases hs with ⟨ts, hts⟩
  refine uniformPolyClocked_iter_bounded hp (uniformPolyClocked_const []) hts (accBound := tp.mul tq)
    (fun O x k hk => ?_)
  rw [runIter_repeatAppend_val]
  have h1 := Nat.le_trans (runProg_val_length_le_steps O p x) (hp O x)
  have h2 := Nat.le_trans (runProg_val_length_le_steps O q x) (hq O x)
  rw [PolyBound.eval_mul]
  simp only [runProg, List.length_nil, Nat.zero_add]
  exact Nat.mul_le_mul (Nat.le_trans hk h1) h2

/-- Oracle-free `OracleProg` computing a word of length `(x.length + 1) ^ d`. -/
def powUnaryProg : Nat → OracleProg
  | 0 => .const [true]
  | d + 1 => repeatAppendProg (.cons true .id) (powUnaryProg d)

/-- `powUnaryProg d` is oracle-free. -/
theorem powUnaryProg_isOracleFree : ∀ d, (powUnaryProg d).isOracleFree = true
  | 0 => rfl
  | d + 1 => repeatAppendProg_isOracleFree rfl (powUnaryProg_isOracleFree d)

/-- Output length of `powUnaryProg d` on `x` is `(x.length + 1) ^ d`. -/
theorem runProg_powUnary_length (O : Oracle) (x : Word) :
    ∀ d, (runProg O (powUnaryProg d) x).val.length = (x.length + 1) ^ d
  | 0 => by simp [powUnaryProg, runProg]
  | d + 1 => by
    simp only [powUnaryProg, runProg_repeatAppend_length, runProg, List.length_cons,
      runProg_powUnary_length O x d]
    rw [pow_succ']

/-- `powUnaryProg d` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_powUnary : ∀ d, ∃ T : PolyBound, UniformPolyClocked (powUnaryProg d) T
  | 0 => ⟨PolyBound.const 2, uniformPolyClocked_const [true]⟩
  | d + 1 => by
    obtain ⟨Td, hTd⟩ := uniformPolyClocked_powUnary d
    have hcons : UniformPolyClocked (.cons true .id) (PolyBound.lin.add (PolyBound.const 1)) := by
      intro O x; simp only [runProg]
      have h := PolyBound.lin.eval_add_le (PolyBound.const 1) x.length
      rw [PolyBound.eval_lin, PolyBound.eval_const] at h; omega
    exact uniformPolyClocked_repeatAppend hcons hTd

/-- Oracle-free `OracleProg` computing a word of exact length `p.eval x.length`. -/
def polyUnaryProg (p : PolyBound) : OracleProg :=
  repeatAppendProg (.const (unaryWord p.coeff)) (powUnaryProg p.deg)

/-- `polyUnaryProg p` is oracle-free. -/
theorem polyUnaryProg_isOracleFree (p : PolyBound) : (polyUnaryProg p).isOracleFree = true :=
  repeatAppendProg_isOracleFree rfl (powUnaryProg_isOracleFree p.deg)

/-- Output length of `polyUnaryProg p` on `x` is `p.eval x.length`. -/
theorem runProg_polyUnary_length (O : Oracle) (p : PolyBound) (x : Word) :
    (runProg O (polyUnaryProg p) x).val.length = p.eval x.length := by
  simp [polyUnaryProg, runProg_repeatAppend_length, runProg, runProg_powUnary_length, PolyBound.eval]

/-- `polyUnaryProg p` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_polyUnary (p : PolyBound) :
    ∃ T : PolyBound, UniformPolyClocked (polyUnaryProg p) T := by
  obtain ⟨Td, hTd⟩ := uniformPolyClocked_powUnary p.deg
  exact uniformPolyClocked_repeatAppend (uniformPolyClocked_const _) hTd

/-- Helper: uniform polynomial clocking for `.lenLe p q`. -/
theorem uniformPolyClocked_lenLe {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.lenLe p q) ((tp.scale 2).add ((tq.scale 2).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x; have h2 := hq O x
  have hl1 := Nat.le_trans (runProg_val_length_le_steps O p x) h1
  have hl2 := Nat.le_trans (runProg_val_length_le_steps O q x) h2
  have ha1 := (tp.scale 2).eval_add_le ((tq.scale 2).add (PolyBound.const 1)) x.length
  have ha2 := (tq.scale 2).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_scale] at ha1 ha2
  rw [PolyBound.eval_const] at ha2
  omega

/-- Helper: uniform polynomial clocking for `.eqWord p q`. -/
theorem uniformPolyClocked_eqWord {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.eqWord p q) ((tp.scale 2).add ((tq.scale 2).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x; have h2 := hq O x
  have hl1 := Nat.le_trans (runProg_val_length_le_steps O p x) h1
  have hl2 := Nat.le_trans (runProg_val_length_le_steps O q x) h2
  have ha1 := (tp.scale 2).eval_add_le ((tq.scale 2).add (PolyBound.const 1)) x.length
  have ha2 := (tq.scale 2).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_scale] at ha1 ha2
  rw [PolyBound.eval_const] at ha2
  omega

/-- Exact characterization of `Σ_0^{P,A}`: `InSigmaP 0 A L ↔ InPOracle A L`. -/
theorem inSigmaP_zero_iff (A L : Lang) : InSigmaP 0 A L ↔ InPOracle A L := Iff.rfl

/-- Exact characterization of `Σ_1^{P,A}`: `InSigmaP 1 A L ↔ InNPOracle A L`. -/
theorem inSigmaP_one_iff (A L : Lang) : InSigmaP 1 A L ↔ InNPOracle A L := by
  constructor
  · rintro ⟨B, hBA, hLB⟩
    exact inNPOracle_of_inPOracle hBA hLB
  · intro hL
    exact ⟨A, inPOracle_self A, hL⟩

/-- Level monotonicity of the relativized polynomial hierarchy: `Σ_k^{P,A} ⊆ Σ_{k+1}^{P,A}`. -/
theorem inSigmaP_mono {k : Nat} {A L : Lang} (h : InSigmaP k A L) :
    InSigmaP (k + 1) A L :=
  ⟨L, h, inPOracle_sub_inNPOracle (inPOracle_self L)⟩

/-- Transitive level monotonicity: `k₁ ≤ k₂ → Σ_{k₁}^{P,A} ⊆ Σ_{k₂}^{P,A}`. -/
theorem inSigmaP_mono_le {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A L : Lang} (h : InSigmaP k₁ A L) :
    InSigmaP k₂ A L := by
  induction hk with
  | refl => exact h
  | step _ ih => exact inSigmaP_mono ih

/-- Oracle monotonicity of `Σ_k^{P,-}`: `A ≤_T^p B` implies `Σ_k^{P,A} ⊆ Σ_k^{P,B}` for all `k`. -/
theorem inSigmaP_oracle_mono {A B : Lang} (hAB : PolyTuringRed A B) :
    ∀ k L, InSigmaP k A L → InSigmaP k B L
  | 0, _, hL => inPOracle_trans hAB hL
  | k + 1, _, ⟨C, hCA, hLC⟩ => ⟨C, inSigmaP_oracle_mono hAB k C hCA, hLC⟩

/-- Unrelativized `Σ_k^P` sits inside `Σ_k^{P,A}` for every oracle `A`. -/
theorem inSigmaP_empty_sub (A : Oracle) (k : Nat) {L : Lang} (h : InSigmaP k emptyOracle L) :
    InSigmaP k A L :=
  inSigmaP_oracle_mono (inPOracle_emptyOracle A) k L h

/-- **Monotonicity of Schöning's Low Hierarchy (`L_k ⊆ L_{k+1}`):**
If `A ∈ L_k`, then `A ∈ L_{k+1}`. -/
theorem lowLevel_mono {k : Nat} {A : Lang} (h : LowLevel k A) : LowLevel (k + 1) A := by
  refine ⟨h.1, fun L hL => ?_⟩
  rcases hL with ⟨B, hBA, hLB⟩
  exact ⟨B, h.2 B hBA, hLB⟩

/-- Transitive monotonicity of the Low Hierarchy: `k₁ ≤ k₂ → L_{k₁} ⊆ L_{k₂}`. -/
theorem lowLevel_mono_le {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A : Lang} (h : LowLevel k₁ A) :
    LowLevel k₂ A := by
  induction hk with
  | refl => exact h
  | step _ ih => exact lowLevel_mono ih

/-- **Monotonicity of Schöning's High Hierarchy (`H_k ⊆ H_{k+1}`):**
If `A ∈ H_k`, then `A ∈ H_{k+1}`. -/
theorem highLevel_mono {k : Nat} {A : Lang} (h : HighLevel k A) : HighLevel (k + 1) A := by
  refine ⟨h.1, fun L hL => ?_⟩
  rcases hL with ⟨B, hB, hLB⟩
  exact ⟨B, h.2 B hB, hLB⟩

/-- Transitive monotonicity of the High Hierarchy: `k₁ ≤ k₂ → H_{k₁} ⊆ H_{k₂}`. -/
theorem highLevel_mono_le {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A : Lang} (h : HighLevel k₁ A) :
    HighLevel k₂ A := by
  induction hk with
  | refl => exact h
  | step _ ih => exact highLevel_mono ih

/-- **Downward `≤_T^p`-closure of `L_k` (Schöning 1983, Proposition 2.2):**
If `A ∈ NP`, `B ∈ L_k`, and `A ≤_T^p B`, then `A ∈ L_k` (for every `k ≥ 0`). -/
theorem lowLevel_downward_turing {k : Nat} {A B : Lang}
    (hA : InNP A) (hB : LowLevel k B) (hred : PolyTuringRed A B) : LowLevel k A :=
  ⟨hA, fun L hLA => hB.2 L (inSigmaP_oracle_mono hred k L hLA)⟩

/-- **Upward `≤_T^p`-closure of `H_k` (Schöning 1983, Proposition 2.2):**
If `A ∈ H_k`, `B ∈ NP`, and `A ≤_T^p B`, then `B ∈ H_k` (for every `k ≥ 0`). -/
theorem highLevel_upward_turing {k : Nat} {A B : Lang}
    (hA : HighLevel k A) (hB : InNP B) (hred : PolyTuringRed A B) : HighLevel k B :=
  ⟨hB, fun L hL => inSigmaP_oracle_mono hred k L (hA.2 L hL)⟩

/-- **Exact Level-0 Characterization (`L_0 = P`, Schöning 1983, Theorem 2.1):**
A language `A` belongs to `L_0` if and only if `A ∈ P`. -/
theorem lowLevel_zero_iff_inP (A : Lang) : LowLevel 0 A ↔ InP A := by
  constructor
  · intro h
    exact h.2 A (inPOracle_self A)
  · intro hP
    exact ⟨inPOracle_sub_inNPOracle hP, fun L hLA => inPOracle_trans hP hLA⟩

/-- **Exact Level-0 High Characterization (`H_0 = { A ∈ NP | NP ⊆ P^A }`):**
`H_0` consists precisely of the `≤_T^p`-complete languages for `NP`. -/
theorem highLevel_zero_iff_np_turing_complete (A : Lang) :
    HighLevel 0 A ↔ InNP A ∧ ∀ L : Lang, InNP L → PolyTuringRed L A := by
  unfold HighLevel PolyTuringRed
  constructor
  · rintro ⟨hNP, hH⟩
    exact ⟨hNP, fun L hL => hH L ((inSigmaP_one_iff emptyOracle L).mpr hL)⟩
  · rintro ⟨hNP, hC⟩
    exact ⟨hNP, fun L hL => hC L ((inSigmaP_one_iff emptyOracle L).mp hL)⟩

/-- Every `≤_m^p`-complete language in `NP` belongs to `H_0`. -/
theorem highLevel_zero_of_manyOne_complete {A : Lang}
    (hNP : InNP A) (hHard : ∀ L : Lang, InNP L → PolyManyOneRed L A) :
    HighLevel 0 A :=
  (highLevel_zero_iff_np_turing_complete A).mpr
    ⟨hNP, fun L hL => polyTuringRed_of_manyOne (hHard L hL)⟩

/-! ### Query-Table Programs and Exact `L_1 = NP ∩ co-NP` -/

/-- Encodes a single query-table record `(q, a, u)` as `pairWord q (pairWord [a] u)`. -/
def encodeTableEntry (q : Word) (a : Bool) (u : Word) : Word :=
  pairWord q (pairWord [a] u)

/-- Encodes a finite query-answer-certificate table as a self-delimiting `packList`. -/
def encodeTable (entries : List (Word × Bool × Word)) : Word :=
  packList (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2)

/-- Pure semantic first-match lookup in an encoded query table `T` (returning `some a` on hit). -/
def lookupTableSpec : List (Word × Bool × Word) → Word → Option Bool
  | [], _ => none
  | (q, a, _) :: rest, key => if q = key then some a else lookupTableSpec rest key

/-- Oracle derived from a query table `entries`: first matching answer, or `false` if absent. -/
def tableOracle (entries : List (Word × Bool × Word)) : Oracle :=
  fun key => (lookupTableSpec entries key).getD false

/-- Single scan step for table search: input is
`pairWord (pairWord T key) (pairWord (pairWord [found] [ans]) rem)` so `rem` stays unescaped. -/
private def tableScanStep : OracleProg :=
  let keyP : OracleProg := .snd (.fst .id)
  let stateP : OracleProg := .snd .id
  let flagsP : OracleProg := .fst stateP
  let foundP : OracleProg := .fst flagsP
  let remP : OracleProg := .snd stateP
  let entryP : OracleProg := .fst remP
  let restP : OracleProg := .snd remP
  .ite (OracleProg.orB foundP (.isNil remP))
    stateP
    (.ite (.eqWord (.fst entryP) keyP)
      (OracleProg.pair (OracleProg.pair (.const [true]) (normalizeBoolProg (.fst (.snd entryP)))) restP)
      (OracleProg.pair (OracleProg.pair (.const [false]) (.const [false])) restP))

/-- Oracle-free program scanning `pairWord T key` and returning `pairWord [found] [ans]`. -/
def tableScanProg : OracleProg :=
  .fst (.iter (.fst .id) (OracleProg.pair (OracleProg.pair (.const [false]) (.const [false])) (.fst .id))
    tableScanStep)

/-- Oracle-free program returning `[ans]` for key `key` in table `T` (`pairWord T key`). -/
def tableLookupProg : OracleProg :=
  normalizeBoolProg (.snd tableScanProg)

/-- Oracle-free program returning `[true]` iff `key` appears in table `T` (`pairWord T key`). -/
def tableHasKeyProg : OracleProg :=
  normalizeBoolProg (.fst tableScanProg)

/-- `tableLookupProg` is oracle-free. -/
theorem tableLookupProg_isOracleFree : tableLookupProg.isOracleFree = true := rfl

/-- `tableHasKeyProg` is oracle-free. -/
theorem tableHasKeyProg_isOracleFree : tableHasKeyProg.isOracleFree = true := rfl

private theorem runIter_tableScan_found (O : Oracle) (T key : Word) :
    ∀ n ans rem,
      (runProg.runIter O tableScanStep (pairWord T key) n
        (pairWord (pairWord [true] [ans]) rem)).val =
      pairWord (pairWord [true] [ans]) rem
  | 0, _, _ => by simp [runProg.runIter]
  | n + 1, ans, rem => by
    simp only [runProg.runIter, tableScanStep, runProg, runProg_orB_val, fstWord_pairWord,
      sndWord_pairWord, wordToBool_singleton, Bool.true_or, ↓reduceIte]
    exact runIter_tableScan_found O T key n ans rem

private theorem runIter_tableScan_nil (O : Oracle) (T key : Word) :
    ∀ n found ans,
      (runProg.runIter O tableScanStep (pairWord T key) n
        (pairWord (pairWord [found] [ans]) [])).val =
      pairWord (pairWord [found] [ans]) []
  | 0, _, _ => by simp [runProg.runIter]
  | n + 1, found, ans => by
    simp only [runProg.runIter, tableScanStep, runProg, runProg_orB_val, fstWord_pairWord,
      sndWord_pairWord, List.isEmpty_nil, wordToBool_singleton, Bool.or_true, ↓reduceIte]
    exact runIter_tableScan_nil O T key n found ans

private theorem runIter_tableScan_entries (O : Oracle) (T key : Word) :
    ∀ (entries : List (Word × Bool × Word)) (n : Nat),
      entries.length ≤ n →
      fstWord (runProg.runIter O tableScanStep (pairWord T key) n
        (pairWord (pairWord [false] [false]) (encodeTable entries))).val =
      match lookupTableSpec entries key with
      | some a => pairWord [true] [a]
      | none => pairWord [false] [false]
  | [], n, _ => by
    simp only [encodeTable, List.map_nil, packList, lookupTableSpec]
    rw [runIter_tableScan_nil]
    simp
  | (q, a, u) :: rest, 0, hn => by simp at hn
  | (q, a, u) :: rest, n + 1, hn => by
    have hne : (encodeTable ((q, a, u) :: rest)).isEmpty = false := by
      simp [encodeTable, packList, pairWord]
    have hstep_val : (runProg O tableScanStep
        (pairWord (pairWord T key)
          (pairWord (pairWord [false] [false]) (encodeTable ((q, a, u) :: rest))))).val =
        if q = key then pairWord (pairWord [true] [a]) (encodeTable rest)
        else pairWord (pairWord [false] [false]) (encodeTable rest) := by
      simp only [tableScanStep, runProg, runProg_orB_val, runProg_pair_val,
        runProg_normalizeBoolProg_val, fstWord_pairWord, sndWord_pairWord, hne,
        wordToBool_singleton, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hfst : fstWord (encodeTable ((q, a, u) :: rest)) = encodeTableEntry q a u := by
        simp [encodeTable, packList]
      have hsnd : sndWord (encodeTable ((q, a, u) :: rest)) = encodeTable rest := by
        simp [encodeTable, packList]
      rw [hfst, hsnd]
      simp only [encodeTableEntry, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      by_cases hq : q = key <;> simp [hq]
    rw [runProg.runIter]
    dsimp only
    rw [hstep_val]
    simp only [lookupTableSpec]
    by_cases hq : q = key
    · simp only [hq, ↓reduceIte]
      rw [runIter_tableScan_found]
      simp
    · simp only [hq, ↓reduceIte]
      exact runIter_tableScan_entries O T key rest n (by simp at hn; omega)

private theorem encodeTable_length_ge (entries : List (Word × Bool × Word)) :
    entries.length ≤ (encodeTable entries).length := by
  induction entries with
  | nil => simp [encodeTable, packList]
  | cons e rest ih =>
    simp only [encodeTable, List.map_cons, packList, pairWord_length, List.length_cons] at ih ⊢
    omega

/-- Exact semantics of `tableLookupProg` on any encoded table `encodeTable entries`. -/
theorem runProg_tableLookup_val (O : Oracle) (entries : List (Word × Bool × Word)) (key : Word) :
    (runProg O tableLookupProg (pairWord (encodeTable entries) key)).val =
      [tableOracle entries key] := by
  simp only [tableLookupProg, runProg_normalizeBoolProg_val, tableScanProg, runProg,
    runProg_pair_val, fstWord_pairWord]
  rw [runIter_tableScan_entries O (encodeTable entries) key entries (encodeTable entries).length
    (encodeTable_length_ge entries)]
  cases h : lookupTableSpec entries key <;> simp [tableOracle, h]

/-- Exact semantics of `tableHasKeyProg` on any encoded table `encodeTable entries`. -/
theorem runProg_tableHasKey_val (O : Oracle) (entries : List (Word × Bool × Word)) (key : Word) :
    (runProg O tableHasKeyProg (pairWord (encodeTable entries) key)).val =
      [(lookupTableSpec entries key).isSome] := by
  simp only [tableHasKeyProg, runProg_normalizeBoolProg_val, tableScanProg, runProg,
    runProg_pair_val, fstWord_pairWord]
  rw [runIter_tableScan_entries O (encodeTable entries) key entries (encodeTable entries).length
    (encodeTable_length_ge entries)]
  cases lookupTableSpec entries key <;> simp

private theorem tableScanStep_acc_len_linear (O : Oracle) (x : Word) :
    ∀ k acc, (runProg.runIter O tableScanStep x k acc).val.length ≤ acc.length + 12 * k := by
  intro k
  induction k with
  | zero => intro acc; simp [runProg.runIter]
  | succ k ih =>
    intro acc
    have hstep : (runProg O tableScanStep (pairWord x acc)).val.length ≤ acc.length + 12 := by
      simp only [tableScanStep, runProg, runProg_orB_val, runProg_pair_val,
        runProg_normalizeBoolProg_val, fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · simp
      · simp only [pairWord_length, List.length_singleton]
        have h1 := sndWord_length_le acc
        have h2 := sndWord_length_le (sndWord acc)
        omega
      · simp only [pairWord_length, List.length_singleton]
        have h1 := sndWord_length_le acc
        have h2 := sndWord_length_le (sndWord acc)
        omega
    have h1 := ih (runProg O tableScanStep (pairWord x acc)).val
    simp only [runProg.runIter]; omega

private theorem uniformPolyClocked_tableScanStep :
    ∃ T : PolyBound, UniformPolyClocked tableScanStep T := by
  let hkey := uniformPolyClocked_snd uniformPolyClocked_fst_id
  let hst := uniformPolyClocked_snd_id
  let hflags := uniformPolyClocked_fst hst
  let hfound := uniformPolyClocked_fst hflags
  let hrem := uniformPolyClocked_snd hst
  let hentry := uniformPolyClocked_fst hrem
  let hrest := uniformPolyClocked_snd hrem
  exact ⟨_, uniformPolyClocked_ite (uniformPolyClocked_orB hfound (uniformPolyClocked_isNil hrem)) hst
    (uniformPolyClocked_ite (uniformPolyClocked_eqWord (uniformPolyClocked_fst hentry) hkey)
      (uniformPolyClocked_pair
        (uniformPolyClocked_pair (uniformPolyClocked_const [true])
          (uniformPolyClocked_normalizeBool (uniformPolyClocked_fst (uniformPolyClocked_snd hentry))))
        hrest)
      (uniformPolyClocked_pair
        (uniformPolyClocked_pair (uniformPolyClocked_const [false]) (uniformPolyClocked_const [false]))
        hrest))⟩

/-- `tableScanProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_tableScan : ∃ T : PolyBound, UniformPolyClocked tableScanProg T := by
  obtain ⟨ts, hts⟩ := uniformPolyClocked_tableScanStep
  have hinit := uniformPolyClocked_pair
    (uniformPolyClocked_pair (uniformPolyClocked_const [false]) (uniformPolyClocked_const [false]))
    uniformPolyClocked_fst_id
  obtain ⟨Ti, hTi⟩ := uniformPolyClocked_iter_bounded uniformPolyClocked_fst_id hinit hts
    (accBound := (PolyBound.lin.scale 14).add (PolyBound.const 12)) (fun O x k hk => by
      have h1 := tableScanStep_acc_len_linear O x k
        (runProg O (OracleProg.pair (OracleProg.pair (.const [false]) (.const [false])) (.fst .id)) x).val
      have hfl : (fstWord x).length ≤ x.length := fstWord_length_le x
      simp only [runProg, runProg_pair_val, pairWord_length, List.length_singleton] at hk h1 ⊢
      have ha := (PolyBound.lin.scale 14).eval_add_le (PolyBound.const 12) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at ha
      omega)
  exact ⟨_, uniformPolyClocked_fst hTi⟩

/-- `tableLookupProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_tableLookup : ∃ T : PolyBound, UniformPolyClocked tableLookupProg T := by
  obtain ⟨Ts, hTs⟩ := uniformPolyClocked_tableScan
  exact ⟨_, uniformPolyClocked_normalizeBool (uniformPolyClocked_snd hTs)⟩

/-- `tableHasKeyProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_tableHasKey : ∃ T : PolyBound, UniformPolyClocked tableHasKeyProg T := by
  obtain ⟨Ts, hTs⟩ := uniformPolyClocked_tableScan
  exact ⟨_, uniformPolyClocked_normalizeBool (uniformPolyClocked_fst hTs)⟩

/-- Single step checking `entryPred (pairWord ctx entry)` across a `packList` table.
Input is `pairWord (pairWord ctx T) (pairWord [ok] rem)`. -/
private def tableCheckStep (entryPred : OracleProg) : OracleProg :=
  let ctxP : OracleProg := .fst (.fst .id)
  let stateP : OracleProg := .snd .id
  let okP : OracleProg := .fst stateP
  let remP : OracleProg := .snd stateP
  .ite (.isNil remP)
    stateP
    (OracleProg.pair
      (.andB okP (.comp entryPred (OracleProg.pair ctxP (.fst remP))))
      (.snd remP))

/-- Program taking `pairWord ctx T` and returning `[true]` iff every entry `e` of `T` satisfies
`wordToBool (entryPred (pairWord ctx e)) = true`. -/
def tableAllEntriesOkProg (entryPred : OracleProg) : OracleProg :=
  normalizeBoolProg (.fst (.iter (.snd .id) (OracleProg.pair (.const [true]) (.snd .id))
    (tableCheckStep entryPred)))

private theorem runIter_tableCheck_nil (O : Oracle) (entryPred : OracleProg) (ctx T : Word) :
    ∀ n ok,
      (runProg.runIter O (tableCheckStep entryPred) (pairWord ctx T) n (pairWord [ok] [])).val =
        pairWord [ok] []
  | 0, _ => by simp [runProg.runIter]
  | n + 1, ok => by
    simp only [runProg.runIter, tableCheckStep, runProg, sndWord_pairWord,
      List.isEmpty_nil, wordToBool_singleton, ↓reduceIte]
    exact runIter_tableCheck_nil O entryPred ctx T n ok

private theorem runIter_tableCheck_entries (O : Oracle) (entryPred : OracleProg) (ctx T : Word) :
    ∀ (entries : List (Word × Bool × Word)) (n : Nat) (ok : Bool),
      entries.length ≤ n →
      fstWord (runProg.runIter O (tableCheckStep entryPred) (pairWord ctx T) n
        (pairWord [ok] (encodeTable entries))).val =
      [ok && entries.all (fun e =>
        wordToBool (runProg O entryPred (pairWord ctx (encodeTableEntry e.1 e.2.1 e.2.2))).val)]
  | [], n, ok, _ => by
    simp only [encodeTable, List.map_nil, packList, List.all_nil, Bool.and_true]
    rw [runIter_tableCheck_nil]
    simp
  | (q, a, u) :: rest, 0, _, hn => by simp at hn
  | (q, a, u) :: rest, n + 1, ok, hn => by
    have hne : (encodeTable ((q, a, u) :: rest)).isEmpty = false := by
      simp [encodeTable, packList, pairWord]
    have hstep_val : (runProg O (tableCheckStep entryPred)
        (pairWord (pairWord ctx T) (pairWord [ok] (encodeTable ((q, a, u) :: rest))))).val =
        pairWord [ok && wordToBool (runProg O entryPred
          (pairWord ctx (encodeTableEntry q a u))).val] (encodeTable rest) := by
      simp only [tableCheckStep, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
        hne, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
      have hfst : fstWord (encodeTable ((q, a, u) :: rest)) = encodeTableEntry q a u := by
        simp [encodeTable, packList]
      have hsnd : sndWord (encodeTable ((q, a, u) :: rest)) = encodeTable rest := by
        simp [encodeTable, packList]
      rw [hfst, hsnd]
    rw [runProg.runIter]
    dsimp only
    rw [hstep_val]
    rw [runIter_tableCheck_entries O entryPred ctx T rest n _ (by simp at hn; omega)]
    simp [Bool.and_assoc]

/-- Exact semantics of `tableAllEntriesOkProg entryPred` on `pairWord ctx (encodeTable entries)`. -/
theorem runProg_tableAllEntriesOk_val (O : Oracle) (entryPred : OracleProg) (ctx : Word)
    (entries : List (Word × Bool × Word)) :
    (runProg O (tableAllEntriesOkProg entryPred) (pairWord ctx (encodeTable entries))).val =
      [entries.all (fun e =>
        wordToBool (runProg O entryPred (pairWord ctx (encodeTableEntry e.1 e.2.1 e.2.2))).val)] := by
  simp only [tableAllEntriesOkProg, runProg_normalizeBoolProg_val, runProg, runProg_pair_val,
    sndWord_pairWord]
  rw [runIter_tableCheck_entries O entryPred ctx (encodeTable entries) entries
    (encodeTable entries).length true (encodeTable_length_ge entries)]
  simp

private theorem tableCheckStep_acc_len_linear (O : Oracle) (entryPred : OracleProg) (x : Word) :
    ∀ k acc, (runProg.runIter O (tableCheckStep entryPred) x k acc).val.length ≤ acc.length + 4 * k := by
  intro k
  induction k with
  | zero => intro acc; simp [runProg.runIter]
  | succ k ih =>
    intro acc
    have hstep : (runProg O (tableCheckStep entryPred) (pairWord x acc)).val.length ≤
        acc.length + 4 := by
      simp only [tableCheckStep, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · simp
      · simp only [pairWord_length, List.length_singleton]
        have h1 := sndWord_length_le acc
        have h2 := sndWord_length_le (sndWord acc)
        omega
    have h1 := ih (runProg O (tableCheckStep entryPred) (pairWord x acc)).val
    simp only [runProg.runIter]; omega

/-- Uniform polynomial clocking of `tableAllEntriesOkProg entryPred`. -/
theorem uniformPolyClocked_tableAllEntriesOk {entryPred : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked entryPred tp) :
    ∃ T : PolyBound, UniformPolyClocked (tableAllEntriesOkProg entryPred) T := by
  let hctx := uniformPolyClocked_fst uniformPolyClocked_fst_id
  let hst := uniformPolyClocked_snd_id
  let hok := uniformPolyClocked_fst hst
  let hrem := uniformPolyClocked_snd hst
  let hstep := uniformPolyClocked_ite (uniformPolyClocked_isNil hrem) hst
    (uniformPolyClocked_pair
      (uniformPolyClocked_andB hok
        (uniformPolyClocked_comp hp (uniformPolyClocked_pair hctx (uniformPolyClocked_fst hrem))))
      (uniformPolyClocked_snd hrem))
  have hinit := uniformPolyClocked_pair (uniformPolyClocked_const [true]) uniformPolyClocked_snd_id
  obtain ⟨Ti, hTi⟩ := uniformPolyClocked_iter_bounded uniformPolyClocked_snd_id hinit hstep
    (accBound := (PolyBound.lin.scale 6).add (PolyBound.const 4)) (fun O x k hk => by
      have h1 := tableCheckStep_acc_len_linear O entryPred x k
        (runProg O (OracleProg.pair (.const [true]) (.snd .id)) x).val
      have hsl : (sndWord x).length ≤ x.length := sndWord_length_le x
      have hlen_init : (runProg O (OracleProg.pair (.const [true]) (.snd .id)) x).val.length =
          (sndWord x).length + 4 := by
        simp [runProg_pair_val, runProg, pairWord_length]; omega
      have hk' : k ≤ (sndWord x).length := by simpa [runProg] using hk
      have ha := (PolyBound.lin.scale 6).eval_add_le (PolyBound.const 4) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at ha
      change (runProg.runIter O (tableCheckStep entryPred) x k
        (runProg O (OracleProg.pair (.const [true]) (.snd .id)) x).val).val.length ≤ _
      omega)
  exact ⟨_, uniformPolyClocked_normalizeBool (uniformPolyClocked_fst hTi)⟩

/-- Soundness bridge between `tableAllEntriesOkProg` and `tableScanProg`: if every entry visited
by `tableAllEntriesOkProg` satisfies `entryPred` on `ctx`, then any entry matched by
`tableScanProg` satisfies `entryPred` on `ctx` as well. -/
theorem tableScan_entry_verified (O : Oracle) (entryPred : OracleProg) (ctx T key : Word) :
    ∀ (n : Nat) (rem : Word),
      wordToBool (fstWord (runProg.runIter O (tableCheckStep entryPred) (pairWord ctx T) n
        (pairWord [true] rem)).val) = true →
      wordToBool (fstWord (fstWord (runProg.runIter O tableScanStep (pairWord T key) n
        (pairWord (pairWord [false] [false]) rem)).val)) = true →
      ∃ e : Word,
        fstWord e = key ∧
        wordToBool (fstWord (sndWord e)) =
          wordToBool (sndWord (fstWord (runProg.runIter O tableScanStep (pairWord T key) n
            (pairWord (pairWord [false] [false]) rem)).val)) ∧
        wordToBool (runProg O entryPred (pairWord ctx e)).val = true := by
  have hcheck_false : ∀ k r,
      wordToBool (fstWord (runProg.runIter O (tableCheckStep entryPred) (pairWord ctx T) k
        (pairWord [false] r)).val) = false := by
    intro k; induction k with
    | zero => intro r; simp [runProg.runIter]
    | succ k ihk =>
      intro r
      rw [runProg.runIter]
      dsimp only
      have hstep : (runProg O (tableCheckStep entryPred)
          (pairWord (pairWord ctx T) (pairWord [false] r))).val =
          if r.isEmpty then pairWord [false] r else pairWord [false] (sndWord r) := by
        simp only [tableCheckStep, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton, Bool.false_and]
        split_ifs <;> rfl
      rw [hstep]
      split_ifs
      · exact ihk r
      · exact ihk (sndWord r)
  intro n
  induction n with
  | zero =>
    intro rem _ hf
    simp [runProg.runIter] at hf
  | succ n ih =>
    intro rem hchk hf
    by_cases hrem : rem.isEmpty = true
    · have hnil : rem = [] := List.isEmpty_iff.mp hrem
      subst hnil
      rw [runIter_tableScan_nil] at hf
      simp at hf
    · have hne : rem.isEmpty = false := by cases h : rem.isEmpty <;> simp_all
      have hchk_step : (runProg O (tableCheckStep entryPred)
          (pairWord (pairWord ctx T) (pairWord [true] rem))).val =
          pairWord [wordToBool (runProg O entryPred (pairWord ctx (fstWord rem))).val]
            (sndWord rem) := by
        simp [tableCheckStep, runProg, runProg_pair_val, hne]
      rw [runProg.runIter] at hchk
      dsimp only at hchk
      rw [hchk_step] at hchk
      have hscan_step : (runProg O tableScanStep
          (pairWord (pairWord T key) (pairWord (pairWord [false] [false]) rem))).val =
          if fstWord (fstWord rem) = key then
            pairWord (pairWord [true] [wordToBool (fstWord (sndWord (fstWord rem)))]) (sndWord rem)
          else
            pairWord (pairWord [false] [false]) (sndWord rem) := by
        simp only [tableScanStep, runProg, runProg_orB_val, runProg_pair_val,
          runProg_normalizeBoolProg_val, fstWord_pairWord, sndWord_pairWord, hne,
          wordToBool_singleton, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases hkey : fstWord (fstWord rem) = key <;> simp [hkey]
      rw [runProg.runIter] at hf ⊢
      dsimp only at hf ⊢
      rw [hscan_step] at hf ⊢
      cases hcur : wordToBool (runProg O entryPred (pairWord ctx (fstWord rem))).val with
      | false =>
        rw [hcur] at hchk
        rw [hcheck_false] at hchk
        cases hchk
      | true =>
        rw [hcur] at hchk
        by_cases hkey : fstWord (fstWord rem) = key
        · simp only [hkey, ↓reduceIte] at hf ⊢
          rw [runIter_tableScan_found]
          refine ⟨fstWord rem, hkey, ?_, hcur⟩
          simp
        · simp only [hkey, ↓reduceIte] at hf ⊢
          exact ih (sndWord rem) hchk hf

private theorem lookupTableSpec_mem_of_all {entries : List (Word × Bool × Word)} {B : Oracle}
    (hall : ∀ e ∈ entries, e.2.1 = B e.1) :
    ∀ {key a}, lookupTableSpec entries key = some a → a = B key := by
  induction entries with
  | nil => intro key a h; simp [lookupTableSpec] at h
  | cons e rest ih =>
    intro key a h
    rcases e with ⟨q, b, u⟩
    simp only [lookupTableSpec] at h
    split_ifs at h with hq
    · cases h
      subst hq
      exact hall (q, a, u) (List.mem_cons_self ..)
    · exact ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) h

private theorem lookupTableSpec_isSome_of_mem {entries : List (Word × Bool × Word)}
    {q : Word} {a : Bool} {u : Word} (hmem : (q, a, u) ∈ entries) :
    (lookupTableSpec entries q).isSome = true := by
  induction entries with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨q', b', u'⟩
    simp only [lookupTableSpec]
    by_cases hq : q' = q
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with h1; exact absurd h1.symm hq
      · exact ih htail

/-- **Oracle-Call Witness Elimination (`NP^{NP^A ∩ co-NP^A} = NP^A`):**
Whenever `B ∈ NP^A ∩ co-NP^A` and `L ∈ NP^B`, we have `L ∈ NP^A` via concrete query-table
verification (`tableLookupProg`, `tableHasKeyProg`, `tableAllEntriesOkProg`). -/
theorem elim_np_coNP_oracle {A B L : Lang}
    (hBnp : InNPOracle A B) (hBconp : InCoNPOracle A B) (hLB : InNPOracle B L) :
    InNPOracle A L := by
  rcases hBnp with ⟨vP, tP, wbP, htP, hvP⟩
  rcases hBconp with ⟨vN, tN, wbN, htN, hvN⟩
  rcases hLB with ⟨vL, tL, wbL, htL, hvL⟩
  obtain ⟨TuP, hTuP⟩ := uniformPolyClocked_polyUnary wbP
  obtain ⟨TuN, hTuN⟩ := uniformPolyClocked_polyUnary wbN
  obtain ⟨TuL, hTuL⟩ := uniformPolyClocked_polyUnary wbL
  obtain ⟨Tlkp, hTlkp⟩ := uniformPolyClocked_tableLookup
  obtain ⟨Thas, hThas⟩ := uniformPolyClocked_tableHasKey
  let eP : OracleProg := .snd .id
  let qP : OracleProg := .fst eP
  let aP : OracleProg := .fst (.snd eP)
  let uP : OracleProg := .snd (.snd eP)
  let posCheck : OracleProg :=
    .andB (.lenLe uP (.comp (polyUnaryProg wbP) qP)) (.comp vP (OracleProg.pair qP uP))
  let negCheck : OracleProg :=
    .andB (.lenLe uP (.comp (polyUnaryProg wbN) qP)) (.comp vN (OracleProg.pair qP uP))
  let entryPred : OracleProg := .ite aP posCheck negCheck
  have heP := uniformPolyClocked_snd_id
  have hqP := uniformPolyClocked_fst heP
  have haP := uniformPolyClocked_fst (uniformPolyClocked_snd heP)
  have huP := uniformPolyClocked_snd (uniformPolyClocked_snd heP)
  have hentryPred : ∃ Tep, UniformPolyClocked entryPred Tep :=
    ⟨_, uniformPolyClocked_ite haP
      (uniformPolyClocked_andB (uniformPolyClocked_lenLe huP (uniformPolyClocked_comp hTuP hqP))
        (uniformPolyClocked_comp htP (uniformPolyClocked_pair hqP huP)))
      (uniformPolyClocked_andB (uniformPolyClocked_lenLe huP (uniformPolyClocked_comp hTuN hqP))
        (uniformPolyClocked_comp htN (uniformPolyClocked_pair hqP huP)))⟩
  rcases hentryPred with ⟨Tep, hTep⟩
  obtain ⟨Tall, hTall⟩ := uniformPolyClocked_tableAllEntriesOk hTep
  let xP : OracleProg := .fst .id
  let wP : OracleProg := .fst (.snd .id)
  let tP_arg : OracleProg := .snd (.snd .id)
  let xwP : OracleProg := OracleProg.pair xP wP
  have hxP := uniformPolyClocked_fst_id
  have hwP := uniformPolyClocked_fst uniformPolyClocked_snd_id
  have hTP := uniformPolyClocked_snd uniformPolyClocked_snd_id
  have hxwP := uniformPolyClocked_pair hxP hwP
  have hbit : ∀ O z arg,
      (runProg O tableLookupProg (pairWord (runProg O tP_arg z).val arg)).val =
        [inducedOracle O tableLookupProg (runProg O tP_arg z).val arg] := by
    intro O z arg; simp [tableLookupProg, inducedOracle]
  obtain ⟨Tinl, hTinl⟩ := uniformPolyClocked_inlineOracleCtx htL hTlkp hTP hxwP hbit
  obtain ⟨Tqok, hTqok⟩ := uniformPolyClocked_allQueriesOkCtx htL hTlkp hThas hTP hxwP hbit
  let vNew : OracleProg :=
    .andB (.lenLe wP (.comp (polyUnaryProg wbL) xP))
      (.andB (.comp (tableAllEntriesOkProg entryPred) (OracleProg.pair (.const []) tP_arg))
        (.andB (.comp (allQueriesOkCtx tableLookupProg tableHasKeyProg vL)
            (OracleProg.pair tP_arg xwP))
          (.comp (inlineOracleCtx tableLookupProg vL) (OracleProg.pair tP_arg xwP))))
  have hvNew_clk : ∃ Tv, UniformPolyClocked vNew Tv :=
    ⟨_, uniformPolyClocked_andB
      (uniformPolyClocked_lenLe hwP (uniformPolyClocked_comp hTuL hxP))
      (uniformPolyClocked_andB
        (uniformPolyClocked_comp hTall (uniformPolyClocked_pair (uniformPolyClocked_const []) hTP))
        (uniformPolyClocked_andB hTqok hTinl))⟩
  rcases hvNew_clk with ⟨Tv, hTv⟩
  let xwLenB : PolyBound := (PolyBound.lin.scale 2).add (wbL.add (PolyBound.const 2))
  let stepLB : PolyBound := tL.comp xwLenB
  let certB : PolyBound := (wbP.add wbN).comp stepLB
  let entryB : PolyBound := (stepLB.scale 2).add (certB.add (PolyBound.const 6))
  let tableB : PolyBound := stepLB.mul ((entryB.scale 2).add (PolyBound.const 2))
  let totalWB : PolyBound := (wbL.scale 2).add (tableB.add (PolyBound.const 2))
  refine ⟨vNew, Tv, totalWB, hTv, fun x => ?_⟩
  rw [hvL x]
  constructor
  · rintro ⟨w, hw, hacc⟩
    let qs := (runProg B vL (pairWord x w)).queries
    have hcert : ∀ q : Word, ∃ u : Word,
        u.length ≤ (wbP.add wbN).eval q.length ∧
        wordToBool (runProg A entryPred (pairWord [] (encodeTableEntry q (B q) u))).val = true := by
      intro q
      cases hBq : B q with
      | true =>
        obtain ⟨u, hu, hok⟩ := (hvP q).mp hBq
        refine ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_add_right _ _) (wbP.eval_add_le wbN q.length)), ?_⟩
        simp [entryPred, posCheck, eP, qP, aP, uP, encodeTableEntry, runProg, runProg_pair_val,
          runProg_polyUnary_length, hu, hok]
      | false =>
        have hcomp : compLang B q = true := by simp [compLang, hBq]
        obtain ⟨u, hu, hok⟩ := (hvN q).mp hcomp
        refine ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_add_left _ _) (wbP.eval_add_le wbN q.length)), ?_⟩
        simp [entryPred, negCheck, eP, qP, aP, uP, encodeTableEntry, runProg, runProg_pair_val,
          runProg_polyUnary_length, hu, hok]
    choose certOf hcert_len hcert_ok using hcert
    let entries : List (Word × Bool × Word) := qs.map fun q => (q, B q, certOf q)
    let T := encodeTable entries
    have hxw_len : (pairWord x w).length ≤ xwLenB.eval x.length := by
      rw [pairWord_length]
      have h1 := (PolyBound.lin.scale 2).eval_add_le (wbL.add (PolyBound.const 2)) x.length
      have h2 := wbL.eval_add_le (PolyBound.const 2) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin] at h1; rw [PolyBound.eval_const] at h2
      dsimp only [xwLenB]; omega
    have hsteps_le : (runProg B vL (pairWord x w)).steps ≤ stepLB.eval x.length :=
      Nat.le_trans (htL B _) (Nat.le_trans (tL.mono hxw_len) (tL.eval_comp_le xwLenB x.length))
    have hT_len : T.length ≤ tableB.eval x.length := by
      have hpack := packList_length_le (entryB.eval x.length)
        (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2) (fun item hitem => by
          rcases List.mem_map.mp hitem with ⟨e, he, rfl⟩
          rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
          have hql : q.length ≤ stepLB.eval x.length :=
            Nat.le_trans (runProg_query_length_le_steps B vL (pairWord x w) hq) hsteps_le
          have hul : (certOf q).length ≤ certB.eval x.length :=
            Nat.le_trans (hcert_len q)
              (Nat.le_trans ((wbP.add wbN).mono hql) ((wbP.add wbN).eval_comp_le stepLB x.length))
          simp only [encodeTableEntry, pairWord_length, List.length_singleton]
          have h1 := (stepLB.scale 2).eval_add_le (certB.add (PolyBound.const 6)) x.length
          have h2 := certB.eval_add_le (PolyBound.const 6) x.length
          rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
          dsimp only [entryB]; omega)
      have hlen_e : (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2).length ≤
          stepLB.eval x.length := by
        simp only [List.length_map, entries]
        exact Nat.le_trans (runProg_queries_length_le_steps B vL (pairWord x w)) hsteps_le
      have hmul : (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2).length *
          (2 * entryB.eval x.length + 2) ≤ tableB.eval x.length := by
        rw [show tableB.eval x.length = stepLB.eval x.length *
            ((entryB.scale 2).add (PolyBound.const 2)).eval x.length from PolyBound.eval_mul ..]
        have h1 := (entryB.scale 2).eval_add_le (PolyBound.const 2) x.length
        rw [PolyBound.eval_scale, PolyBound.eval_const] at h1
        exact Nat.mul_le_mul hlen_e h1
      exact Nat.le_trans hpack hmul
    refine ⟨pairWord w T, ?_, ?_⟩
    · rw [pairWord_length]
      have h1 := (wbL.scale 2).eval_add_le (tableB.add (PolyBound.const 2)) x.length
      have h2 := tableB.eval_add_le (PolyBound.const 2) x.length
      rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
      dsimp only [totalWB]; omega
    · have hind : inducedOracle A tableLookupProg T = tableOracle entries := by
        funext key; simp [inducedOracle, T, runProg_tableLookup_val]
      have hagree : ∀ q ∈ qs, B q = tableOracle entries q := by
        intro q hq
        have hmem : (q, B q, certOf q) ∈ entries := List.mem_map.mpr ⟨q, hq, rfl⟩
        have hsome := lookupTableSpec_isSome_of_mem hmem
        cases hlkp : lookupTableSpec entries q with
        | none => simp [hlkp] at hsome
        | some b =>
          have hall : ∀ e ∈ entries, e.2.1 = B e.1 := by
            intro e he; rcases List.mem_map.mp he with ⟨q', _, rfl⟩; rfl
          have hb := lookupTableSpec_mem_of_all hall hlkp
          simp [tableOracle, hlkp, hb]
      have hcongr : runProg B vL (pairWord x w) = runProg (tableOracle entries) vL (pairWord x w) :=
        runProg_oracle_congr B (tableOracle entries) vL (pairWord x w) hagree
      have hbitT : ∀ key, (runProg A tableLookupProg (pairWord T key)).val =
          [inducedOracle A tableLookupProg T key] := fun key => by
        simp [tableLookupProg, inducedOracle]
      have hall_ent : entries.all (fun e =>
          wordToBool (runProg A entryPred (pairWord [] (encodeTableEntry e.1 e.2.1 e.2.2))).val) = true := by
        rw [List.all_eq_true]
        intro e he; rcases List.mem_map.mp he with ⟨q, _, rfl⟩; exact hcert_ok q
      have hall_q : (runProg (tableOracle entries) vL (pairWord x w)).queries.all
          (fun q => wordToBool (runProg A tableHasKeyProg (pairWord T q)).val) = true := by
        rw [← hcongr, List.all_eq_true]
        intro q hq
        rw [show T = encodeTable entries from rfl, runProg_tableHasKey_val, wordToBool_singleton]
        exact lookupTableSpec_isSome_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp only [vNew, runProg, runProg_pair_val, xP, wP, tP_arg, xwP, fstWord_pairWord,
        sndWord_pairWord, runProg_polyUnary_length, hw, decide_true, wordToBool_singleton,
        Bool.true_and]
      rw [show T = encodeTable entries from rfl, runProg_tableAllEntriesOk_val, hall_ent]
      rw [show encodeTable entries = T from rfl,
        runProg_allQueriesOkCtx_val A tableLookupProg tableHasKeyProg T hbitT vL (pairWord x w),
        runProg_inlineOracleCtx_val A tableLookupProg T hbitT vL (pairWord x w), hind, hall_q,
        ← hcongr]
      simpa using hacc
  · rintro ⟨wT, _, hacc⟩
    let w := fstWord wT
    let T := sndWord wT
    simp only [vNew, runProg, runProg_pair_val, xP, wP, tP_arg, xwP, fstWord_pairWord,
      sndWord_pairWord, runProg_polyUnary_length, wordToBool_singleton, Bool.and_eq_true,
      decide_eq_true_eq] at hacc
    rcases hacc with ⟨hw, hallT, hqok, hval⟩
    have hbitT : ∀ key, (runProg A tableLookupProg (pairWord T key)).val =
        [inducedOracle A tableLookupProg T key] := fun key => by
      simp [tableLookupProg, inducedOracle]
    rw [runProg_allQueriesOkCtx_val A tableLookupProg tableHasKeyProg T hbitT vL (pairWord x w),
      wordToBool_singleton, List.all_eq_true] at hqok
    rw [runProg_inlineOracleCtx_val A tableLookupProg T hbitT vL (pairWord x w)] at hval
    have hagree : ∀ q ∈ (runProg (inducedOracle A tableLookupProg T) vL (pairWord x w)).queries,
        inducedOracle A tableLookupProg T q = B q := by
      intro q hq
      have hfound := hqok q hq
      simp only [tableHasKeyProg, tableScanProg, runProg_normalizeBoolProg_val, runProg,
        runProg_pair_val, fstWord_pairWord, wordToBool_singleton] at hfound
      simp only [tableAllEntriesOkProg, runProg_normalizeBoolProg_val, runProg, runProg_pair_val,
        sndWord_pairWord, wordToBool_singleton] at hallT
      obtain ⟨e, he_key, he_ans, he_ok⟩ :=
        tableScan_entry_verified A entryPred [] T q T.length T hallT hfound
      have hind_eq : inducedOracle A tableLookupProg T q = wordToBool (fstWord (sndWord e)) := by
        rw [he_ans]
        simp [inducedOracle, tableLookupProg, tableScanProg, runProg, runProg_pair_val]
      rw [hind_eq]
      simp only [entryPred, posCheck, negCheck, eP, qP, aP, uP, runProg, runProg_pair_val,
        sndWord_pairWord, runProg_polyUnary_length, he_key] at he_ok
      cases hb : wordToBool (fstWord (sndWord e)) with
      | true =>
        simp only [hb, ↓reduceIte, wordToBool_singleton, Bool.and_eq_true,
          decide_eq_true_eq] at he_ok
        exact ((hvP q).mpr ⟨sndWord (sndWord e), he_ok.1, he_ok.2⟩).symm
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, wordToBool_singleton,
          Bool.and_eq_true, decide_eq_true_eq] at he_ok
        have hcn : compLang B q = true := (hvN q).mpr ⟨sndWord (sndWord e), he_ok.1, he_ok.2⟩
        simp only [compLang, Bool.not_eq_true'] at hcn
        exact hcn.symm
    have hcongr := runProg_oracle_congr (inducedOracle A tableLookupProg T) B vL (pairWord x w) hagree
    rw [hcongr] at hval
    exact ⟨w, hw, hval⟩

/-- **Exact Level-1 Characterization (`L_1 = NP ∩ co-NP`, Schöning 1983, Theorem 2.1 / §3):**
A language `A` belongs to `L_1` if and only if `A ∈ NP ∩ co-NP`. -/
theorem lowLevel_one_iff_np_inter_coNP (A : Lang) :
    LowLevel 1 A ↔ InNP A ∧ InCoNP A := by
  constructor
  · intro hL1
    refine ⟨hL1.1, ?_⟩
    have hcompP : InPOracle A (compLang A) := inPOracle_comp (inPOracle_self A)
    have hcomp1 : InSigmaP 1 A (compLang A) :=
      (inSigmaP_one_iff A (compLang A)).mpr (inPOracle_sub_inNPOracle hcompP)
    exact (inSigmaP_one_iff emptyOracle (compLang A)).mp (hL1.2 (compLang A) hcomp1)
  · rintro ⟨hNP, hCoNP⟩
    refine ⟨hNP, fun L hL => ?_⟩
    have hLnp : InNPOracle A L := (inSigmaP_one_iff A L).mp hL
    exact (inSigmaP_one_iff emptyOracle L).mpr (elim_np_coNP_oracle hNP hCoNP hLnp)

end PNP.Schoning83
