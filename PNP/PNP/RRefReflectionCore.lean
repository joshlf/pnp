import PNP.ProofAutomatabilityCore
import PNP.EFAutomatabilityBarrier
import PNP.DAGResolutionWidthSize
import PNP.BinarySATCodecBridge
import PNP.DAGResolutionWordCore
import PNP.DAGResolutionVerifier

/-!
# Atserias–Müller (2020) `REF`/`RREF` Reflection Formulas & Satisfiable Upper Bound (Lemma 11)

This module defines the Atserias–Müller (2020) propositional reflection formulas `refCNF F s`
(`REF(F, s)`, Table 4 `(A1)–(A21)`) and `rrefCNF F s` (`RREF(F, s)`, Table 5 `(A1)–(A24)`),
together with the constructive polynomial-size Resolution refutation when `F` is satisfiable:

1. **Section 1 (`REF(F, s)` and `RREF(F, s)` Syntax & Index Metrics):**
   Defines the typed variable alphabet `RRefSym n m s` (`D[u, i, b]`, `V[u, i]`, `I[u, j]`,
   `L[u, v]`, `R[u, v]`, `P[u]`), round-trip encoding/decoding (`decodeRRefSym_encodeRRefSym`),
   clause index sets `refClauseIndices`, index-width metrics `refClauseIndexWidth` /
   `rrefClauseIndexWidth`, and exact CNF blocks `refBlock`, `refCNF`, `rrefCNF`.
2. **Section 2 (Pudlák–Atserias–Müller Upper Bound, Lemma 11):**
   Constructs `rref_sat_upper_bound`: whenever `F : CNF n` is satisfied by `α`, `rrefCNF F s`
   admits an explicit `DAGResProof` of length at most
   `14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)`.
-/

namespace PNP.RRefReflectionCore

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Variables and Clauses of `REF(F, s)` and `RREF(F, s)` -/

section ReflectionFormulas

/-- Total number of propositional variables in `refCNF F s` (`REF(F, s)`) for an `n`-variable,
`m`-clause CNF and line count `s`. -/
def refVarCount (n m s : Nat) : Nat :=
  2 * (s * n) + s * (n + 1) + s * (m + 1) + 2 * (s * (s + 1))

/-- Total number of propositional variables in `rrefCNF F s` (`RREF(F, s)`), extending
`refVarCount n m s` with `s` selector variables `P[u]`. -/
def rrefVarCount (n m s : Nat) : Nat :=
  refVarCount n m s + s

private theorem pair_idx_lt {u a b A : Nat} (hu : u < A) (hb : b < a) :
    u * a + b < A * a := by
  have h1 : u + 1 ≤ A := hu
  calc u * a + b < u * a + a := Nat.add_lt_add_left hb _
    _ = (u + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A * a := Nat.mul_le_mul_right a h1

/-- Symbolic tag identifying each propositional variable of `REF(F, s)` or `RREF(F, s)`. -/
inductive RRefSym (n m s : Nat) where
  | d (u : Fin s) (i : Fin n) (b : Bool)
  | v (u : Fin s) (i : Fin (n + 1))
  | ax (u : Fin s) (j : Fin (m + 1))
  | l (u : Fin s) (v : Fin (s + 1))
  | r (u : Fin s) (v : Fin (s + 1))
  | p (u : Fin s)
  deriving DecidableEq, Repr

/-- Variable `D[u, i, b]` in `Fin (refVarCount n m s)`. -/
def refVarD {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) : Fin (refVarCount n m s) :=
  ⟨(if b then s * n else 0) + (u.val * n + i.val), by
    have h1 := pair_idx_lt u.isLt i.isLt
    cases b
    · simp only [refVarCount, ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [refVarCount, ↓reduceIte]; omega⟩

/-- Variable `V[u, i]` in `Fin (refVarCount n m s)`. -/
def refVarV {n m s : Nat} (u : Fin s) (i : Fin (n + 1)) : Fin (refVarCount n m s) :=
  ⟨2 * (s * n) + (u.val * (n + 1) + i.val), by
    have h1 := pair_idx_lt u.isLt i.isLt
    dsimp only [refVarCount]; omega⟩

/-- Variable `I[u, j]` in `Fin (refVarCount n m s)`. -/
def refVarI {n m s : Nat} (u : Fin s) (j : Fin (m + 1)) : Fin (refVarCount n m s) :=
  ⟨2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val), by
    have h1 := pair_idx_lt u.isLt j.isLt
    dsimp only [refVarCount]; omega⟩

/-- Variable `L[u, v]` in `Fin (refVarCount n m s)`. -/
def refVarL {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) : Fin (refVarCount n m s) :=
  ⟨2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val), by
    have h1 := pair_idx_lt u.isLt v.isLt
    dsimp only [refVarCount]; omega⟩

/-- Variable `R[u, v]` in `Fin (refVarCount n m s)`. -/
def refVarR {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) : Fin (refVarCount n m s) :=
  ⟨2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val), by
    have h1 := pair_idx_lt u.isLt v.isLt
    dsimp only [refVarCount]; omega⟩

/-- Embed a `refVarCount` variable into `rrefVarCount`. -/
def liftRefVar {n m s : Nat} (x : Fin (refVarCount n m s)) : Fin (rrefVarCount n m s) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ s)⟩

/-- Variable `D[u, i, b]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarD {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) : Fin (rrefVarCount n m s) :=
  liftRefVar (refVarD u i b)

/-- Variable `V[u, i]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarV {n m s : Nat} (u : Fin s) (i : Fin (n + 1)) : Fin (rrefVarCount n m s) :=
  liftRefVar (refVarV u i)

/-- Variable `I[u, j]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarI {n m s : Nat} (u : Fin s) (j : Fin (m + 1)) : Fin (rrefVarCount n m s) :=
  liftRefVar (refVarI u j)

/-- Variable `L[u, v]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarL {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) : Fin (rrefVarCount n m s) :=
  liftRefVar (refVarL u v)

/-- Variable `R[u, v]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarR {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) : Fin (rrefVarCount n m s) :=
  liftRefVar (refVarR u v)

/-- Selector variable `P[u]` in `Fin (rrefVarCount n m s)`. -/
def rrefVarP {n m s : Nat} (u : Fin s) : Fin (rrefVarCount n m s) :=
  ⟨refVarCount n m s + u.val, by dsimp only [rrefVarCount]; omega⟩

/-- Encode any `RRefSym` into `Fin (rrefVarCount n m s)`. -/
def encodeRRefSym {n m s : Nat} : RRefSym n m s → Fin (rrefVarCount n m s)
  | .d u i b => rrefVarD u i b
  | .v u i => rrefVarV u i
  | .ax u j => rrefVarI u j
  | .l u v => rrefVarL u v
  | .r u v => rrefVarR u v
  | .p u => rrefVarP u

/-- Decode any `Fin (rrefVarCount n m s)` back to its `RRefSym` tag. -/
def decodeRRefSym {n m s : Nat} (x : Fin (rrefVarCount n m s)) : RRefSym n m s :=
  if h0 : x.val < s * n then
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h0
      · exact hn
    .d ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr h0⟩ ⟨x.val % n, Nat.mod_lt _ hn⟩ false
  else if h1 : x.val < 2 * (s * n) then
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h1
      · exact hn
    .d ⟨(x.val - s * n) / n, (Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩
      ⟨(x.val - s * n) % n, Nat.mod_lt _ hn⟩ true
  else if h2 : x.val < 2 * (s * n) + s * (n + 1) then
    .v ⟨(x.val - 2 * (s * n)) / (n + 1),
        (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mpr (by omega)⟩
      ⟨(x.val - 2 * (s * n)) % (n + 1), Nat.mod_lt _ (by omega)⟩
  else if h3 : x.val < 2 * (s * n) + s * (n + 1) + s * (m + 1) then
    .ax ⟨(x.val - (2 * (s * n) + s * (n + 1))) / (m + 1),
        (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mpr (by omega)⟩
      ⟨(x.val - (2 * (s * n) + s * (n + 1))) % (m + 1), Nat.mod_lt _ (by omega)⟩
  else if h4 : x.val < 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) then
    .l ⟨(x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) / (s + 1),
        (Nat.div_lt_iff_lt_mul (by omega : 0 < s + 1)).mpr (by omega)⟩
      ⟨(x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) % (s + 1),
        Nat.mod_lt _ (by omega)⟩
  else if h5 : x.val < refVarCount n m s then
    .r ⟨(x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) / (s + 1),
        (Nat.div_lt_iff_lt_mul (by omega : 0 < s + 1)).mpr (by
          dsimp only [refVarCount] at h5; omega)⟩
      ⟨(x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) % (s + 1),
        Nat.mod_lt _ (by omega)⟩
  else
    .p ⟨x.val - refVarCount n m s, by
      have hx := x.isLt; dsimp only [rrefVarCount] at hx; omega⟩

/-- Left-inverse property `decodeRRefSym (encodeRRefSym sym) = sym`. -/
theorem decodeRRefSym_encodeRRefSym {n m s : Nat} (sym : RRefSym n m s) :
    decodeRRefSym (encodeRRefSym sym) = sym := by
  cases sym with
  | d u i b =>
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hlt := pair_idx_lt u.isLt i.isLt
      have hdiv : (u.val * n + i.val) / n = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (u.val * n + i.val) % n = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarD, liftRefVar, refVarD]
      cases b
      · have h0 : (if false = true then s * n else 0) + (u.val * n + i.val) < s * n := by
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hlt
        rw [dite_eq_left_of_eq_true (eq_true h0)]
        congr 1
        · apply Fin.ext; simp [hdiv]
        · apply Fin.ext; simp [hmod]
      · have h0 : ¬ ((if true = true then s * n else 0) + (u.val * n + i.val) < s * n) := by
          simp only [↓reduceIte]; omega
        have h1 : (if true = true then s * n else 0) + (u.val * n + i.val) < 2 * (s * n) := by
          simp only [↓reduceIte]; omega
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        congr 1
        · apply Fin.ext; simp [hdiv]
        · apply Fin.ext; simp [hmod]
  | v u i =>
      have hlt := pair_idx_lt u.isLt i.isLt
      have hdiv : (u.val * (n + 1) + i.val) / (n + 1) = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < n + 1), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (u.val * (n + 1) + i.val) % (n + 1) = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarV, liftRefVar, refVarV]
      have h0 : ¬ (2 * (s * n) + (u.val * (n + 1) + i.val) < s * n) := by omega
      have h1 : ¬ (2 * (s * n) + (u.val * (n + 1) + i.val) < 2 * (s * n)) := by omega
      have h2 : 2 * (s * n) + (u.val * (n + 1) + i.val) < 2 * (s * n) + s * (n + 1) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_left_of_eq_true (eq_true h2)]
      have hsub : 2 * (s * n) + (u.val * (n + 1) + i.val) - 2 * (s * n) =
          u.val * (n + 1) + i.val := by omega
      congr 1
      · apply Fin.ext; simp [hsub, hdiv]
      · apply Fin.ext; simp [hsub, hmod]
  | ax u j =>
      have hlt := pair_idx_lt u.isLt j.isLt
      have hdiv : (u.val * (m + 1) + j.val) / (m + 1) = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (u.val * (m + 1) + j.val) % (m + 1) = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarI, liftRefVar, refVarI]
      have h0 : ¬ (2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) < s * n) := by omega
      have h1 : ¬ (2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) < 2 * (s * n)) := by omega
      have h2 : ¬ (2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) <
          2 * (s * n) + s * (n + 1)) := by omega
      have h3 : 2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) <
          2 * (s * n) + s * (n + 1) + s * (m + 1) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
      have hsub : 2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) -
          (2 * (s * n) + s * (n + 1)) = u.val * (m + 1) + j.val := by omega
      congr 1
      · apply Fin.ext; simp [hsub, hdiv]
      · apply Fin.ext; simp [hsub, hmod]
  | l u v =>
      have hlt := pair_idx_lt u.isLt v.isLt
      have hdiv : (u.val * (s + 1) + v.val) / (s + 1) = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < s + 1), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (u.val * (s + 1) + v.val) % (s + 1) = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarL, liftRefVar, refVarL]
      have h0 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) <
          s * n) := by omega
      have h1 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) <
          2 * (s * n)) := by omega
      have h2 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) <
          2 * (s * n) + s * (n + 1)) := by omega
      have h3 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) <
          2 * (s * n) + s * (n + 1) + s * (m + 1)) := by omega
      have h4 : 2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) <
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
        dite_eq_left_of_eq_true (eq_true h4)]
      have hsub : 2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) -
          (2 * (s * n) + s * (n + 1) + s * (m + 1)) = u.val * (s + 1) + v.val := by omega
      congr 1
      · apply Fin.ext; simp [hsub, hdiv]
      · apply Fin.ext; simp [hsub, hmod]
  | r u v =>
      have hlt := pair_idx_lt u.isLt v.isLt
      have hdiv : (u.val * (s + 1) + v.val) / (s + 1) = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < s + 1), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (u.val * (s + 1) + v.val) % (s + 1) = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarR, liftRefVar, refVarR]
      have h0 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) < s * n) := by omega
      have h1 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) < 2 * (s * n)) := by omega
      have h2 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) < 2 * (s * n) + s * (n + 1)) := by omega
      have h3 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) < 2 * (s * n) + s * (n + 1) + s * (m + 1)) := by omega
      have h4 : ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) <
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) := by omega
      have h5 : 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) < refVarCount n m s := by
        dsimp only [refVarCount]; omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
        dite_eq_right_of_eq_false (eq_false h4), dite_eq_left_of_eq_true (eq_true h5)]
      have hsub : 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) +
          (u.val * (s + 1) + v.val) -
          (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) =
          u.val * (s + 1) + v.val := by omega
      congr 1
      · apply Fin.ext; simp [hsub, hdiv]
      · apply Fin.ext; simp [hsub, hmod]
  | p u =>
      dsimp only [encodeRRefSym, decodeRRefSym, rrefVarP]
      have hrc : refVarCount n m s =
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + s * (s + 1) := by
        dsimp only [refVarCount]; omega
      have h0 : ¬ (refVarCount n m s + u.val < s * n) := by omega
      have h1 : ¬ (refVarCount n m s + u.val < 2 * (s * n)) := by omega
      have h2 : ¬ (refVarCount n m s + u.val < 2 * (s * n) + s * (n + 1)) := by omega
      have h3 : ¬ (refVarCount n m s + u.val <
          2 * (s * n) + s * (n + 1) + s * (m + 1)) := by omega
      have h4 : ¬ (refVarCount n m s + u.val <
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) := by omega
      have h5 : ¬ (refVarCount n m s + u.val < refVarCount n m s) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
        dite_eq_right_of_eq_false (eq_false h4), dite_eq_right_of_eq_false (eq_false h5)]
      congr 1; apply Fin.ext; simp

/-- Injectivity of `encodeRRefSym`. -/
theorem encodeRRefSym_inj {n m s : Nat} {a b : RRefSym n m s}
    (h : encodeRRefSym a = encodeRRefSym b) : a = b := by
  have hc := congrArg decodeRRefSym h
  rwa [decodeRRefSym_encodeRRefSym, decodeRRefSym_encodeRRefSym] at hc

/-- Index `u : Fin s` mentioned by a symbolic variable `RRefSym`. -/
def RRefSym.idx {n m s : Nat} : RRefSym n m s → Fin s
  | .d u _ _ => u
  | .v u _ => u
  | .ax u _ => u
  | .l u _ => u
  | .r u _ => u
  | .p u => u

/-- Index `u : Fin s` mentioned by a variable of `RREF(F, s)`. -/
def rrefMentionIndex {n m s : Nat} (x : Fin (rrefVarCount n m s)) : Fin s :=
  (decodeRRefSym x).idx

/-- Index `u : Fin s` mentioned by a variable of `REF(F, s)`. -/
def refMentionIndex {n m s : Nat} (x : Fin (refVarCount n m s)) : Fin s :=
  rrefMentionIndex (liftRefVar x)

/-- Distinct indices `u ∈ [s]` mentioned in a clause over `REF(F, s)`. -/
def refClauseIndices {n m s : Nat} (c : Clause (refVarCount n m s)) : List (Fin s) :=
  (c.map (fun lt => refMentionIndex lt.var)).dedup

/-- Index-width of a clause over `REF(F, s)`. -/
def refClauseIndexWidth {n m s : Nat} (c : Clause (refVarCount n m s)) : Nat :=
  (refClauseIndices c).length

/-- Index-width of a clause over `RREF(F, s)`. -/
def rrefClauseIndexWidth {n m s : Nat} (c : Clause (rrefVarCount n m s)) : Nat :=
  (c.map (fun lt => rrefMentionIndex lt.var)).dedup.length

/-- All ordered index pairs `(i, j) : Fin a × Fin b`. -/
def mkPairs (a b : Nat) : List (Fin a × Fin b) :=
  (List.finRange a).flatMap fun i => (List.finRange b).map fun j => (i, j)

/-- Membership characterization for `mkPairs`. -/
@[simp] theorem mem_mkPairs {a b : Nat} (p : Fin a × Fin b) : p ∈ mkPairs a b := by
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

/-- Modular Table 4 clause blocks `(A1)–(A21)` of `REF(F, s)` for `s > 0`. -/
def refBlock {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s) (k : Fin 21) :
    CNF (refVarCount n F.length s) :=
  let m := F.length
  let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  match k.val with
  | 0 => (List.finRange s).map fun u =>
      (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩
  | 1 => (List.finRange s).map fun u =>
      (List.finRange (m + 1)).map fun j => ⟨refVarI u j, true⟩
  | 2 => (List.finRange s).map fun u =>
      (List.finRange (s + 1)).map fun v => ⟨refVarL u v, true⟩
  | 3 => (List.finRange s).map fun u =>
      (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩
  | 4 => (List.finRange s).flatMap fun u =>
      (mkPairs (n + 1) (n + 1)).filterMap fun p =>
        if p.1 ≠ p.2 then some [⟨refVarV u p.1, false⟩, ⟨refVarV u p.2, false⟩] else none
  | 5 => (List.finRange s).flatMap fun u =>
      (mkPairs (m + 1) (m + 1)).filterMap fun p =>
        if p.1 ≠ p.2 then some [⟨refVarI u p.1, false⟩, ⟨refVarI u p.2, false⟩] else none
  | 6 => (List.finRange s).flatMap fun u =>
      (mkPairs (s + 1) (s + 1)).filterMap fun p =>
        if p.1 ≠ p.2 then some [⟨refVarL u p.1, false⟩, ⟨refVarL u p.2, false⟩] else none
  | 7 => (List.finRange s).flatMap fun u =>
      (mkPairs (s + 1) (s + 1)).filterMap fun p =>
        if p.1 ≠ p.2 then some [⟨refVarR u p.1, false⟩, ⟨refVarR u p.2, false⟩] else none
  | 8 => (List.finRange s).map fun u =>
      [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩]
  | 9 => (List.finRange s).map fun u =>
      [⟨refVarI u 0, true⟩, ⟨refVarV u 0, true⟩]
  | 10 => (List.finRange s).map fun u =>
      [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩]
  | 11 => (List.finRange s).map fun u =>
      [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
  | 12 => (mkPairs s s).filterMap fun p =>
      if p.1.val ≤ p.2.val then some [⟨refVarL p.1 ⟨p.2.val + 1, by omega⟩, false⟩] else none
  | 13 => (mkPairs s s).filterMap fun p =>
      if p.1.val ≤ p.2.val then some [⟨refVarR p.1 ⟨p.2.val + 1, by omega⟩, false⟩] else none
  | 14 => (mkPairs s s).flatMap fun uv =>
      (List.finRange n).map fun i =>
        [⟨refVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨refVarV uv.1 ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD uv.2 i false, true⟩]
  | 15 => (mkPairs s s).flatMap fun uv =>
      (List.finRange n).map fun i =>
        [⟨refVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨refVarV uv.1 ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD uv.2 i true, true⟩]
  | 16 => (mkPairs s s).flatMap fun uv =>
      (mkPairs n n).flatMap fun ii' =>
        if ii'.1 ≠ ii'.2 then
          [false, true].map fun b =>
            [⟨refVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
              ⟨refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩,
              ⟨refVarD uv.2 ii'.2 b, false⟩, ⟨refVarD uv.1 ii'.2 b, true⟩]
        else []
  | 17 => (mkPairs s s).flatMap fun uv =>
      (mkPairs n n).flatMap fun ii' =>
        if ii'.1 ≠ ii'.2 then
          [false, true].map fun b =>
            [⟨refVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
              ⟨refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩,
              ⟨refVarD uv.2 ii'.2 b, false⟩, ⟨refVarD uv.1 ii'.2 b, true⟩]
        else []
  | 18 => (List.finRange s).flatMap fun u =>
      (List.finRange m).flatMap fun j =>
        (F[j]).map fun lt => [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, ⟨refVarD u lt.var lt.sign, true⟩]
  | 19 => (List.finRange s).flatMap fun u =>
      (List.finRange n).map fun i => [⟨refVarD u i false, false⟩, ⟨refVarD u i true, false⟩]
  | _ => (List.finRange n).flatMap fun i =>
      [false, true].map fun b => [⟨refVarD lastU i b, false⟩]

/-- Exact Atserias–Müller (2020) Table 4 clauses `(A1)–(A21)` of `REF(F, s)`. When `s = 0`,
returns `[[]]` so the boundary case is trivially unsatisfiable. -/
def refCNF {n : Nat} (F : CNF n) (s : Nat) : CNF (refVarCount n F.length s) :=
  if hs : 0 < s then
    (List.finRange 21).flatMap fun k => refBlock F s hs k
  else [[]]

/-- Block membership implies membership in `refCNF F s`. -/
theorem mem_refCNF_of_block {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (k : Fin 21) {c : Clause (refVarCount n F.length s)} (hc : c ∈ refBlock F s hs k) :
    c ∈ refCNF F s := by
  dsimp only [refCNF]
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc⟩

/-- Relativized guard prefix `¬P[u]` for every index `u` mentioned in `c`, preserving the
exact Table 5 clause shapes `(A1)–(A21)`. -/
def relativizeClause {n m s : Nat} (c : Clause (refVarCount n m s)) :
    Clause (rrefVarCount n m s) :=
  (refClauseIndices c).map (fun u => ⟨rrefVarP u, false⟩) ++
    c.map (fun lt => ⟨liftRefVar lt.var, lt.sign⟩)

/-- Exact Atserias–Müller (2020) Table 5 clauses `(A1)–(A24)` of `RREF(F, s)`. -/
def rrefCNF {n : Nat} (F : CNF n) (s : Nat) : CNF (rrefVarCount n F.length s) :=
  if hs : 0 < s then
    let m := F.length
    let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    let base := (refCNF F s).map relativizeClause
    let a22 : CNF (rrefVarCount n m s) := (mkPairs s s).map fun uv =>
      [⟨rrefVarP uv.1, false⟩, ⟨rrefVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, ⟨rrefVarP uv.2, true⟩]
    let a23 : CNF (rrefVarCount n m s) := (mkPairs s s).map fun uv =>
      [⟨rrefVarP uv.1, false⟩, ⟨rrefVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, ⟨rrefVarP uv.2, true⟩]
    let a24 : CNF (rrefVarCount n m s) := [[⟨rrefVarP lastU, true⟩]]
    base ++ a22 ++ a23 ++ a24
  else [[]]

/-! ## Section 2: `DAGResProof` Builder and Lemma 11 (`rref_sat_upper_bound`) -/

/-- Valid incremental general DAG Resolution derivation suffix over `cnf`. -/
structure RefDerivation {N : Nat} (cnf : CNF N) where
  steps : List (DAGResStep N)
  valid : dagStepsValid cnf [] steps = true

private theorem dagStepsValid_snoc {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (steps : List (DAGResStep N)) (st : DAGResStep N),
      dagStepsValid cnf prev steps = true →
      st.isValid cnf (prev ++ steps.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (steps ++ [st]) = true
  | prev, [], st, _, hst => by
      simpa [dagStepsValid, List.append_nil] using hst
  | prev, a :: as, st, hv, hst => by
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨hv.1, dagStepsValid_snoc cnf (prev ++ [a.clause]) as st hv.2 ?_⟩
      simpa [List.append_assoc] using hst

/-- Append an axiom step to a `RefDerivation`, returning `(updated, idx)`. -/
def RefDerivation.emitAxiom {N : Nat} {cnf : CNF N} (d : RefDerivation cnf) (c : Clause N)
    (hc : c ∈ cnf) : RefDerivation cnf × Nat :=
  let idx := d.steps.length
  let st : DAGResStep N := .axiomClause c
  ({ steps := d.steps ++ [st]
     valid := dagStepsValid_snoc cnf [] d.steps st d.valid (by simp [st, DAGResStep.isValid, hc]) },
   idx)

/-- Append a weakening step from `i` to `c` to a `RefDerivation`. -/
def RefDerivation.emitWeaken {N : Nat} {cnf : CNF N} (d : RefDerivation cnf) (i : Nat)
    (hi : i < d.steps.length) (c : Clause N)
    (hsub : ∀ lt ∈ (d.steps[i]'hi).clause, lt ∈ c) : RefDerivation cnf × Nat :=
  let idx := d.steps.length
  let st : DAGResStep N := .weaken i c
  ({ steps := d.steps ++ [st]
     valid := dagStepsValid_snoc cnf [] d.steps st d.valid (by
       simp only [st, DAGResStep.isValid, List.nil_append, List.getElem?_map,
         List.getElem?_eq_getElem hi, Option.map_some]
       exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)) },
   idx)

/-- Append a resolution step on pivot `v` between `iL` and `iR` deriving `c`. -/
def RefDerivation.emitResolve {N : Nat} {cnf : CNF N} (d : RefDerivation cnf) (v : Fin N)
    (iL iR : Nat) (hL : iL < d.steps.length) (hR : iR < d.steps.length) (c : Clause N)
    (hpL : ⟨v, true⟩ ∈ (d.steps[iL]'hL).clause)
    (hpR : ⟨v, false⟩ ∈ (d.steps[iR]'hR).clause)
    (hsL : ∀ lt ∈ (d.steps[iL]'hL).clause, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ (d.steps[iR]'hR).clause, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    RefDerivation cnf × Nat :=
  let idx := d.steps.length
  let st : DAGResStep N := .resolve v iL iR c
  ({ steps := d.steps ++ [st]
     valid := dagStepsValid_snoc cnf [] d.steps st d.valid (by
       simp only [st, DAGResStep.isValid, List.nil_append, List.getElem?_map,
         List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR, Option.map_some,
         Bool.and_eq_true]
       refine ⟨⟨⟨decide_eq_true hpL, decide_eq_true hpR⟩, ?_⟩, ?_⟩
       · exact List.all_eq_true.mpr fun lt hlt => by
           rcases hsL lt hlt with h | h
           · simp [h]
           · simp [h]
       · exact List.all_eq_true.mpr fun lt hlt => by
           rcases hsR lt hlt with h | h
           · simp [h]
           · simp [h]) },
   idx)

/-- Convert a `RefDerivation` whose `idx`-th clause is `[]` into a `DAGResProof`. -/
def RefDerivation.toProof {N : Nat} {cnf : CNF N} (d : RefDerivation cnf) (hne : d.steps ≠ [])
    (hl : (d.steps.getLast hne).clause = []) : DAGResProof cnf :=
  ⟨d.steps, d.valid, hne, hl⟩

/-- Membership characterization for `refClauseIndices c`. -/
theorem refClauseIndices_mem {n m s : Nat} {c : Clause (refVarCount n m s)} {u : Fin s} :
    u ∈ refClauseIndices c ↔ ∃ lt ∈ c, refMentionIndex lt.var = u := by
  simp [refClauseIndices, List.mem_dedup]

private theorem relativize_axiom_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    {c : Clause (refVarCount n F.length s)} (hc : c ∈ refCNF F s) :
    relativizeClause c ∈ rrefCNF F s := by
  simp only [rrefCNF, hs, ↓reduceDIte]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))

private theorem a22_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) :
    [⟨rrefVarP u, false⟩, ⟨rrefVarL u ⟨v.val + 1, by omega⟩, false⟩, ⟨rrefVarP v, true⟩] ∈
      rrefCNF F s := by
  simp only [rrefCNF, hs, ↓reduceDIte]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(u, v), by simp [mkPairs], rfl⟩

private theorem a23_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) :
    [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩, ⟨rrefVarP v, true⟩] ∈
      rrefCNF F s := by
  simp only [rrefCNF, hs, ↓reduceDIte]
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(u, v), by simp [mkPairs], rfl⟩

private theorem a24_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) :
    [⟨rrefVarP ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, true⟩] ∈ rrefCNF F s := by
  simp only [rrefCNF, hs, ↓reduceDIte]
  exact List.mem_append_right _ (by simp)

/-- Helper computing the exact literal `D[u, i, α i]` in `RREF(F, s)`. -/
def trueLineLits {n m s : Nat} (α : Fin n → Bool) (u : Fin s) : List (Lit (rrefVarCount n m s)) :=
  (List.finRange n).map fun i => ⟨rrefVarD u i (α i), true⟩

/-- Clause `True(u) = ¬P[u] ∨ ⋁_i D[u, i, α i]` used in Lemma 11 (`rref_sat_upper_bound`). -/
def trueLineClause {n m s : Nat} (α : Fin n → Bool) (u : Fin s) : Clause (rrefVarCount n m s) :=
  ⟨rrefVarP u, false⟩ :: trueLineLits α u

/-- Index mentioned by `refVarV u i` is `u`. -/
theorem refMentionIndex_refVarV {n m s : Nat} (u : Fin s) (i : Fin (n + 1)) :
    refMentionIndex (refVarV (m := m) u i) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (RRefSym.v (m := m) u i))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

/-- Index mentioned by `refVarI u j` is `u`. -/
theorem refMentionIndex_refVarI {n m s : Nat} (u : Fin s) (j : Fin (m + 1)) :
    refMentionIndex (refVarI (n := n) u j) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (RRefSym.ax (n := n) u j))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

/-- Index mentioned by `refVarL u v` is `u`. -/
theorem refMentionIndex_refVarL {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    refMentionIndex (refVarL (n := n) (m := m) u v) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (.l u v))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

/-- Index mentioned by `refVarR u v` is `u`. -/
theorem refMentionIndex_refVarR {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    refMentionIndex (refVarR (n := n) (m := m) u v) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (.r u v))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

/-- Index mentioned by `refVarD u i b` is `u`. -/
theorem refMentionIndex_refVarD {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) :
    refMentionIndex (refVarD (m := m) u i b) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (RRefSym.d (m := m) u i b))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

private theorem mem_trueLineLits {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n) :
    ⟨rrefVarD (m := m) u i (α i), true⟩ ∈ trueLineLits (m := m) α u :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Clause membership invariant inside a plain list of `DAGResStep`s. -/
def HasStepClause {N : Nat} (d : List (DAGResStep N)) (idx : Nat) (c : Clause N) : Prop :=
  ∃ h : idx < d.length, (d[idx]'h).clause = c

private def pushAxStep {N : Nat} (d : List (DAGResStep N)) (c : Clause N) :
    List (DAGResStep N) × Nat :=
  (d ++ [.axiomClause c], d.length)

private def pushWeakStep {N : Nat} (d : List (DAGResStep N)) (i : Nat) (c : Clause N) :
    List (DAGResStep N) × Nat :=
  (d ++ [.weaken i c], d.length)

private def pushResStep {N : Nat} (d : List (DAGResStep N)) (v : Fin N) (iL iR : Nat)
    (c : Clause N) : List (DAGResStep N) × Nat :=
  (d ++ [.resolve v iL iR c], d.length)

private theorem pushAxStep_spec {N : Nat} {cnf : CNF N} (d : List (DAGResStep N)) (c : Clause N)
    (hd : dagStepsValid cnf [] d = true) (hc : c ∈ cnf) :
    dagStepsValid cnf [] (pushAxStep d c).1 = true ∧
      HasStepClause (pushAxStep d c).1 (pushAxStep d c).2 c ∧
      (pushAxStep d c).1.length = d.length + 1 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (pushAxStep d c).1 j cj := by
  refine ⟨dagStepsValid_snoc cnf [] d (.axiomClause c) hd (by simp [DAGResStep.isValid, hc]),
    ⟨by simp [pushAxStep], by simp [pushAxStep, DAGResStep.clause]⟩,
    by simp [pushAxStep], fun j cj ⟨hj, hcj⟩ => ⟨by simp [pushAxStep]; omega, ?_⟩⟩
  simpa [pushAxStep, List.getElem_append_left hj] using hcj

private theorem pushWeakStep_spec {N : Nat} {cnf : CNF N} (d : List (DAGResStep N)) (i : Nat)
    (ci c : Clause N) (hd : dagStepsValid cnf [] d = true) (hi : HasStepClause d i ci)
    (hsub : ∀ lt ∈ ci, lt ∈ c) :
    dagStepsValid cnf [] (pushWeakStep d i c).1 = true ∧
      HasStepClause (pushWeakStep d i c).1 (pushWeakStep d i c).2 c ∧
      (pushWeakStep d i c).1.length = d.length + 1 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (pushWeakStep d i c).1 j cj := by
  refine ⟨dagStepsValid_snoc cnf [] d (.weaken i c) hd ?_,
    ⟨by simp [pushWeakStep], by simp [pushWeakStep, DAGResStep.clause]⟩,
    by simp [pushWeakStep], fun j cj ⟨hj, hcj⟩ => ⟨by simp [pushWeakStep]; omega, ?_⟩⟩
  · simp only [DAGResStep.isValid, List.nil_append, List.getElem?_map,
      List.getElem?_eq_getElem hi.1, Option.map_some]
    rw [hi.2]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)
  · simpa [pushWeakStep, List.getElem_append_left hj] using hcj

private theorem pushResStep_spec {N : Nat} {cnf : CNF N} (d : List (DAGResStep N)) (v : Fin N)
    (iL iR : Nat) (cL cR c : Clause N) (hd : dagStepsValid cnf [] d = true)
    (hL : HasStepClause d iL cL) (hR : HasStepClause d iR cR)
    (hpL : ⟨v, true⟩ ∈ cL) (hpR : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    dagStepsValid cnf [] (pushResStep d v iL iR c).1 = true ∧
      HasStepClause (pushResStep d v iL iR c).1 (pushResStep d v iL iR c).2 c ∧
      (pushResStep d v iL iR c).1.length = d.length + 1 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (pushResStep d v iL iR c).1 j cj := by
  refine ⟨dagStepsValid_snoc cnf [] d (.resolve v iL iR c) hd ?_,
    ⟨by simp [pushResStep], by simp [pushResStep, DAGResStep.clause]⟩,
    by simp [pushResStep], fun j cj ⟨hj, hcj⟩ => ⟨by simp [pushResStep]; omega, ?_⟩⟩
  · simp only [DAGResStep.isValid, List.nil_append, List.getElem?_map,
      List.getElem?_eq_getElem hL.1, List.getElem?_eq_getElem hR.1, Option.map_some,
      Bool.and_eq_true]
    rw [hL.2, hR.2]
    refine ⟨⟨⟨decide_eq_true hpL, decide_eq_true hpR⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr fun lt hlt => by
        rcases hsL lt hlt with h | h <;> simp [h]
    · exact List.all_eq_true.mpr fun lt hlt => by
        rcases hsR lt hlt with h | h <;> simp [h]
  · simpa [pushResStep, List.getElem_append_left hj] using hcj

private def addRelAxSteps {n m s : Nat} (c : Clause (refVarCount n m s))
    (c' : Clause (rrefVarCount n m s)) (d : List (DAGResStep (rrefVarCount n m s))) :
    List (DAGResStep (rrefVarCount n m s)) × Nat :=
  let r1 := pushAxStep d (relativizeClause c)
  pushWeakStep r1.1 r1.2 c'

private theorem addRelAxSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (c : Clause (refVarCount n F.length s)) (c' : Clause (rrefVarCount n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hc : c ∈ refCNF F s)
    (hP : ∀ u ∈ refClauseIndices c, ⟨rrefVarP u, false⟩ ∈ c')
    (hL : ∀ lt ∈ c, ⟨liftRefVar lt.var, lt.sign⟩ ∈ c') :
    dagStepsValid (rrefCNF F s) [] (addRelAxSteps c c' d).1 = true ∧
      HasStepClause (addRelAxSteps c c' d).1 (addRelAxSteps c c' d).2 c' ∧
      (addRelAxSteps c c' d).1.length = d.length + 2 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (addRelAxSteps c c' d).1 j cj := by
  dsimp only [addRelAxSteps]
  have hr1 := pushAxStep_spec d (relativizeClause c) hd (relativize_axiom_mem hs hc)
  have hsub : ∀ lt ∈ relativizeClause c, lt ∈ c' := by
    intro lt hlt
    rcases List.mem_append.mp hlt with hp | hl
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      exact hP u hu
    · obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hl
      exact hL lt0 hlt0
  have hr2 := pushWeakStep_spec (pushAxStep d (relativizeClause c)).1
    (pushAxStep d (relativizeClause c)).2 (relativizeClause c) c' hr1.1 hr1.2.1 hsub
  refine ⟨hr2.1, hr2.2.1, by have h1 := hr1.2.2.1; have h2 := hr2.2.2.1; clear * - h1 h2; omega,
    fun j cj hj => hr2.2.2.2 j cj (hr1.2.2.2 j cj hj)⟩

private def cutPrefixSteps {N : Nat} {α : Type*}
    (baseC : Clause N) (varFn : α → Fin N) (partnerIdx : α → Nat) :
    List α → List (DAGResStep N) → Nat → List (DAGResStep N) × Nat
  | [], d, curIdx => (d, curIdx)
  | x :: xs, d, curIdx =>
      let tgt := xs.map (fun y => ⟨varFn y, true⟩) ++ baseC
      let step := pushResStep d (varFn x) curIdx (partnerIdx x) tgt
      cutPrefixSteps baseC varFn partnerIdx xs step.1 step.2

private theorem cutPrefixSteps_spec {N : Nat} {cnf : CNF N} {α : Type*}
    (baseC : Clause N) (varFn : α → Fin N) (partnerIdx : α → Nat) (partnerC : α → Clause N) :
    ∀ (xs : List α) (d : List (DAGResStep N)) (curIdx : Nat),
      dagStepsValid cnf [] d = true →
      HasStepClause d curIdx (xs.map (fun x => ⟨varFn x, true⟩) ++ baseC) →
      (∀ x ∈ xs, HasStepClause d (partnerIdx x) (partnerC x)) →
      (∀ x ∈ xs, ⟨varFn x, false⟩ ∈ partnerC x) →
      (∀ x ∈ xs, ∀ lt ∈ partnerC x, lt = ⟨varFn x, false⟩ ∨ lt ∈ baseC) →
      dagStepsValid cnf [] (cutPrefixSteps baseC varFn partnerIdx xs d curIdx).1 = true ∧
        HasStepClause (cutPrefixSteps baseC varFn partnerIdx xs d curIdx).1
          (cutPrefixSteps baseC varFn partnerIdx xs d curIdx).2 baseC ∧
        (cutPrefixSteps baseC varFn partnerIdx xs d curIdx).1.length ≤ d.length + xs.length ∧
        ∀ j cj, HasStepClause d j cj →
          HasStepClause (cutPrefixSteps baseC varFn partnerIdx xs d curIdx).1 j cj
  | [], d, curIdx, hd, hCur, _, _, _ => by
      dsimp only [cutPrefixSteps]
      exact ⟨hd, hCur, by simp, fun _ _ h => h⟩
  | x :: xs, d, curIdx, hd, hCur, hP, hNeg, hExt => by
      dsimp only [cutPrefixSteps]
      let tgt := xs.map (fun y => ⟨varFn y, true⟩) ++ baseC
      have hStep := pushResStep_spec d (varFn x) curIdx (partnerIdx x)
        ((x :: xs).map (fun y => ⟨varFn y, true⟩) ++ baseC) (partnerC x) tgt
        hd hCur (hP x List.mem_cons_self) (by simp) (hNeg x List.mem_cons_self)
        (fun lt hlt => by
          simp only [List.map_cons, List.cons_append, List.mem_cons] at hlt
          rcases hlt with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr htl)
        (fun lt hlt => by
          rcases hExt x List.mem_cons_self lt hlt with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_right _ h))
      have hRec := cutPrefixSteps_spec baseC varFn partnerIdx partnerC xs
        (pushResStep d (varFn x) curIdx (partnerIdx x) tgt).1
        (pushResStep d (varFn x) curIdx (partnerIdx x) tgt).2
        hStep.1 hStep.2.1
        (fun y hy => hStep.2.2.2 _ _ (hP y (List.mem_cons_of_mem _ hy)))
        (fun y hy => hNeg y (List.mem_cons_of_mem _ hy))
        (fun y hy => hExt y (List.mem_cons_of_mem _ hy))
      refine ⟨hRec.1, hRec.2.1, ?_, fun j cj hj => hRec.2.2.2 j cj (hStep.2.2.2 j cj hj)⟩
      let step := pushResStep d (varFn x) curIdx (partnerIdx x) tgt
      have hs1 : step.1.length = d.length + 1 := hStep.2.2.1
      have hs2 : (cutPrefixSteps baseC varFn partnerIdx xs step.1 step.2).1.length ≤
          step.1.length + xs.length := hRec.2.2.1
      change (cutPrefixSteps baseC varFn partnerIdx xs step.1 step.2).1.length ≤
        d.length + (x :: xs).length
      simp only [List.length_cons]
      omega

private theorem a1_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (n + 1)).map fun i => ⟨refVarV (m := F.length) u i, true⟩) ∈ refCNF F s :=
  mem_refCNF_of_block hs 0 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a2_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (F.length + 1)).map fun j => ⟨refVarI u j, true⟩) ∈ refCNF F s :=
  mem_refCNF_of_block hs 1 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a3_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (s + 1)).map fun v => ⟨refVarL (n := n) (m := F.length) u v, true⟩) ∈
      refCNF F s :=
  mem_refCNF_of_block hs 2 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a4_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (s + 1)).map fun v => ⟨refVarR (n := n) (m := F.length) u v, true⟩) ∈
      refCNF F s :=
  mem_refCNF_of_block hs 3 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a9_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarV (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 8 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a11_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarL (n := n) (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 10 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a12_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarR (n := n) (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 11 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a13_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) {u v : Fin s}
    (hle : u.val ≤ v.val) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 12 (List.mem_filterMap.mpr ⟨(u, v), by simp [mkPairs], by simp [hle]⟩)

private theorem a14_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) {u v : Fin s}
    (hle : u.val ≤ v.val) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 13 (List.mem_filterMap.mpr ⟨(u, v), by simp [mkPairs], by simp [hle]⟩)

private theorem a15_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) (i : Fin n) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i false, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 14
    (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs], List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a16_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) (i : Fin n) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i true, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 15
    (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs], List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a17_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s)
    {i i' : Fin n} (hne : i ≠ i') (b : Bool) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i' b, false⟩,
      ⟨refVarD (m := F.length) u i' b, true⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 16 (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs],
    List.mem_flatMap.mpr ⟨(i, i'), by simp [mkPairs], ?_⟩⟩)
  dsimp only; split_ifs; cases b <;> simp

private theorem a18_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s)
    {i i' : Fin n} (hne : i ≠ i') (b : Bool) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i' b, false⟩,
      ⟨refVarD (m := F.length) u i' b, true⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 17 (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs],
    List.mem_flatMap.mpr ⟨(i, i'), by simp [mkPairs], ?_⟩⟩)
  dsimp only; split_ifs; cases b <;> simp

private theorem a19_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s)
    (j : Fin F.length) {lt : Lit n} (hlt : lt ∈ F[j]) :
    [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 18 (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map_of_mem hlt⟩⟩)

private theorem a20_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) (i : Fin n) :
    [⟨refVarD (m := F.length) u i false, false⟩,
      ⟨refVarD (m := F.length) u i true, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 19 (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a21_mem {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (i : Fin n) (b : Bool) :
    [⟨refVarD (m := F.length) ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i b, false⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 20 (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  cases b <;> simp

private def findSatLit {n : Nat} (α : Fin n → Bool) : Clause n → Option (Lit n)
  | [] => none
  | lt :: lts => if lt.eval α then some lt else findSatLit α lts

private theorem findSatLit_eq_some {n : Nat} (α : Fin n → Bool) :
    ∀ (c : Clause n) (lt : Lit n), findSatLit α c = some lt → lt ∈ c ∧ lt.eval α = true
  | [], _, h => by simp [findSatLit] at h
  | x :: xs, lt, h => by
      dsimp only [findSatLit] at h
      by_cases hx : x.eval α = true
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨List.mem_cons_self, hx⟩
      · have hx' : x.eval α = false := Bool.eq_false_iff.mpr hx
        simp only [hx', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, he⟩ := findSatLit_eq_some α xs lt h
        exact ⟨List.mem_cons_of_mem _ hm, he⟩

private theorem findSatLit_isSome_of_eval {n : Nat} (α : Fin n → Bool) :
    ∀ (c : Clause n), c.eval α = true → ∃ lt, findSatLit α c = some lt
  | [], hc => by simp [PigeonholeTreeResolution.Clause.eval] at hc
  | x :: xs, hc => by
      dsimp only [findSatLit]
      by_cases hx : x.eval α = true
      · simp [hx]
      · have hx' : x.eval α = false := Bool.eq_false_iff.mpr hx
        simp only [PigeonholeTreeResolution.Clause.eval, List.any_cons, hx', Bool.false_or] at hc
        simp only [hx', Bool.false_eq_true, ↓reduceIte]
        exact findSatLit_isSome_of_eval α xs hc

private def emitAllA0Steps {n : Nat} (F : CNF n) (s : Nat) (α : Fin n → Bool) (u : Fin s) :
    List (Fin F.length) → List (DAGResStep (rrefVarCount n F.length s)) →
      List (DAGResStep (rrefVarCount n F.length s)) × (Fin F.length → Nat)
  | [], d => (d, fun _ => 0)
  | j :: js, d =>
      let axC : Clause (refVarCount n F.length s) :=
        match findSatLit α F[j] with
        | some wit =>
            [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩,
              ⟨refVarD (m := F.length) u wit.var wit.sign, true⟩]
        | none => []
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
      let step := addRelAxSteps axC tgtC d
      let recRes := emitAllA0Steps F s α u js step.1
      (recRes.1, fun j' => if j' = j then step.2 else recRes.2 j')

private theorem emitAllA0Steps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (u : Fin s) :
    ∀ (js : List (Fin F.length)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      dagStepsValid (rrefCNF F s) [] d = true →
      dagStepsValid (rrefCNF F s) [] (emitAllA0Steps F s α u js d).1 = true ∧
        (∀ j ∈ js, HasStepClause (emitAllA0Steps F s α u js d).1
          ((emitAllA0Steps F s α u js d).2 j)
          ([⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++
            trueLineLits α u)) ∧
        (emitAllA0Steps F s α u js d).1.length ≤ d.length + 2 * js.length ∧
        ∀ k ck, HasStepClause d k ck →
          HasStepClause (emitAllA0Steps F s α u js d).1 k ck
  | [], d, hd => by
      dsimp only [emitAllA0Steps]
      exact ⟨hd, fun _ hj => by simp at hj, by simp, fun _ _ h => h⟩
  | j :: js, d, hd => by
      have hce : (F[j]).eval α = true :=
        (List.all_eq_true.mp hsat) (F[j]) (List.getElem_mem j.isLt)
      obtain ⟨wit, hfind⟩ := findSatLit_isSome_of_eval α F[j] hce
      obtain ⟨hwit1, hwit2⟩ := findSatLit_eq_some α F[j] wit hfind
      have hpol : wit.sign = α wit.var := by
        cases hw : wit.sign <;> cases ha : α wit.var <;> simp_all [PigeonholeTreeResolution.Lit.eval]
      dsimp only [emitAllA0Steps]
      rw [hfind]
      let axC : Clause (refVarCount n F.length s) :=
        [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩,
          ⟨refVarD (m := F.length) u wit.var wit.sign, true⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
      have hStep := addRelAxSteps_spec hs d axC tgtC hd (a19_mem hs u j hwit1)
        (fun w hw => by
          rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl
          · rw [refMentionIndex_refVarI]; simp [tgtC]
          · rw [refMentionIndex_refVarD]; simp [tgtC])
        (fun lt hlt => by
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl
          · simp [tgtC, rrefVarI]
          · rw [hpol]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_trueLineLits α u wit.var)))
      let st := addRelAxSteps axC tgtC d
      have hRec := emitAllA0Steps_spec hs α hsat u js st.1 hStep.1
      refine ⟨hRec.1, fun j' hj' => ?_, ?_, fun k ck hk => hRec.2.2.2 k ck (hStep.2.2.2 k ck hk)⟩
      · by_cases heq : j' = j
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2 _ _ hStep.2.1
        · simp only [heq, ↓reduceIte]
          exact hRec.2.1 j' (List.mem_of_ne_of_mem heq (by simpa using hj'))
      · have hs1 : st.1.length = d.length + 2 := hStep.2.2.1
        have hs2 : (emitAllA0Steps F s α u js st.1).1.length ≤ st.1.length + 2 * js.length := hRec.2.2.1
        change (emitAllA0Steps F s α u js st.1).1.length ≤ d.length + 2 * (j :: js).length
        simp only [List.length_cons]
        omega

private def emitA14SeqSteps {n m s : Nat} (u : Fin s) :
    List (Fin s) → List (DAGResStep (rrefVarCount n m s)) →
      List (DAGResStep (rrefVarCount n m s)) × (Fin s → Nat)
  | [], d => (d, fun _ => 0)
  | v :: vs, d =>
      let axC : Clause (refVarCount n m s) :=
        [⟨refVarR (n := n) (m := m) u ⟨v.val + 1, by omega⟩, false⟩]
      let tgtC : Clause (rrefVarCount n m s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]
      let step := addRelAxSteps axC tgtC d
      let recRes := emitA14SeqSteps u vs step.1
      (recRes.1, fun v' => if v' = v then step.2 else recRes.2 v')

private theorem emitA14SeqSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ∀ (vs : List (Fin s)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      (∀ v ∈ vs, u.val ≤ v.val) →
      dagStepsValid (rrefCNF F s) [] d = true →
      dagStepsValid (rrefCNF F s) [] (emitA14SeqSteps u vs d).1 = true ∧
        (∀ v ∈ vs, HasStepClause (emitA14SeqSteps u vs d).1 ((emitA14SeqSteps u vs d).2 v)
          [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]) ∧
        (emitA14SeqSteps u vs d).1.length ≤ d.length + 2 * vs.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitA14SeqSteps u vs d).1 k ck
  | [], d, _, hd => by
      dsimp only [emitA14SeqSteps]
      exact ⟨hd, fun _ hv => by simp at hv, by simp, fun _ _ h => h⟩
  | v :: vs, d, hle, hd => by
      dsimp only [emitA14SeqSteps]
      let axC : Clause (refVarCount n F.length s) :=
        [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]
      have hStep := addRelAxSteps_spec hs d axC tgtC hd (a14_mem hs (hle v List.mem_cons_self))
        (fun w hw => by
          rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          subst hlt; rw [refMentionIndex_refVarR]; simp [tgtC])
        (fun lt hlt => by
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          subst hlt; simp [tgtC, rrefVarR])
      let st := addRelAxSteps axC tgtC d
      have hRec := emitA14SeqSteps_spec hs u vs st.1
        (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hStep.1
      refine ⟨hRec.1, fun v' hv' => ?_, ?_, fun k ck hk => hRec.2.2.2 k ck (hStep.2.2.2 k ck hk)⟩
      · by_cases heq : v' = v
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2 _ _ hStep.2.1
        · simp only [heq, ↓reduceIte]
          exact hRec.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv'))
      · have hs1 : st.1.length = d.length + 2 := hStep.2.2.1
        have hs2 : (emitA14SeqSteps u vs st.1).1.length ≤ st.1.length + 2 * vs.length := hRec.2.2.1
        change (emitA14SeqSteps u vs st.1).1.length ≤ d.length + 2 * (v :: vs).length
        simp only [List.length_cons]; omega

private def finishFromI0Steps {n m s : Nat} (α : Fin n → Bool) (u : Fin s)
    (a0Idx : Fin m → Nat) (i0Idx : Nat) (d : List (DAGResStep (rrefVarCount n m s))) :
    List (DAGResStep (rrefVarCount n m s)) × Nat :=
  let a2C : Clause (refVarCount n m s) :=
    (List.finRange (m + 1)).map fun j => ⟨refVarI u j, true⟩
  let a2Tgt : Clause (rrefVarCount n m s) :=
    ⟨rrefVarI u 0, true⟩ ::
      ((List.finRange m).map (fun j : Fin m => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩)) ++
      [⟨rrefVarP u, false⟩]
  let sa2 := addRelAxSteps a2C a2Tgt d
  let baseAfterI0 : Clause (rrefVarCount n m s) :=
    (List.finRange m).map (fun j : Fin m => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩) ++
      trueLineClause α u
  let cut0 := pushResStep sa2.1 (rrefVarI u 0) sa2.2 i0Idx baseAfterI0
  cutPrefixSteps (trueLineClause α u)
    (fun j : Fin m => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx
    (List.finRange m) cut0.1 cut0.2

private theorem finishFromI0Steps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (a0Idx : Fin F.length → Nat) (i0Idx : Nat)
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (ha0 : ∀ j, HasStepClause d (a0Idx j)
      ([⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u))
    (hi0 : HasStepClause d i0Idx
      ([⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u)) :
    dagStepsValid (rrefCNF F s) [] (finishFromI0Steps α u a0Idx i0Idx d).1 = true ∧
      HasStepClause (finishFromI0Steps α u a0Idx i0Idx d).1
        (finishFromI0Steps α u a0Idx i0Idx d).2 (trueLineClause α u) ∧
      (finishFromI0Steps α u a0Idx i0Idx d).1.length ≤ d.length + F.length + 4 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (finishFromI0Steps α u a0Idx i0Idx d).1 k ck := by
  dsimp only [finishFromI0Steps]
  let a2C : Clause (refVarCount n F.length s) :=
    (List.finRange (F.length + 1)).map fun j => ⟨refVarI u j, true⟩
  let a2Tgt : Clause (rrefVarCount n F.length s) :=
    ⟨rrefVarI u 0, true⟩ ::
      ((List.finRange F.length).map
        (fun j : Fin F.length => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩)) ++
      [⟨rrefVarP u, false⟩]
  have hsa2 := addRelAxSteps_spec hs d a2C a2Tgt hd (a2_mem hs u)
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      dsimp only [a2C] at hlt
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
      rw [refMentionIndex_refVarI]; simp [a2Tgt])
    (fun lt hlt => by
      dsimp only [a2C] at hlt
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [a2Tgt, rrefVarI]
      · simp only [a2Tgt, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange]
        left; right; exact ⟨j', trivial, rfl⟩)
  let sa2 := addRelAxSteps a2C a2Tgt d
  let baseAfterI0 : Clause (rrefVarCount n F.length s) :=
    (List.finRange F.length).map
      (fun j : Fin F.length => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩) ++
      trueLineClause α u
  have hcut0 := pushResStep_spec sa2.1 (rrefVarI u 0) sa2.2 i0Idx a2Tgt
    ([⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u) baseAfterI0
    hsa2.1 hsa2.2.1 (hsa2.2.2.2 _ _ hi0) (by simp [a2Tgt]) (by simp)
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inl rfl
      · rcases List.mem_append.mp htl with hl | hr
        · exact Or.inr (List.mem_append_left _ hl)
        · simp only [List.mem_singleton] at hr; subst hr
          exact Or.inr (List.mem_append_right _ (by simp [trueLineClause])))
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (List.mem_append_right _ (by simp [trueLineClause]))
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ htl')))
  let cut0 := pushResStep sa2.1 (rrefVarI u 0) sa2.2 i0Idx baseAfterI0
  let a0C : Fin F.length → Clause (rrefVarCount n F.length s) := fun j =>
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  have hcutSeq := cutPrefixSteps_spec (trueLineClause α u)
    (fun j : Fin F.length => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx a0C
    (List.finRange F.length) cut0.1 cut0.2 hcut0.1 hcut0.2.1
    (fun j _ => hcut0.2.2.2 _ _ (hsa2.2.2.2 _ _ (ha0 j)))
    (fun j _ => by simp [a0C])
    (fun j _ lt hlt => by
      dsimp only [a0C] at hlt
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [trueLineClause])
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ htl'))
  refine ⟨hcutSeq.1, hcutSeq.2.1, ?_, fun k ck hk => hcutSeq.2.2.2 k ck (hcut0.2.2.2 k ck (hsa2.2.2.2 k ck hk))⟩
  have h1 : sa2.1.length = d.length + 2 := hsa2.2.2.1
  have h2 : cut0.1.length = sa2.1.length + 1 := hcut0.2.2.1
  have h3 : (cutPrefixSteps (trueLineClause α u)
      (fun j : Fin F.length => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx
      (List.finRange F.length) cut0.1 cut0.2).1.length ≤ cut0.1.length + F.length := by
    simpa only [List.length_finRange] using hcutSeq.2.2.1
  change (cutPrefixSteps (trueLineClause α u)
    (fun j : Fin F.length => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx
    (List.finRange F.length) cut0.1 cut0.2).1.length ≤ d.length + F.length + 4
  omega

private def deriveTrueLineZeroSteps {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s)
    (α : Fin n → Bool) (d : List (DAGResStep (rrefVarCount n F.length s))) :
    List (DAGResStep (rrefVarCount n F.length s)) × Nat :=
  let u : Fin s := ⟨0, hs⟩
  let a0res := emitAllA0Steps F s α u (List.finRange F.length) d
  let a14res := emitA14SeqSteps u (List.finRange s) a0res.1
  let a4C : Clause (refVarCount n F.length s) :=
    (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩
  let r0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarR u 0, true⟩]
  let a4Tgt : Clause (rrefVarCount n F.length s) :=
    (List.finRange s).map (fun v : Fin s => ⟨rrefVarR u ⟨v.val + 1, by omega⟩, true⟩) ++ r0Base
  let sa4 := addRelAxSteps a4C a4Tgt a14res.1
  let cutR := cutPrefixSteps r0Base
    (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩) a14res.2 (List.finRange s) sa4.1 sa4.2
  let a12C : Clause (refVarCount n F.length s) :=
    [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
  let a12Tgt : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
  let sa12 := addRelAxSteps a12C a12Tgt cutR.1
  let i0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
  let cutI0 := pushResStep sa12.1 (rrefVarR u 0) cutR.2 sa12.2 i0Base
  finishFromI0Steps α u a0res.2 cutI0.2 cutI0.1

private theorem deriveTrueLineZeroSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) :
    dagStepsValid (rrefCNF F s) [] (deriveTrueLineZeroSteps F s hs α d).1 = true ∧
      HasStepClause (deriveTrueLineZeroSteps F s hs α d).1
        (deriveTrueLineZeroSteps F s hs α d).2 (trueLineClause α ⟨0, hs⟩) ∧
      (deriveTrueLineZeroSteps F s hs α d).1.length ≤ d.length + 3 * s + 3 * F.length + 12 ∧
      ∀ k ck, HasStepClause d k ck →
        HasStepClause (deriveTrueLineZeroSteps F s hs α d).1 k ck := by
  dsimp only [deriveTrueLineZeroSteps]
  let u : Fin s := ⟨0, hs⟩
  let a0res := emitAllA0Steps F s α u (List.finRange F.length) d
  have ha0 := emitAllA0Steps_spec hs α hsat u (List.finRange F.length) d hd
  let a14res := emitA14SeqSteps u (List.finRange s) a0res.1
  have ha14 := emitA14SeqSteps_spec hs u (List.finRange s) a0res.1
    (fun v _ => Nat.zero_le v.val) ha0.1
  let a4C : Clause (refVarCount n F.length s) :=
    (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩
  let r0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarR u 0, true⟩]
  let a4Tgt : Clause (rrefVarCount n F.length s) :=
    (List.finRange s).map (fun v : Fin s => ⟨rrefVarR u ⟨v.val + 1, by omega⟩, true⟩) ++ r0Base
  have hsa4 := addRelAxSteps_spec hs a14res.1 a4C a4Tgt ha14.1 (a4_mem hs u)
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      dsimp only [a4C] at hlt
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      rw [refMentionIndex_refVarR]; simp [a4Tgt, r0Base])
    (fun lt hlt => by
      dsimp only [a4C] at hlt
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · simp [a4Tgt, r0Base, rrefVarR]
      · simp only [a4Tgt, List.mem_append, List.mem_map, List.mem_finRange]
        left; exact ⟨v', trivial, rfl⟩)
  let sa4 := addRelAxSteps a4C a4Tgt a14res.1
  have hcutR := cutPrefixSteps_spec r0Base (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩)
    a14res.2 (fun v => [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩])
    (List.finRange s) sa4.1 sa4.2 hsa4.1 hsa4.2.1
    (fun v _ => hsa4.2.2.2 _ _ (ha14.2.1 v (List.mem_finRange v)))
    (fun _ _ => by simp)
    (fun _ _ lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [r0Base])
      · simp only [List.mem_singleton] at htl; exact Or.inl htl)
  let cutR := cutPrefixSteps r0Base
    (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩) a14res.2 (List.finRange s) sa4.1 sa4.2
  let a12C : Clause (refVarCount n F.length s) :=
    [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
  let a12Tgt : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
  have hsa12 := addRelAxSteps_spec hs cutR.1 a12C a12Tgt hcutR.1 (a12_mem hs u)
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      simp only [a12C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl <;>
        [rw [refMentionIndex_refVarI]; rw [refMentionIndex_refVarR]] <;> simp [a12Tgt])
    (fun lt hlt => by
      simp only [a12C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl <;> simp [a12Tgt, rrefVarI, rrefVarR])
  let sa12 := addRelAxSteps a12C a12Tgt cutR.1
  let i0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
  have hcutI0 := pushResStep_spec sa12.1 (rrefVarR u 0) cutR.2 sa12.2 r0Base a12Tgt i0Base
    hsa12.1 (hsa12.2.2.2 _ _ hcutR.2.1) hsa12.2.1 (by simp [r0Base]) (by simp [a12Tgt])
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [i0Base])
      · simp only [List.mem_singleton] at htl; exact Or.inl htl)
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [i0Base])
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inr (by simp [i0Base])
        · simp only [List.mem_singleton] at htl'; exact Or.inl htl')
  let cutI0 := pushResStep sa12.1 (rrefVarR u 0) cutR.2 sa12.2 i0Base
  have hfin := finishFromI0Steps_spec hs α u cutI0.1 a0res.2 cutI0.2 hcutI0.1
    (fun j => hcutI0.2.2.2 _ _ (hsa12.2.2.2 _ _ (hcutR.2.2.2 _ _
      (hsa4.2.2.2 _ _ (ha14.2.2.2 _ _ (ha0.2.1 j (List.mem_finRange j)))))))
    hcutI0.2.1
  refine ⟨hfin.1, hfin.2.1, ?_, fun k ck hk => hfin.2.2.2 k ck (hcutI0.2.2.2 k ck
    (hsa12.2.2.2 k ck (hcutR.2.2.2 k ck (hsa4.2.2.2 k ck (ha14.2.2.2 k ck (ha0.2.2.2 k ck hk))))))⟩
  have h1 : a0res.1.length ≤ d.length + 2 * F.length := by
    simpa only [List.length_finRange] using ha0.2.2.1
  have h2 : a14res.1.length ≤ a0res.1.length + 2 * s := by
    simpa only [List.length_finRange] using ha14.2.2.1
  have h3 : sa4.1.length = a14res.1.length + 2 := hsa4.2.2.1
  have h4 : cutR.1.length ≤ sa4.1.length + s := by
    simpa only [List.length_finRange] using hcutR.2.2.1
  have h5 : sa12.1.length = cutR.1.length + 2 := hsa12.2.2.1
  have h6 : cutI0.1.length = sa12.1.length + 1 := hcutI0.2.2.1
  have h7 : (finishFromI0Steps α u a0res.2 cutI0.2 cutI0.1).1.length ≤
      cutI0.1.length + F.length + 4 := hfin.2.2.1
  change (finishFromI0Steps α u a0res.2 cutI0.2 cutI0.1).1.length ≤
    d.length + 3 * s + 3 * F.length + 12
  omega

private def a1BranchClause {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n) :
    Clause (rrefVarCount n m s) :=
  [⟨rrefVarP u, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
    ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u

private def buildTransferSteps {n m s : Nat} (α : Fin n → Bool) (u v : Fin s) (i : Fin n) :
    List (Fin n) → List (DAGResStep (rrefVarCount n m s)) →
      List (DAGResStep (rrefVarCount n m s)) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i' :: is, d =>
      let eVar : Fin (rrefVarCount n m s) :=
        if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
      let eRefVar : Fin (refVarCount n m s) :=
        if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
      let axT : Clause (refVarCount n m s) :=
        [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD v i' (α i'), false⟩, ⟨refVarD u i' (α i'), true⟩]
      let tgtT : Clause (rrefVarCount n m s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩]
      let stT := addRelAxSteps axT tgtT d
      let recT := buildTransferSteps α u v i is stT.1
      (recT.1, fun x => if x = i' then stT.2 else recT.2 x)

private theorem buildTransferSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u v : Fin s) (i : Fin n) :
    ∀ (is : List (Fin n)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      (∀ i' ∈ is, i' ≠ i) →
      dagStepsValid (rrefCNF F s) [] d = true →
      dagStepsValid (rrefCNF F s) [] (buildTransferSteps α u v i is d).1 = true ∧
        (∀ i' ∈ is, HasStepClause (buildTransferSteps α u v i is d).1
          ((buildTransferSteps α u v i is d).2 i')
          ([⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩,
            ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩,
              false⟩,
            ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
            ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩])) ∧
        (buildTransferSteps α u v i is d).1.length ≤ d.length + 2 * is.length ∧
        ∀ k ck, HasStepClause d k ck →
          HasStepClause (buildTransferSteps α u v i is d).1 k ck
  | [], d, _, hd => by
      dsimp only [buildTransferSteps]
      exact ⟨hd, fun _ hi => by simp at hi, by simp, fun _ _ h => h⟩
  | i' :: is, d, hne, hd => by
      dsimp only [buildTransferSteps]
      have hne' : i ≠ i' := Ne.symm (hne i' List.mem_cons_self)
      let eVar : Fin (rrefVarCount n F.length s) :=
        if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
      let eRefVar : Fin (refVarCount n F.length s) :=
        if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
      have heRef : liftRefVar eRefVar = eVar := by
        cases hα : α i <;> simp [eRefVar, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
      let axT : Clause (refVarCount n F.length s) :=
        [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD v i' (α i'), false⟩, ⟨refVarD u i' (α i'), true⟩]
      have haxT : axT ∈ refCNF F s := by
        cases hα : α i
        · simpa [axT, eRefVar, hα] using a18_mem hs u v hne' (α i')
        · simpa [axT, eRefVar, hα] using a17_mem hs u v hne' (α i')
      let tgtT : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩]
      have hstT := addRelAxSteps_spec hs d axT tgtT hd haxT
        (fun w hw => by
          rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
          simp only [axT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl
          · have hm : refMentionIndex eRefVar = u := by
              cases hα : α i <;> simp only [eRefVar, hα, Bool.false_eq_true, ↓reduceIte]
              · exact refMentionIndex_refVarR u _
              · exact refMentionIndex_refVarL u _
            rw [hm]; simp [tgtT]
          · rw [refMentionIndex_refVarV]; simp [tgtT]
          · rw [refMentionIndex_refVarD]; simp [tgtT]
          · rw [refMentionIndex_refVarD]; simp [tgtT])
        (fun lt hlt => by
          simp only [axT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl <;> simp [tgtT, heRef, rrefVarV, rrefVarD])
      let stT := addRelAxSteps axT tgtT d
      have hRec := buildTransferSteps_spec hs α u v i is stT.1
        (fun y hy => hne y (List.mem_cons_of_mem _ hy)) hstT.1
      refine ⟨hRec.1, fun x hx => ?_, ?_, fun k ck hk => hRec.2.2.2 k ck (hstT.2.2.2 k ck hk)⟩
      · by_cases heq : x = i'
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2 _ _ hstT.2.1
        · simp only [heq, ↓reduceIte]
          exact hRec.2.1 x (List.mem_of_ne_of_mem heq (by simpa using hx))
      · have hs1 : stT.1.length = d.length + 2 := hstT.2.2.1
        have hs2 : (buildTransferSteps α u v i is stT.1).1.length ≤ stT.1.length + 2 * is.length :=
          hRec.2.2.1
        change (buildTransferSteps α u v i is stT.1).1.length ≤ d.length + 2 * (i' :: is).length
        simp only [List.length_cons]; omega

private def deriveEdgeStepSteps {n m s : Nat} (α : Fin n → Bool) (u v : Fin s) (i : Fin n)
    (vIdx : Nat) (d : List (DAGResStep (rrefVarCount n m s))) :
    List (DAGResStep (rrefVarCount n m s)) × Nat :=
  let eVar : Fin (rrefVarCount n m s) :=
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let eRefVar : Fin (refVarCount n m s) :=
    if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
  let axMain : Clause (refVarCount n m s) :=
    [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD v i (!(α i)), true⟩]
  let mainC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (!(α i)), true⟩]
  let sm := addRelAxSteps axMain mainC d
  let ax20 : Clause (refVarCount n m s) :=
    [⟨refVarD v i false, false⟩, ⟨refVarD v i true, false⟩]
  let a20C : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP v, false⟩, ⟨rrefVarD v i (!(α i)), false⟩, ⟨rrefVarD v i (α i), false⟩]
  let sa20 := addRelAxSteps ax20 a20C sm.1
  let flipC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (α i), false⟩]
  let cutFlip := pushResStep sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 flipC
  let restI := (List.finRange n).filter (· != i)
  let basePre : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩]
  let postTrue : Clause (rrefVarCount n m s) :=
    restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ basePre
  let cutTrue := pushResStep cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2 postTrue
  let baseAfterTransfer : Clause (rrefVarCount n m s) := basePre ++ trueLineLits α u
  let trs := buildTransferSteps α u v i restI cutTrue.1
  let cutPreW := pushWeakStep trs.1 cutTrue.2
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
  let cutTr := cutPrefixSteps baseAfterTransfer (fun i' => rrefVarD v i' (α i'))
    trs.2 restI cutPreW.1 cutPreW.2
  let axEdge : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarP v, true⟩]
  let sEdge := pushAxStep cutTr.1 axEdge
  let finalC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++
      trueLineLits α u
  pushResStep sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 finalC

private theorem deriveEdgeStepSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u v : Fin s) (i : Fin n) (vIdx : Nat)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hv : HasStepClause d vIdx (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveEdgeStepSteps α u v i vIdx d).1 = true ∧
      HasStepClause (deriveEdgeStepSteps α u v i vIdx d).1
        (deriveEdgeStepSteps α u v i vIdx d).2
        ([⟨rrefVarP u, false⟩,
          ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩,
            false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u) ∧
      (deriveEdgeStepSteps α u v i vIdx d).1.length ≤ d.length + 3 * n + 10 ∧
      ∀ k ck, HasStepClause d k ck →
        HasStepClause (deriveEdgeStepSteps α u v i vIdx d).1 k ck := by
  classical
  dsimp only [deriveEdgeStepSteps]
  let eVar : Fin (rrefVarCount n F.length s) :=
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let eRefVar : Fin (refVarCount n F.length s) :=
    if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
  have heRef : liftRefVar eRefVar = eVar := by
    cases hα : α i <;> simp [eRefVar, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
  let axMain : Clause (refVarCount n F.length s) :=
    [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD v i (!(α i)), true⟩]
  have haxMain : axMain ∈ refCNF F s := by
    cases hα : α i
    · simpa [axMain, eRefVar, hα] using a16_mem hs u v i
    · simpa [axMain, eRefVar, hα] using a15_mem hs u v i
  let mainC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (!(α i)), true⟩]
  have hsm := addRelAxSteps_spec hs d axMain mainC hd haxMain
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      simp only [axMain, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · have hm : refMentionIndex eRefVar = u := by
          cases hα : α i <;> simp only [eRefVar, hα, Bool.false_eq_true, ↓reduceIte]
          · exact refMentionIndex_refVarR u _
          · exact refMentionIndex_refVarL u _
        rw [hm]; simp [mainC]
      · rw [refMentionIndex_refVarV]; simp [mainC]
      · rw [refMentionIndex_refVarD]; simp [mainC])
    (fun lt hlt => by
      simp only [axMain, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · simp [mainC, heRef]
      · simp [mainC, rrefVarV]
      · simp [mainC, rrefVarD])
  let sm := addRelAxSteps axMain mainC d
  let ax20 : Clause (refVarCount n F.length s) :=
    [⟨refVarD v i false, false⟩, ⟨refVarD v i true, false⟩]
  let a20C : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP v, false⟩, ⟨rrefVarD v i (!(α i)), false⟩, ⟨rrefVarD v i (α i), false⟩]
  have hsa20 := addRelAxSteps_spec hs sm.1 ax20 a20C hsm.1 (a20_mem hs v i)
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      simp only [ax20, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl <;> rw [refMentionIndex_refVarD] <;> simp [a20C])
    (fun lt hlt => by
      simp only [ax20, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl <;> cases hα : α i <;> simp [a20C, hα, rrefVarD])
  let sa20 := addRelAxSteps ax20 a20C sm.1
  let flipC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (α i), false⟩]
  have hcutFlip := pushResStep_spec sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 mainC a20C flipC
    hsa20.1 (hsa20.2.2.2 _ _ hsm.2.1) hsa20.2.1 (by simp [mainC]) (by simp [a20C])
    (fun lt hlt => by
      simp only [mainC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl <;> simp [flipC])
    (fun lt hlt => by
      simp only [a20C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> simp [flipC])
  let cutFlip := pushResStep sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 flipC
  let restI := (List.finRange n).filter (· != i)
  let basePre : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩]
  let postTrue : Clause (rrefVarCount n F.length s) :=
    restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ basePre
  have hcutTrue := pushResStep_spec cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2
    (trueLineClause α v) flipC postTrue
    hcutFlip.1 (hcutFlip.2.2.2 _ _ (hsa20.2.2.2 _ _ (hsm.2.2.2 _ _ hv))) hcutFlip.2.1
    (List.mem_cons_of_mem _ (mem_trueLineLits α v i)) (by simp [flipC])
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (List.mem_append_right _ (by simp [basePre]))
      · obtain ⟨i', _, rfl⟩ := List.mem_map.mp htl
        by_cases heq : i' = i
        · subst heq; exact Or.inl rfl
        · refine Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i', ?_, rfl⟩))
          simp [restI, heq])
    (fun lt hlt => by
      simp only [flipC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (List.mem_append_right _ (by simp [basePre])))
  let cutTrue := pushResStep cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2 postTrue
  let baseAfterTransfer : Clause (rrefVarCount n F.length s) := basePre ++ trueLineLits α u
  have htrs := buildTransferSteps_spec hs α u v i restI cutTrue.1 (fun i' hi' => by
    simp only [restI, List.mem_filter, bne_iff_ne] at hi'; exact hi'.2) hcutTrue.1
  let trs := buildTransferSteps α u v i restI cutTrue.1
  have hPreW := pushWeakStep_spec trs.1 cutTrue.2 postTrue
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
    htrs.1 (htrs.2.2.2 _ _ hcutTrue.2.1)
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_append_left _ hr))
  let cutPreW := pushWeakStep trs.1 cutTrue.2
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
  have hcutTr := cutPrefixSteps_spec baseAfterTransfer (fun i' => rrefVarD v i' (α i'))
    trs.2
    (fun i' => [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩])
    restI cutPreW.1 cutPreW.2 hPreW.1 hPreW.2.1
    (fun i' hi' => hPreW.2.2.2 _ _ (htrs.2.1 i' hi'))
    (fun _ _ => by simp)
    (fun i' _ lt hlt => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (mem_trueLineLits α u i')))
  let cutTr := cutPrefixSteps baseAfterTransfer (fun i' => rrefVarD v i' (α i'))
    trs.2 restI cutPreW.1 cutPreW.2
  let axEdge : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarP v, true⟩]
  have haxEdge : axEdge ∈ rrefCNF F s := by
    cases hα : α i
    · simpa [axEdge, eVar, hα] using a23_mem hs u v
    · simpa [axEdge, eVar, hα] using a22_mem hs u v
  have hsEdge := pushAxStep_spec cutTr.1 axEdge hcutTr.1 haxEdge
  let sEdge := pushAxStep cutTr.1 axEdge
  let finalC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++
      trueLineLits α u
  have hcutP := pushResStep_spec sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 axEdge baseAfterTransfer finalC
    hsEdge.1 hsEdge.2.1 (hsEdge.2.2.2 _ _ hcutTr.2.1)
    (by simp [axEdge]) (by simp [baseAfterTransfer, basePre])
    (fun lt hlt => by
      simp only [axEdge, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [finalC]))
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [basePre, List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (by simp [finalC])
      · exact Or.inr (List.mem_append_right _ hr))
  have hrestI_len : restI.length ≤ n :=
    le_trans (List.length_filter_le _ _) List.length_finRange.le
  refine ⟨hcutP.1, hcutP.2.1, ?_, fun k ck hk => hcutP.2.2.2 k ck (hsEdge.2.2.2 k ck
    (hcutTr.2.2.2 k ck (hPreW.2.2.2 k ck (htrs.2.2.2 k ck (hcutTrue.2.2.2 k ck
      (hcutFlip.2.2.2 k ck (hsa20.2.2.2 k ck (hsm.2.2.2 k ck hk))))))))⟩
  have h1 : sm.1.length = d.length + 2 := hsm.2.2.1
  have h2 : sa20.1.length = sm.1.length + 2 := hsa20.2.2.1
  have h3 : cutFlip.1.length = sa20.1.length + 1 := hcutFlip.2.2.1
  have h4 : cutTrue.1.length = cutFlip.1.length + 1 := hcutTrue.2.2.1
  have h5 : trs.1.length ≤ cutTrue.1.length + 2 * restI.length := htrs.2.2.1
  have h6 : cutPreW.1.length = trs.1.length + 1 := hPreW.2.2.1
  have h7 : cutTr.1.length ≤ cutPreW.1.length + restI.length := hcutTr.2.2.1
  have h8 : sEdge.1.length = cutTr.1.length + 1 := hsEdge.2.2.1
  have h9 : (pushResStep sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 finalC).1.length =
      sEdge.1.length + 1 := hcutP.2.2.1
  change (pushResStep sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 finalC).1.length ≤
    d.length + 3 * n + 10
  omega

private def emitEdgePartnersSteps {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n)
    (prevIdx : Fin s → Nat) :
    List (Fin s) → List (DAGResStep (rrefVarCount n m s)) →
      List (DAGResStep (rrefVarCount n m s)) × (Fin s → Nat)
  | [], d => (d, fun _ => 0)
  | v :: vs, d =>
      let recP := emitEdgePartnersSteps α u i prevIdx vs d
      if v.val < u.val then
        let stE := deriveEdgeStepSteps α u v i (prevIdx v) recP.1
        (stE.1, fun v' => if v' = v then stE.2 else recP.2 v')
      else
        let eVar : Fin (rrefVarCount n m s) :=
          if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
        let eRef : Fin (refVarCount n m s) :=
          if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
        let stO := addRelAxSteps [⟨eRef, false⟩] [⟨rrefVarP u, false⟩, ⟨eVar, false⟩] recP.1
        (stO.1, fun v' => if v' = v then stO.2 else recP.2 v')

private theorem emitEdgePartnersSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (i : Fin n) (prevIdx : Fin s → Nat) :
    ∀ (vs : List (Fin s)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      dagStepsValid (rrefCNF F s) [] d = true →
      (∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) →
      dagStepsValid (rrefCNF F s) [] (emitEdgePartnersSteps α u i prevIdx vs d).1 = true ∧
        (∀ v ∈ vs, HasStepClause (emitEdgePartnersSteps α u i prevIdx vs d).1
          ((emitEdgePartnersSteps α u i prevIdx vs d).2 v)
          ([⟨rrefVarP u, false⟩,
            ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩,
              false⟩] ++
            (if v.val < u.val then [⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
             else []))) ∧
        (emitEdgePartnersSteps α u i prevIdx vs d).1.length ≤
          d.length + vs.length * (3 * n + 10) ∧
        ∀ k ck, HasStepClause d k ck →
          HasStepClause (emitEdgePartnersSteps α u i prevIdx vs d).1 k ck
  | [], d, hd, _ => by
      dsimp only [emitEdgePartnersSteps]
      exact ⟨hd, fun _ hv => by simp at hv, by simp, fun _ _ h => h⟩
  | v :: vs, d, hd, hprev => by
      dsimp only [emitEdgePartnersSteps]
      have hRec := emitEdgePartnersSteps_spec hs α u i prevIdx vs d hd hprev
      let recP := emitEdgePartnersSteps α u i prevIdx vs d
      by_cases hlt : v.val < u.val
      · simp only [hlt, ↓reduceIte]
        have hstE := deriveEdgeStepSteps_spec hs α u v i (prevIdx v) recP.1 hRec.1
          (hRec.2.2.2 _ _ (hprev v hlt))
        refine ⟨hstE.1, fun v' hv' => ?_, ?_, fun k ck hk => hstE.2.2.2 k ck (hRec.2.2.2 k ck hk)⟩
        · by_cases heq : v' = v
          · subst heq; simp only [↓reduceIte, hlt]
            simpa [List.append_assoc] using hstE.2.1
          · simp only [heq, ↓reduceIte]
            exact hstE.2.2.2 _ _ (hRec.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv')))
        · have h1 : recP.1.length ≤ d.length + vs.length * (3 * n + 10) := hRec.2.2.1
          have h2 : (deriveEdgeStepSteps α u v i (prevIdx v) recP.1).1.length ≤
              recP.1.length + 3 * n + 10 := hstE.2.2.1
          change (deriveEdgeStepSteps α u v i (prevIdx v) recP.1).1.length ≤
            d.length + (v :: vs).length * (3 * n + 10)
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      · simp only [hlt, ↓reduceIte]
        have hle : u.val ≤ v.val := Nat.le_of_not_lt hlt
        let eVar : Fin (rrefVarCount n F.length s) :=
          if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
        let eRef : Fin (refVarCount n F.length s) :=
          if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
        have heRef : liftRefVar eRef = eVar := by
          cases hα : α i <;> simp [eRef, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
        let axC : Clause (refVarCount n F.length s) := [⟨eRef, false⟩]
        have hax : axC ∈ refCNF F s := by
          cases hα : α i
          · simpa [axC, eRef, hα] using a14_mem hs hle
          · simpa [axC, eRef, hα] using a13_mem hs hle
        let tgtC : Clause (rrefVarCount n F.length s) :=
          [⟨rrefVarP u, false⟩, ⟨eVar, false⟩]
        have hstO := addRelAxSteps_spec hs recP.1 axC tgtC hRec.1 hax
          (fun w hw => by
            rcases refClauseIndices_mem.mp hw with ⟨lt, hlt', rfl⟩
            simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt'
            subst hlt'
            have hm : refMentionIndex eRef = u := by
              cases hα : α i <;> simp only [eRef, hα, Bool.false_eq_true, ↓reduceIte]
              · exact refMentionIndex_refVarR u _
              · exact refMentionIndex_refVarL u _
            rw [hm]; simp [tgtC])
          (fun lt hlt' => by
            simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt'
            subst hlt'; simp [tgtC, heRef])
        refine ⟨hstO.1, fun v' hv' => ?_, ?_, fun k ck hk => hstO.2.2.2 k ck (hRec.2.2.2 k ck hk)⟩
        · by_cases heq : v' = v
          · subst heq; simp only [↓reduceIte, hlt, List.append_nil]; exact hstO.2.1
          · simp only [heq, ↓reduceIte]
            exact hstO.2.2.2 _ _ (hRec.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv')))
        · have h1 : recP.1.length ≤ d.length + vs.length * (3 * n + 10) := hRec.2.2.1
          have h2 : (addRelAxSteps axC tgtC recP.1).1.length = recP.1.length + 2 := hstO.2.2.1
          change (addRelAxSteps axC tgtC recP.1).1.length ≤
            d.length + (v :: vs).length * (3 * n + 10)
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega

private def deriveA1BranchSteps {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n)
    (prevIdx : Fin s → Nat) (d : List (DAGResStep (rrefVarCount n m s))) :
    List (DAGResStep (rrefVarCount n m s)) × Nat :=
  let ep := emitEdgePartnersSteps α u i prevIdx (List.finRange s) d
  let edgeVar : Fin s → Fin (rrefVarCount n m s) := fun v =>
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let edge0 : Fin (rrefVarCount n m s) :=
    if α i then rrefVarL u 0 else rrefVarR u 0
  let edgeAx : Clause (refVarCount n m s) :=
    (List.finRange (s + 1)).map fun v =>
      ⟨if α i then refVarL u v else refVarR u v, true⟩
  let midBase : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨edge0, true⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++
      trueLineLits α u
  let axTgt : Clause (rrefVarCount n m s) :=
    (List.finRange s).map (fun v => ⟨edgeVar v, true⟩) ++ midBase
  let sEdge := addRelAxSteps edgeAx axTgt ep.1
  let cutE := cutPrefixSteps midBase edgeVar ep.2 (List.finRange s) sEdge.1 sEdge.2
  pushWeakStep cutE.1 cutE.2 (a1BranchClause α u i)

private theorem deriveA1BranchSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (i : Fin n) (prevIdx : Fin s → Nat)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hprev : ∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveA1BranchSteps α u i prevIdx d).1 = true ∧
      HasStepClause (deriveA1BranchSteps α u i prevIdx d).1
        (deriveA1BranchSteps α u i prevIdx d).2 (a1BranchClause α u i) ∧
      (deriveA1BranchSteps α u i prevIdx d).1.length ≤ d.length + s * (3 * n + 11) + 4 ∧
      ∀ k ck, HasStepClause d k ck →
        HasStepClause (deriveA1BranchSteps α u i prevIdx d).1 k ck := by
  classical
  dsimp only [deriveA1BranchSteps]
  have hep := emitEdgePartnersSteps_spec hs α u i prevIdx (List.finRange s) d hd hprev
  let ep := emitEdgePartnersSteps α u i prevIdx (List.finRange s) d
  let edgeVar : Fin s → Fin (rrefVarCount n F.length s) := fun v =>
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let edge0 : Fin (rrefVarCount n F.length s) :=
    if α i then rrefVarL u 0 else rrefVarR u 0
  let edgeAx : Clause (refVarCount n F.length s) :=
    (List.finRange (s + 1)).map fun v =>
      ⟨if α i then refVarL u v else refVarR u v, true⟩
  have hax : edgeAx ∈ refCNF F s := by
    cases hα : α i
    · simpa [edgeAx, hα] using a4_mem hs u
    · simpa [edgeAx, hα] using a3_mem hs u
  let midBase : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨edge0, true⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++
      trueLineLits α u
  let axTgt : Clause (rrefVarCount n F.length s) :=
    (List.finRange s).map (fun v => ⟨edgeVar v, true⟩) ++ midBase
  have hsEdge := addRelAxSteps_spec hs ep.1 edgeAx axTgt hep.1 hax
    (fun w hw => by
      rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
      dsimp only [edgeAx] at hlt
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      have hm : refMentionIndex (if α i then refVarL (n := n) (m := F.length) u v
          else refVarR (n := n) (m := F.length) u v) = u := by
        cases α i
        · exact refMentionIndex_refVarR u v
        · exact refMentionIndex_refVarL u v
      rw [hm]; simp [axTgt, midBase])
    (fun lt hlt => by
      dsimp only [edgeAx] at hlt
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · cases hα : α i <;> simp [axTgt, midBase, edge0, liftRefVar, hα, rrefVarL, rrefVarR]
      · simp only [axTgt, List.mem_append, List.mem_map, List.mem_finRange]
        left; refine ⟨v', trivial, ?_⟩
        have hv_eq : (⟨v'.val + 1, by omega⟩ : Fin (s + 1)) = v'.succ := Fin.ext rfl
        cases hα : α i <;> simp [edgeVar, liftRefVar, hα, rrefVarL, rrefVarR, hv_eq])
  let sEdge := addRelAxSteps edgeAx axTgt ep.1
  let epC : Fin s → Clause (rrefVarCount n F.length s) := fun v =>
    [⟨rrefVarP u, false⟩, ⟨edgeVar v, false⟩] ++
      (if v.val < u.val then [⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
       else [])
  have hcutE := cutPrefixSteps_spec midBase edgeVar ep.2 epC
    (List.finRange s) sEdge.1 sEdge.2 hsEdge.1 hsEdge.2.1
    (fun v _ => hsEdge.2.2.2 _ _ (hep.2.1 v (List.mem_finRange v)))
    (fun v _ => by simp [epC])
    (fun v _ lt hlt => by
      dsimp only [epC] at hlt
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [midBase])
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inl rfl
        · split_ifs at htl' with hvu
          · rcases List.mem_cons.mp htl' with rfl | htl''
            · exact Or.inr (by simp [midBase])
            · exact Or.inr (List.mem_append_right _ htl'')
          · cases htl')
  let cutE := cutPrefixSteps midBase edgeVar ep.2 (List.finRange s) sEdge.1 sEdge.2
  have hfinW := pushWeakStep_spec cutE.1 cutE.2 midBase (a1BranchClause α u i) hcutE.1 hcutE.2.1
    (fun lt hlt => by
      simp only [midBase, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with (rfl | rfl | rfl) | hr
      · simp [a1BranchClause]
      · cases hα : α i <;> simp [edge0, hα, a1BranchClause]
      · simp [a1BranchClause]
      · exact List.mem_append_right _ hr)
  refine ⟨hfinW.1, hfinW.2.1, ?_, fun k ck hk => hfinW.2.2.2 k ck
    (hcutE.2.2.2 k ck (hsEdge.2.2.2 k ck (hep.2.2.2 k ck hk)))⟩
  have h1 : ep.1.length ≤ d.length + s * (3 * n + 10) := by
    simpa only [List.length_finRange] using hep.2.2.1
  have h2 : sEdge.1.length = ep.1.length + 2 := hsEdge.2.2.1
  have h3 : cutE.1.length ≤ sEdge.1.length + s := by
    simpa only [List.length_finRange] using hcutE.2.2.1
  have h4 : (pushWeakStep cutE.1 cutE.2 (a1BranchClause α u i)).1.length =
      cutE.1.length + 1 := hfinW.2.2.1
  have hdist : s * (3 * n + 10) + s = s * (3 * n + 11) := by
    rw [← Nat.mul_add_one s (3 * n + 10)]
  change (pushWeakStep cutE.1 cutE.2 (a1BranchClause α u i)).1.length ≤
    d.length + s * (3 * n + 11) + 4
  omega

private def emitAllA1Steps {n m s : Nat} (α : Fin n → Bool) (u : Fin s)
    (prevIdx : Fin s → Nat) :
    List (Fin n) → List (DAGResStep (rrefVarCount n m s)) →
      List (DAGResStep (rrefVarCount n m s)) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i :: is, d =>
      let b1 := deriveA1BranchSteps α u i prevIdx d
      let recB := emitAllA1Steps α u prevIdx is b1.1
      (recB.1, fun i' => if i' = i then b1.2 else recB.2 i')

private theorem emitAllA1Steps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (prevIdx : Fin s → Nat) :
    ∀ (is : List (Fin n)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      dagStepsValid (rrefCNF F s) [] d = true →
      (∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) →
      dagStepsValid (rrefCNF F s) [] (emitAllA1Steps α u prevIdx is d).1 = true ∧
        (∀ i ∈ is, HasStepClause (emitAllA1Steps α u prevIdx is d).1
          ((emitAllA1Steps α u prevIdx is d).2 i) (a1BranchClause α u i)) ∧
        (emitAllA1Steps α u prevIdx is d).1.length ≤ d.length + is.length * (s * (3 * n + 11) + 4) ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitAllA1Steps α u prevIdx is d).1 k ck
  | [], d, hd, _ => by
      dsimp only [emitAllA1Steps]
      exact ⟨hd, fun _ hi => by simp at hi, by simp, fun _ _ h => h⟩
  | i :: is, d, hd, hprev => by
      dsimp only [emitAllA1Steps]
      have hb1 := deriveA1BranchSteps_spec hs α u i prevIdx d hd hprev
      let b1 := deriveA1BranchSteps α u i prevIdx d
      have hRec := emitAllA1Steps_spec hs α u prevIdx is b1.1
        hb1.1 (fun v hv => hb1.2.2.2 _ _ (hprev v hv))
      refine ⟨hRec.1, fun i' hi' => ?_, ?_, fun k ck hk => hRec.2.2.2 k ck (hb1.2.2.2 k ck hk)⟩
      · by_cases heq : i' = i
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2 _ _ hb1.2.1
        · simp only [heq, ↓reduceIte]
          exact hRec.2.1 i' (List.mem_of_ne_of_mem heq (by simpa using hi'))
      · have h1 : b1.1.length ≤ d.length + s * (3 * n + 11) + 4 := hb1.2.2.1
        have h2 : (emitAllA1Steps α u prevIdx is b1.1).1.length ≤
            b1.1.length + is.length * (s * (3 * n + 11) + 4) := hRec.2.2.1
        change (emitAllA1Steps α u prevIdx is b1.1).1.length ≤
          d.length + (i :: is).length * (s * (3 * n + 11) + 4)
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

private def deriveTrueLineSteps {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (prevIdx : Fin s → Nat)
    (d : List (DAGResStep (rrefVarCount n F.length s))) :
    List (DAGResStep (rrefVarCount n F.length s)) × Nat :=
  if u.val = 0 then
    deriveTrueLineZeroSteps F s hs α d
  else
    let a0res := emitAllA0Steps F s α u (List.finRange F.length) d
    let a1res := emitAllA1Steps α u prevIdx (List.finRange n) a0res.1
    let a1C : Clause (refVarCount n F.length s) :=
      (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩
    let v0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarV u 0, true⟩, ⟨rrefVarL u 0, true⟩,
        ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let a1Tgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i : Fin n => ⟨rrefVarV u ⟨i.val + 1, by omega⟩, true⟩) ++ v0Base
    let sa1 := addRelAxSteps a1C a1Tgt a1res.1
    let cutV := cutPrefixSteps v0Base (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩)
      a1res.2 (List.finRange n) sa1.1 sa1.2
    let ax9 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩]
    let c9 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarV u 0, false⟩]
    let sa9 := addRelAxSteps ax9 c9 cutV.1
    let l0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, true⟩,
        ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let cut9 := pushResStep sa9.1 (rrefVarV u 0) cutV.2 sa9.2 l0Base
    let ax11 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩]
    let c11 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, false⟩]
    let sa11 := addRelAxSteps ax11 c11 cut9.1
    let r0Base2 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let cut11 := pushResStep sa11.1 (rrefVarL u 0) cut9.2 sa11.2 r0Base2
    let ax12 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
    let c12 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
    let sa12 := addRelAxSteps ax12 c12 cut11.1
    let i0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
    let cut12 := pushResStep sa12.1 (rrefVarR u 0) cut11.2 sa12.2 i0Base
    finishFromI0Steps α u a0res.2 cut12.2 cut12.1

private theorem deriveTrueLineSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true)
    (u : Fin s) (prevIdx : Fin s → Nat)
    (d : List (DAGResStep (rrefVarCount n F.length s)))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hprev : ∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveTrueLineSteps F s hs α u prevIdx d).1 = true ∧
      HasStepClause (deriveTrueLineSteps F s hs α u prevIdx d).1
        (deriveTrueLineSteps F s hs α u prevIdx d).2 (trueLineClause α u) ∧
      (deriveTrueLineSteps F s hs α u prevIdx d).1.length ≤
        d.length + n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20 ∧
      ∀ k ck, HasStepClause d k ck →
        HasStepClause (deriveTrueLineSteps F s hs α u prevIdx d).1 k ck := by
  by_cases hu : u.val = 0
  · have hu_eq : u = ⟨0, hs⟩ := Fin.ext hu
    have hz := deriveTrueLineZeroSteps_spec hs α hsat d hd
    dsimp only [deriveTrueLineSteps]
    simp only [hu, ↓reduceIte]
    refine ⟨hz.1, by simpa [← hu_eq] using hz.2.1, by have hzl := hz.2.2.1; omega, hz.2.2.2⟩
  · dsimp only [deriveTrueLineSteps]
    simp only [hu, ↓reduceIte]
    have ha0 := emitAllA0Steps_spec hs α hsat u (List.finRange F.length) d hd
    let a0res := emitAllA0Steps F s α u (List.finRange F.length) d
    have ha1 := emitAllA1Steps_spec hs α u prevIdx (List.finRange n) a0res.1 ha0.1
      (fun v hv => ha0.2.2.2 _ _ (hprev v hv))
    let a1res := emitAllA1Steps α u prevIdx (List.finRange n) a0res.1
    let a1C : Clause (refVarCount n F.length s) :=
      (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩
    let v0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarV u 0, true⟩, ⟨rrefVarL u 0, true⟩,
        ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let a1Tgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i : Fin n => ⟨rrefVarV u ⟨i.val + 1, by omega⟩, true⟩) ++ v0Base
    have hsa1 := addRelAxSteps_spec hs a1res.1 a1C a1Tgt ha1.1 (a1_mem hs u)
      (fun w hw => by
        rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
        dsimp only [a1C] at hlt
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
        rw [refMentionIndex_refVarV]; simp [a1Tgt, v0Base])
      (fun lt hlt => by
        dsimp only [a1C] at hlt
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp [a1Tgt, v0Base, rrefVarV]
        · simp only [a1Tgt, List.mem_append, List.mem_map, List.mem_finRange]
          left; exact ⟨i', trivial, rfl⟩)
    let sa1 := addRelAxSteps a1C a1Tgt a1res.1
    have hcutV := cutPrefixSteps_spec v0Base (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩)
      a1res.2 (a1BranchClause α u)
      (List.finRange n) sa1.1 sa1.2 hsa1.1 hsa1.2.1
      (fun i _ => hsa1.2.2.2 _ _ (ha1.2.1 i (List.mem_finRange i)))
      (fun _ _ => by simp [a1BranchClause])
      (fun _ _ lt hlt => by
        simp only [a1BranchClause, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with (rfl | rfl | rfl | rfl) | hr
        · exact Or.inr (by simp [v0Base])
        · exact Or.inl rfl
        · exact Or.inr (by simp [v0Base])
        · exact Or.inr (by simp [v0Base])
        · exact Or.inr (List.mem_append_right _ hr))
    let cutV := cutPrefixSteps v0Base (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩)
      a1res.2 (List.finRange n) sa1.1 sa1.2
    let ax9 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩]
    let c9 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarV u 0, false⟩]
    have hsa9 := addRelAxSteps_spec hs cutV.1 ax9 c9 hcutV.1 (a9_mem hs u)
      (fun w hw => by
        rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
        simp only [ax9, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;>
          [rw [refMentionIndex_refVarI]; rw [refMentionIndex_refVarV]] <;> simp [c9])
      (fun lt hlt => by
        simp only [ax9, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;> simp [c9, rrefVarI, rrefVarV])
    let sa9 := addRelAxSteps ax9 c9 cutV.1
    let l0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, true⟩,
        ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    have hcut9 := pushResStep_spec sa9.1 (rrefVarV u 0) cutV.2 sa9.2 v0Base c9 l0Base
      hsa9.1 (hsa9.2.2.2 _ _ hcutV.2.1) hsa9.2.1 (by simp [v0Base]) (by simp [c9])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact Or.inr (by simp [l0Base])
          · exact Or.inl rfl
          · exact Or.inr (by simp [l0Base])
          · exact Or.inr (by simp [l0Base])
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c9, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact Or.inr (by simp [l0Base])
        · exact Or.inr (by simp [l0Base])
        · exact Or.inl rfl)
    let cut9 := pushResStep sa9.1 (rrefVarV u 0) cutV.2 sa9.2 l0Base
    let ax11 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩]
    let c11 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, false⟩]
    have hsa11 := addRelAxSteps_spec hs cut9.1 ax11 c11 hcut9.1 (a11_mem hs u)
      (fun w hw => by
        rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
        simp only [ax11, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;>
          [rw [refMentionIndex_refVarI]; rw [refMentionIndex_refVarL]] <;> simp [c11])
      (fun lt hlt => by
        simp only [ax11, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;> simp [c11, rrefVarI, rrefVarL])
    let sa11 := addRelAxSteps ax11 c11 cut9.1
    let r0Base2 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    have hcut11 := pushResStep_spec sa11.1 (rrefVarL u 0) cut9.2 sa11.2 l0Base c11 r0Base2
      hsa11.1 (hsa11.2.2.2 _ _ hcut9.2.1) hsa11.2.1 (by simp [l0Base]) (by simp [c11])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact Or.inr (by simp [r0Base2])
          · exact Or.inr (by simp [r0Base2])
          · exact Or.inl rfl
          · exact Or.inr (by simp [r0Base2])
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c11, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact Or.inr (by simp [r0Base2])
        · exact Or.inr (by simp [r0Base2])
        · exact Or.inl rfl)
    let cut11 := pushResStep sa11.1 (rrefVarL u 0) cut9.2 sa11.2 r0Base2
    let ax12 : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
    let c12 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
    have hsa12 := addRelAxSteps_spec hs cut11.1 ax12 c12 hcut11.1 (a12_mem hs u)
      (fun w hw => by
        rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
        simp only [ax12, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;>
          [rw [refMentionIndex_refVarI]; rw [refMentionIndex_refVarR]] <;> simp [c12])
      (fun lt hlt => by
        simp only [ax12, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl <;> simp [c12, rrefVarI, rrefVarR])
    let sa12 := addRelAxSteps ax12 c12 cut11.1
    let i0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
    have hcut12 := pushResStep_spec sa12.1 (rrefVarR u 0) cut11.2 sa12.2 r0Base2 c12 i0Base
      hsa12.1 (hsa12.2.2.2 _ _ hcut11.2.1) hsa12.2.1 (by simp [r0Base2]) (by simp [c12])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact Or.inr (by simp [i0Base])
          · exact Or.inr (by simp [i0Base])
          · exact Or.inl rfl
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c12, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact Or.inr (by simp [i0Base])
        · exact Or.inr (by simp [i0Base])
        · exact Or.inl rfl)
    let cut12 := pushResStep sa12.1 (rrefVarR u 0) cut11.2 sa12.2 i0Base
    have hfin := finishFromI0Steps_spec hs α u cut12.1 a0res.2 cut12.2 hcut12.1
      (fun j => hcut12.2.2.2 _ _ (hsa12.2.2.2 _ _ (hcut11.2.2.2 _ _ (hsa11.2.2.2 _ _
        (hcut9.2.2.2 _ _ (hsa9.2.2.2 _ _ (hcutV.2.2.2 _ _ (hsa1.2.2.2 _ _
          (ha1.2.2.2 _ _ (ha0.2.1 j (List.mem_finRange j)))))))))))
      hcut12.2.1
    refine ⟨hfin.1, hfin.2.1, ?_, fun k ck hk => hfin.2.2.2 k ck (hcut12.2.2.2 k ck (hsa12.2.2.2 k ck
      (hcut11.2.2.2 k ck (hsa11.2.2.2 k ck (hcut9.2.2.2 k ck (hsa9.2.2.2 k ck (hcutV.2.2.2 k ck
        (hsa1.2.2.2 k ck (ha1.2.2.2 k ck (ha0.2.2.2 k ck hk))))))))))⟩
    have h1 : a0res.1.length ≤ d.length + 2 * F.length := by
      simpa only [List.length_finRange] using ha0.2.2.1
    have h2 : a1res.1.length ≤ a0res.1.length + n * (s * (3 * n + 11) + 4) := by
      simpa only [List.length_finRange] using ha1.2.2.1
    have h3 : sa1.1.length = a1res.1.length + 2 := hsa1.2.2.1
    have h4 : cutV.1.length ≤ sa1.1.length + n := by
      simpa only [List.length_finRange] using hcutV.2.2.1
    have h5 : sa9.1.length = cutV.1.length + 2 := hsa9.2.2.1
    have h6 : cut9.1.length = sa9.1.length + 1 := hcut9.2.2.1
    have h7 : sa11.1.length = cut9.1.length + 2 := hsa11.2.2.1
    have h8 : cut11.1.length = sa11.1.length + 1 := hcut11.2.2.1
    have h9 : sa12.1.length = cut11.1.length + 2 := hsa12.2.2.1
    have h10 : cut12.1.length = sa12.1.length + 1 := hcut12.2.2.1
    have h11 : (finishFromI0Steps α u a0res.2 cut12.2 cut12.1).1.length ≤
        cut12.1.length + F.length + 4 := hfin.2.2.1
    change (finishFromI0Steps α u a0res.2 cut12.2 cut12.1).1.length ≤
      d.length + n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20
    omega

private def deriveUpToSteps {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s)
    (α : Fin n → Bool) :
    Nat → List (DAGResStep (rrefVarCount n F.length s)) × (Fin s → Nat)
  | 0 => ([], fun _ => 0)
  | k + 1 =>
      let prev := deriveUpToSteps F s hs α k
      if hks : k < s then
        let u : Fin s := ⟨k, hks⟩
        let step := deriveTrueLineSteps F s hs α u prev.2 prev.1
        (step.1, fun v => if v = u then step.2 else prev.2 v)
      else prev

private theorem deriveUpToSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true) :
    ∀ k : Nat,
      dagStepsValid (rrefCNF F s) [] (deriveUpToSteps F s hs α k).1 = true ∧
        (∀ v : Fin s, v.val < k →
          HasStepClause (deriveUpToSteps F s hs α k).1
            ((deriveUpToSteps F s hs α k).2 v) (trueLineClause α v)) ∧
        (deriveUpToSteps F s hs α k).1.length ≤
          k * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20)
  | 0 => by
      dsimp only [deriveUpToSteps]
      exact ⟨rfl, fun _ hv => absurd hv (Nat.not_lt_zero _), by simp⟩
  | k + 1 => by
      dsimp only [deriveUpToSteps]
      have hPrev := deriveUpToSteps_spec hs α hsat k
      let prev := deriveUpToSteps F s hs α k
      by_cases hks : k < s
      · simp only [hks, ↓reduceDIte]
        let u : Fin s := ⟨k, hks⟩
        have hStep := deriveTrueLineSteps_spec hs α hsat u prev.2 prev.1
          hPrev.1 (fun v hv => hPrev.2.1 v hv)
        refine ⟨hStep.1, fun v hv => ?_, ?_⟩
        · by_cases hvu : v = u
          · subst hvu; simp only [u, ↓reduceIte]; exact hStep.2.1
          · have hne_u : v ≠ ⟨k, hks⟩ := hvu
            simp only [hne_u, ↓reduceIte]
            have hv_lt : v.val < k := by
              have hne : v.val ≠ k := fun he => hvu (Fin.ext he)
              omega
            exact hStep.2.2.2 _ _ (hPrev.2.1 v hv_lt)
        · have h1 : prev.1.length ≤
              k * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) := hPrev.2.2
          have h2 : (deriveTrueLineSteps F s hs α u prev.2 prev.1).1.length ≤
              prev.1.length + n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20 :=
            hStep.2.2.1
          change (deriveTrueLineSteps F s hs α u prev.2 prev.1).1.length ≤
            (k + 1) * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20)
          rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [hks, ↓reduceDIte]
        refine ⟨hPrev.1, fun v hv => hPrev.2.1 v (by omega),
          le_trans hPrev.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩

private def emitA21SeqSteps {n m s : Nat} (hs : 0 < s) (α : Fin n → Bool) :
    List (Fin n) → List (DAGResStep (rrefVarCount n m s)) →
      List (DAGResStep (rrefVarCount n m s)) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i :: is, d =>
      let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      let axC : Clause (refVarCount n m s) := [⟨refVarD lastU i (α i), false⟩]
      let tgtC : Clause (rrefVarCount n m s) :=
        [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩]
      let step := addRelAxSteps axC tgtC d
      let recRes := emitA21SeqSteps hs α is step.1
      (recRes.1, fun i' => if i' = i then step.2 else recRes.2 i')

private theorem emitA21SeqSteps_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) :
    ∀ (is : List (Fin n)) (d : List (DAGResStep (rrefVarCount n F.length s))),
      dagStepsValid (rrefCNF F s) [] d = true →
      dagStepsValid (rrefCNF F s) [] (emitA21SeqSteps hs α is d).1 = true ∧
        (∀ i ∈ is, HasStepClause (emitA21SeqSteps hs α is d).1
          ((emitA21SeqSteps hs α is d).2 i)
          [⟨rrefVarP ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, false⟩,
            ⟨rrefVarD ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i (α i), false⟩]) ∧
        (emitA21SeqSteps hs α is d).1.length ≤ d.length + 2 * is.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitA21SeqSteps hs α is d).1 k ck
  | [], d, hd => by
      dsimp only [emitA21SeqSteps]
      exact ⟨hd, fun _ hi => by simp at hi, by simp, fun _ _ h => h⟩
  | i :: is, d, hd => by
      dsimp only [emitA21SeqSteps]
      let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      let axC : Clause (refVarCount n F.length s) := [⟨refVarD lastU i (α i), false⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩]
      have hStep := addRelAxSteps_spec hs d axC tgtC hd (a21_mem hs i (α i))
        (fun w hw => by
          rcases refClauseIndices_mem.mp hw with ⟨lt, hlt, rfl⟩
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          subst hlt; rw [refMentionIndex_refVarD]; simp [tgtC])
        (fun lt hlt => by
          simp only [axC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          subst hlt; simp [tgtC, rrefVarD])
      let step := addRelAxSteps axC tgtC d
      have hRec := emitA21SeqSteps_spec hs α is step.1 hStep.1
      refine ⟨hRec.1, fun i' hi' => ?_, ?_, fun k ck hk => hRec.2.2.2 k ck (hStep.2.2.2 k ck hk)⟩
      · by_cases heq : i' = i
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2 _ _ hStep.2.1
        · simp only [heq, ↓reduceIte]
          exact hRec.2.1 i' (List.mem_of_ne_of_mem heq (by simpa using hi'))
      · have h1 : step.1.length = d.length + 2 := hStep.2.2.1
        have h2 : (emitA21SeqSteps hs α is step.1).1.length ≤ step.1.length + 2 * is.length :=
          hRec.2.2.1
        change (emitA21SeqSteps hs α is step.1).1.length ≤ d.length + 2 * (i :: is).length
        simp only [List.length_cons]; omega

/-- **Atserias–Müller (2020) Lemma 11 (`rref_sat_upper_bound`):**
Whenever `F : CNF n` is satisfied by `α`, `rrefCNF F s` (`RREF(F, s)`) admits an explicit
`DAGResProof` of length at most `14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) +
20 * (s + 1)` (`O((s * n)^2 + s * m)`). -/
theorem rref_sat_upper_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s : Nat) :
    ∃ π : DAGResProof (rrefCNF F s),
      π.size ≤ 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1) := by
  by_cases hs : 0 < s
  · let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hup := deriveUpToSteps_spec hs α hsat s
    let up := deriveUpToSteps F s hs α s
    have hLast : HasStepClause up.1 (up.2 lastU) (trueLineClause α lastU) :=
      hup.2.1 lastU (Nat.sub_lt hs Nat.zero_lt_one)
    have ha21s := emitA21SeqSteps_spec hs α (List.finRange n) up.1 hup.1
    let a21s := emitA21SeqSteps hs α (List.finRange n) up.1
    let wTgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i => ⟨rrefVarD lastU i (α i), true⟩) ++ [⟨rrefVarP lastU, false⟩]
    have hwLast := pushWeakStep_spec a21s.1 (up.2 lastU)
      (trueLineClause α lastU) wTgt ha21s.1 (ha21s.2.2.2 _ _ hLast)
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | htl
        · exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ htl)
    let wLast := pushWeakStep a21s.1 (up.2 lastU) wTgt
    have hcutD := cutPrefixSteps_spec [⟨rrefVarP lastU, false⟩]
      (fun i : Fin n => rrefVarD lastU i (α i)) a21s.2
      (fun i => [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩])
      (List.finRange n) wLast.1 wLast.2 hwLast.1 hwLast.2.1
      (fun i hi => hwLast.2.2.2 _ _ (ha21s.2.1 i hi))
      (fun _ _ => by simp)
      (fun _ _ lt hlt => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact Or.inr (by simp)
        · exact Or.inl rfl)
    let cutD := cutPrefixSteps [⟨rrefVarP lastU, false⟩]
      (fun i : Fin n => rrefVarD lastU i (α i)) a21s.2 (List.finRange n) wLast.1 wLast.2
    let ax24 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP lastU, true⟩]
    have hsa24 := pushAxStep_spec cutD.1 ax24 hcutD.1 (a24_mem hs)
    let sa24 := pushAxStep cutD.1 ax24
    have hfinEmpty := pushResStep_spec sa24.1 (rrefVarP lastU) sa24.2 cutD.2
      ax24 [⟨rrefVarP lastU, false⟩] [] hsa24.1 hsa24.2.1 (hsa24.2.2.2 _ _ hcutD.2.1)
      (by simp [ax24]) (by simp)
      (fun lt hlt => by simp only [ax24, List.mem_singleton] at hlt; exact Or.inl hlt)
      (fun lt hlt => by simp only [List.mem_singleton] at hlt; exact Or.inl hlt)
    let finEmpty := pushResStep sa24.1 (rrefVarP lastU) sa24.2 cutD.2 []
    have hne : finEmpty.1 ≠ [] := by
      intro hnil
      have hlen : finEmpty.1.length = 0 := by simp [hnil]
      have hlt := hfinEmpty.2.1.1
      dsimp only [finEmpty] at hlen
      omega
    have hlast_eq : (finEmpty.1.getLast hne).clause = [] := by
      rw [List.getLast_eq_getElem]
      have hlen_eq : finEmpty.2 = finEmpty.1.length - 1 := by simp [finEmpty, pushResStep]
      simpa [finEmpty, hlen_eq] using hfinEmpty.2.1.2
    refine ⟨⟨finEmpty.1, hfinEmpty.1, hne, hlast_eq⟩, ?_⟩
    dsimp only [DAGResProof.size]
    have h1 : up.1.length ≤
        s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) := hup.2.2
    have h2 : a21s.1.length ≤ up.1.length + 2 * n := by
      simpa only [List.length_finRange] using ha21s.2.2.1
    have h3 : wLast.1.length = a21s.1.length + 1 := hwLast.2.2.1
    have h4 : cutD.1.length ≤ wLast.1.length + n := by
      simpa only [List.length_finRange] using hcutD.2.2.1
    have h5 : sa24.1.length = cutD.1.length + 1 := hsa24.2.2.1
    have h6 : finEmpty.1.length = sa24.1.length + 1 := hfinEmpty.2.2.1
    have hquad : s * (n * (s * (3 * n + 11) + 4)) ≤ 7 * (s + 1) ^ 2 * (n + 1) ^ 2 := by
      cases hn0 : n with
      | zero => simp
      | succ n' =>
          have h7n : 3 * (n' + 1) + 11 ≤ 7 * ((n' + 1) + 1) := by omega
          have hsn_le : s * (3 * (n' + 1) + 11) + 4 ≤ (s + 1) * (7 * ((n' + 1) + 1)) := by
            have ha := Nat.mul_le_mul_left s h7n
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hmul1 : (n' + 1) * (s * (3 * (n' + 1) + 11) + 4) ≤
              ((n' + 1) + 1) * ((s + 1) * (7 * ((n' + 1) + 1))) :=
            Nat.mul_le_mul (Nat.le_succ _) hsn_le
          have hmul2 : s * ((n' + 1) * (s * (3 * (n' + 1) + 11) + 4)) ≤
              (s + 1) * (((n' + 1) + 1) * ((s + 1) * (7 * ((n' + 1) + 1)))) :=
            Nat.mul_le_mul (Nat.le_succ s) hmul1
          have hpow : (s + 1) * (((n' + 1) + 1) * ((s + 1) * (7 * ((n' + 1) + 1)))) =
              7 * (s + 1) ^ 2 * ((n' + 1) + 1) ^ 2 := by
            simp only [Nat.pow_two]; ac_rfl
          exact hpow ▸ hmul2
    have hsn_sq : (s + 1) * (n + 1) ≤ (s + 1) ^ 2 * (n + 1) ^ 2 := by
      have h := Nat.mul_le_mul (Nat.le_mul_of_pos_right (s + 1) (Nat.succ_pos s))
        (Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n))
      have hpow : ((s + 1) * (s + 1)) * ((n + 1) * (n + 1)) = (s + 1) ^ 2 * (n + 1) ^ 2 := by
        simp only [Nat.pow_two]
      exact hpow ▸ h
    have hs3 : 3 * (s * s) ≤ 3 * (s + 1) ^ 2 * (n + 1) ^ 2 := by
      have ha : s * s ≤ (s + 1) ^ 2 := by
        simpa only [Nat.pow_two] using Nat.mul_le_mul (Nat.le_succ s) (Nat.le_succ s)
      have hb : (s + 1) ^ 2 ≤ (s + 1) ^ 2 * (n + 1) ^ 2 :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n))
      have hd := Nat.mul_le_mul_left 3 (le_trans ha hb)
      simpa only [Nat.mul_assoc] using hd
    have hsn : s * n ≤ (s + 1) ^ 2 * (n + 1) ^ 2 :=
      le_trans (Nat.mul_le_mul (Nat.le_succ s) (Nat.le_succ n)) hsn_sq
    have h3n : 3 * n + 3 ≤ 3 * (s + 1) ^ 2 * (n + 1) ^ 2 := by
      have ha : 3 * n + 3 = 3 * (n + 1) := by omega
      have hb : n + 1 ≤ (s + 1) * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos s)
      have hc := Nat.mul_le_mul_left 3 (le_trans hb hsn_sq)
      simpa only [ha, Nat.mul_assoc] using hc
    have hsf : 3 * (s * F.length) ≤ 3 * (s + 1) * (F.length + 1) := by
      have ha := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.le_succ s) (Nat.le_succ F.length))
      simpa only [Nat.mul_assoc] using ha
    have hexp : s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) =
        s * (n * (s * (3 * n + 11) + 4)) + 3 * (s * s) + 3 * (s * F.length) + s * n + 20 * s := by
      simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hcomb14 : 7 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) ^ 2 * (n + 1) ^ 2 +
        (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) ^ 2 * (n + 1) ^ 2 =
        14 * (s + 1) ^ 2 * (n + 1) ^ 2 := by
      have hc : ∀ x, 7 * x + 3 * x + x + 3 * x = 14 * x := fun x => by omega
      simpa [Nat.mul_assoc] using hc ((s + 1) ^ 2 * (n + 1) ^ 2)
    have hfin_len : finEmpty.1.length ≤
        s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) + (3 * n + 3) + 2 := by
      clear * - h1 h2 h3 h4 h5 h6
      omega
    clear * - hfin_len hquad hs3 hsn h3n hsf hexp hcomb14
    omega
  · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
    subst hs0
    have hmem : ([] : Clause (rrefVarCount n F.length 0)) ∈ rrefCNF F 0 := by
      simp [rrefCNF]
    refine ⟨⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
      by simp, by simp [DAGResStep.clause]⟩, ?_⟩
    simp [DAGResProof.size]

end ReflectionFormulas

end PNP.RRefReflectionCore
