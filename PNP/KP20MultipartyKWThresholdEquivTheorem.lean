/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP20DAGProtocolAndHypothesisCore

/-!
# Multiparty Karchmer–Wigderson & `{THR^{k+1}_2}` Depth/Size Equivalences (`KP '20 §5–§6`)

Formalizes the multiparty Karchmer–Wigderson characterizations of Alexander Kozachinskiy and
Vladimir V. Podolskii, *Multiparty Karchmer–Wigderson Games and Threshold Circuits*, *35th CCC*
(LIPIcs Vol. 169, pp. 24:1–24:22, 2020), `https://doi.org/10.4230/LIPIcs.CCC.2020.24`,
`https://doi.org/10.48550/arXiv.2002.07444`, ECCC `https://eccc.weizmann.ac.il/report/2020/017/`:

1. **Computable Index Packing (`packPair`, `packVec`, `aliveIndices`):**
   - Algebraic bijections `Fin A × Fin B ↔ Fin (A * B)` and `(Fin m → Fin base) ↔ Fin (base ^ m)`
     plus computable `List.finRange`-based surviving-candidate tracking (`aliveIndices`).
2. **Circuits to Protocols (`Propositions 14 & 15`):**
   - Every `{THR^{k+1}_2}` circuit `C ≤ f` compiles computably into a dag-like protocol `π`
     computing the `Q_k`/`R_k`-game for `f` with depth at most `(k + 1) * k * C.depth`.
3. **Protocols to Circuits, Non-Effective (`Lemmas 17–18`, `Propositions 16 & 19`, `Theorems 6 & 7`):**
   - Proves weak completeness elimination (`Lemma 17`), the communication-profile step lemma
     (`Lemma 18`), and depth-preserving compilation of any `ComputesGame` protocol into a
     `{THR^{k+1}_2}` circuit of depth `≤ 2^(k^k) * k * min depthBound numNodes`, proving
     `Theorems 6 & 7`.
4. **Effective Symbolic `[k]^k`-Array Compiler (`Lemma 22`, `Theorems 21 & 23`):**
   - Compiles any protocol light form into a `{THR^{k+1}_2}` circuit symbolically using
     `[k]^k`-indexed arrays (`compileProtocolLightToThrCircuit`), establishing `Lemma 22`,
     `Invariant 2`, polynomial size `O_k(size(π)^{k^k + 1})`, and `O_k(depth(π))` depth for any
     strongly computing protocol (`Theorems 21 & 23`).
-/

set_option autoImplicit false

namespace PNP.KP20MultipartyKWThresholdEquivTheorem

open PNP.FiniteSearch
open PNP.KP20DAGProtocolAndHypothesisCore

/-! ## Section 1: Algebraic Index Packing & Surviving-Candidate Lists -/

/-- Pack `(a, b) : Fin A × Fin B` into `Fin (A * B)` in row-major order. -/
def packPair {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by
    have ha : a.val + 1 ≤ A := a.isLt
    have hb : b.val < B := b.isLt
    calc a.val * B + b.val
        < a.val * B + B := Nat.add_lt_add_left hb _
      _ = (a.val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ A * B := Nat.mul_le_mul_right B ha⟩

/-- Unpack `x : Fin (A * B)` into `Fin A × Fin B` whenever `0 < B`. -/
def unpackPair {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) : Fin A × Fin B :=
  let hi : x.val / B < A := by
    by_contra hge
    have h1 : A ≤ x.val / B := Nat.le_of_not_lt hge
    have h2 : A * B ≤ (x.val / B) * B := Nat.mul_le_mul_right B h1
    have h3 : (x.val / B) * B ≤ x.val := Nat.div_mul_le_self x.val B
    have hx := x.isLt
    omega
  (⟨x.val / B, hi⟩, ⟨x.val % B, Nat.mod_lt x.val hB⟩)

/-- Unpacking a packed pair recovers the original components. -/
theorem unpackPair_packPair {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    unpackPair hB (packPair a b) = (a, b) := by
  have hdiv : (a.val * B + b.val) / B = a.val := by
    have hlo : a.val ≤ (a.val * B + b.val) / B :=
      (Nat.le_div_iff_mul_le hB).mpr (Nat.le_add_right _ _)
    have hhi : (a.val * B + b.val) / B < a.val + 1 := by
      by_contra hge
      have h1 : a.val + 1 ≤ (a.val * B + b.val) / B := Nat.le_of_not_lt hge
      have h2 : (a.val + 1) * B ≤ ((a.val * B + b.val) / B) * B :=
        Nat.mul_le_mul_right B h1
      have h3 : ((a.val * B + b.val) / B) * B ≤ a.val * B + b.val :=
        Nat.div_mul_le_self _ B
      have hmul : (a.val + 1) * B = a.val * B + B := Nat.succ_mul a.val B
      have hb := b.isLt
      omega
    omega
  have hmod : (a.val * B + b.val) % B = b.val := by
    have hdm := Nat.div_add_mod (a.val * B + b.val) B
    rw [hdiv, Nat.mul_comm B a.val] at hdm
    omega
  ext <;> simp [unpackPair, packPair, hdiv, hmod]

/-- Packing an unpacked index recovers the original index. -/
theorem packPair_unpackPair {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) :
    packPair (unpackPair hB x).1 (unpackPair hB x).2 = x := by
  ext
  dsimp only [packPair, unpackPair]
  have hdm := Nat.div_add_mod x.val B
  rw [Nat.mul_comm B (x.val / B)] at hdm
  exact hdm

/-- Pack a base-`base` vector `f : Fin m → Fin base` into `Fin (base ^ m)`. -/
def packVec (base : Nat) : (m : Nat) → (Fin m → Fin base) → Fin (base ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f => packPair (packVec base m (fun i => f i.castSucc)) (f (Fin.last m))

/-- Unpack `x : Fin (base ^ m)` into `Fin m → Fin base` whenever `0 < base`. -/
def unpackVec (base : Nat) (hb : 0 < base) : (m : Nat) → Fin (base ^ m) → (Fin m → Fin base)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, x =>
      let p := unpackPair hb x
      fun i => if h : i.val < m then unpackVec base hb m p.1 ⟨i.val, h⟩ else p.2

/-- Unpacking a packed vector recovers `f` pointwise. -/
theorem unpackVec_packVec (base : Nat) (hb : 0 < base) :
    ∀ (m : Nat) (f : Fin m → Fin base), unpackVec base hb m (packVec base m f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | m + 1, f => by
      funext i
      dsimp only [packVec, unpackVec]
      rw [unpackPair_packPair hb]
      dsimp only
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte]
        have ih := unpackVec_packVec base hb m (fun j => f j.castSucc)
        rw [ih]
        exact congrArg f (Fin.ext rfl)
      · simp only [h, ↓reduceDIte]
        have heq : Fin.last m = i := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [heq]

/-- Packing an unpacked vector recovers the original `Fin (base ^ m)` element. -/
theorem packVec_unpackVec (base : Nat) (hb : 0 < base) :
    ∀ (m : Nat) (x : Fin (base ^ m)), packVec base m (unpackVec base hb m x) = x
  | 0, x => Fin.ext (by
      have := x.isLt
      simp only [packVec, Nat.pow_zero] at this ⊢
      omega)
  | m + 1, x => by
      dsimp only [packVec, unpackVec]
      have hcast : (fun j : Fin m =>
          if h : j.castSucc.val < m then unpackVec base hb m (unpackPair hb x).1 ⟨j.castSucc.val, h⟩
          else (unpackPair hb x).2) = unpackVec base hb m (unpackPair hb x).1 := by
        funext j
        have hj : j.castSucc.val < m := j.isLt
        simp only [hj, ↓reduceDIte]
        rfl
      have hlast : (if h : (Fin.last m).val < m then
          unpackVec base hb m (unpackPair hb x).1 ⟨(Fin.last m).val, h⟩
          else (unpackPair hb x).2) = (unpackPair hb x).2 := by
        have hnot : ¬ (Fin.last m).val < m := by simp [Fin.last]
        simp only [hnot, ↓reduceDIte]
      rw [hcast, hlast, packVec_unpackVec base hb m (unpackPair hb x).1, packPair_unpackPair hb x]

/-- Encode a Boolean mask `f : Fin m → Bool` into `Fin (2 ^ m)`. -/
def finOfBoolVec (m : Nat) (f : Fin m → Bool) : Fin (2 ^ m) :=
  packVec 2 m (fun i => if f i then ⟨1, by decide⟩ else ⟨0, by decide⟩)

private theorem two_pos : 0 < 2 := by decide

/-- Decode `x : Fin (2 ^ m)` back into a Boolean mask `Fin m → Bool`. -/
def boolVecOfFin (m : Nat) (x : Fin (2 ^ m)) : Fin m → Bool :=
  fun i => (unpackVec 2 two_pos m x i).val == 1

/-- Decoding an encoded Boolean mask recovers it pointwise. -/
theorem boolVecOfFin_finOfBoolVec (m : Nat) (f : Fin m → Bool) :
    boolVecOfFin m (finOfBoolVec m f) = f := by
  funext i
  dsimp only [boolVecOfFin, finOfBoolVec]
  rw [unpackVec_packVec 2 two_pos m]
  cases f i <;> rfl

/-- Encoding a decoded Boolean mask recovers `x`. -/
theorem finOfBoolVec_boolVecOfFin (m : Nat) (x : Fin (2 ^ m)) :
    finOfBoolVec m (boolVecOfFin m x) = x := by
  have hcast : finOfBoolVec m (boolVecOfFin m x) =
      packVec 2 m (unpackVec 2 two_pos m x) := by
    dsimp only [finOfBoolVec, boolVecOfFin]
    congr 1
    funext i
    set uv := (unpackVec 2 two_pos m x i).val
    by_cases hb : uv = 1
    · have hbeq : (uv == 1) = true := beq_iff_eq.mpr hb
      change (if (uv == 1) = true then ⟨1, by decide⟩ else ⟨0, by decide⟩) =
        unpackVec 2 two_pos m x i
      simp only [hbeq, ↓reduceIte]
      exact Fin.ext hb.symm
    · have hbeq : (uv == 1) = false := beq_false_of_ne hb
      have hlt : uv < 2 := (unpackVec 2 two_pos m x i).isLt
      have hzero : uv = 0 := by omega
      change (if (uv == 1) = true then ⟨1, by decide⟩ else ⟨0, by decide⟩) =
        unpackVec 2 two_pos m x i
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact Fin.ext hzero.symm
  rw [hcast, packVec_unpackVec 2 two_pos m x]

/-- List of indices `i : Fin B` with `alive i = true` in ascending order. -/
def aliveIndices (B : Nat) (alive : Fin B → Bool) : List (Fin B) :=
  (List.finRange B).filter (fun i => alive i)

/-- `aliveIndices` contains no duplicate entries. -/
theorem aliveIndices_nodup (B : Nat) (alive : Fin B → Bool) :
    (aliveIndices B alive).Nodup :=
  (List.nodup_finRange B).filter _

/-- `aliveIndices` has length at most `B`. -/
theorem aliveIndices_length_le (B : Nat) (alive : Fin B → Bool) :
    (aliveIndices B alive).length ≤ B := by
  simpa [aliveIndices, List.length_finRange] using
    List.length_filter_le (fun i => alive i) (List.finRange B)

/-- All-`true` mask has exact `aliveIndices` length `B`. -/
theorem aliveIndices_allTrue_length (B : Nat) :
    (aliveIndices B (fun _ => true)).length = B := by
  have hf : aliveIndices B (fun _ => true) = List.finRange B := by
    unfold aliveIndices
    exact List.filter_eq_self.mpr fun _ _ => rfl
  rw [hf, List.length_finRange]

/-- Membership in `aliveIndices` holds iff `alive i = true`. -/
theorem mem_aliveIndices_iff {B : Nat} {alive : Fin B → Bool} {i : Fin B} :
    i ∈ aliveIndices B alive ↔ alive i = true := by
  simp [aliveIndices, List.mem_filter, List.mem_finRange]

private theorem list_filter_erase_length {α : Type} [DecidableEq α] :
    ∀ (l : List α) (_hnd : l.Nodup) (p : α → Bool) (x : α),
      x ∈ l → p x = true →
      (l.filter (fun y => if y = x then false else p y)).length + 1 = (l.filter p).length
  | [], _, _, _, hx, _ => by cases hx
  | a :: t, hnd, p, x, hx, hpx => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hxt
      · have hnot : x ∉ t := hnd'.1
        have hcongr : t.filter (fun y => if y = x then false else p y) = t.filter p := by
          apply List.filter_congr
          intro y hy
          have hne : y ≠ x := fun h => hnot (h ▸ hy)
          simp [hne]
        simp only [List.filter_cons, ↓reduceIte, Bool.false_eq_true, hpx, hcongr, List.length_cons]
      · have hne : a ≠ x := fun h => hnd'.1 (h ▸ hxt)
        have ih := list_filter_erase_length t hnd'.2 p x hxt hpx
        by_cases hpa : p a = true
        · simp only [List.filter_cons, hne, ↓reduceIte, hpa, List.length_cons, ih]
        · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
          simp only [List.filter_cons, hne, ↓reduceIte, hpf]
          exact ih

/-- Flipping a single `true` entry `x` to `false` reduces `aliveIndices` length by `1`. -/
theorem aliveIndices_flipFalse_length {B : Nat} (alive : Fin B → Bool) {x : Fin B}
    (hx : alive x = true) :
    (aliveIndices B (fun i => if i = x then false else alive i)).length + 1 =
      (aliveIndices B alive).length :=
  list_filter_erase_length (List.finRange B) (List.nodup_finRange B) alive x
    (List.mem_finRange x) hx

/-! ## Section 2: `Propositions 14 & 15` (`{THR^{k+1}_2}` Circuits to Dag-Like Protocols) -/

/-- Step multiplier `(k + 1) * k` per circuit gate in the sequential child-verification protocol. -/
abbrev stepMul (k : Nat) : Nat := (k + 1) * k

/-- `stepMul k` is positive whenever `1 ≤ k`. -/
theorem stepMul_pos {k : Nat} (hk : 1 ≤ k) : 0 < stepMul k :=
  Nat.mul_pos (Nat.zero_lt_succ k) hk

/-- Computable dag-like communication protocol simulating a `{THR^{k+1}_2}` circuit `C`
(`KP '20 Propositions 14 & 15`): at node `(v, j, r)`, party `r` announces whether child `j`
evaluates to `false` on its input. -/
def circuitToProtocol {k n : Nat} (C : ThrCircuit k n) (hk : 1 ≤ k) :
    DagProtocol k (Assignment n) (Fin n × Bool) where
  light :=
    { dag :=
        { numNodes := C.dag.numNodes * stepMul k
          numNodes_pos := Nat.mul_pos C.dag.numNodes_pos (stepMul_pos hk)
          start := packPair C.dag.start (packPair ⟨0, Nat.zero_lt_succ k⟩ ⟨0, hk⟩)
          isTerminal := fun idx =>
            let vp := unpackPair (stepMul_pos hk) idx
            C.dag.isTerminal vp.1
          next := fun idx bit =>
            let vp := unpackPair (stepMul_pos hk) idx
            let jr := unpackPair hk vp.2
            let v := vp.1
            let j := jr.1
            let r := jr.2
            if C.dag.isTerminal v = true then idx
            else if bit.val = 1 then
              if hr : r.val + 1 < k then
                packPair v (packPair j ⟨r.val + 1, hr⟩)
              else
                packPair (C.dag.next v j) (packPair ⟨0, Nat.zero_lt_succ k⟩ ⟨0, hk⟩)
            else
              if hj : j.val + 1 < k + 1 then
                packPair v (packPair ⟨j.val + 1, hj⟩ ⟨0, hk⟩)
              else
                packPair (C.dag.next v j) (packPair ⟨0, Nat.zero_lt_succ k⟩ ⟨0, hk⟩)
          depthBound := C.dag.depthBound * stepMul k
          fwdRank := fun idx =>
            let vp := unpackPair (stepMul_pos hk) idx
            let jr := unpackPair hk vp.2
            if C.dag.isTerminal vp.1 = true then C.dag.fwdRank vp.1 * stepMul k
            else C.dag.fwdRank vp.1 * stepMul k + (jr.1.val * k + jr.2.val)
          fwdRank_start := by
            dsimp only
            rw [unpackPair_packPair]
            dsimp only
            rw [unpackPair_packPair, C.dag.fwdRank_start]
            split <;> simp
          fwdRank_le := fun idx => by
            dsimp only
            split <;> rename_i ht
            · exact Nat.mul_le_mul_right _ (C.dag.fwdRank_le _)
            · let vp := unpackPair (stepMul_pos hk) idx
              let jr := unpackPair hk vp.2
              have ht' : C.dag.isTerminal vp.1 = false := Bool.eq_false_iff.mpr ht
              have ha := C.dag.acyclic vp.1 ht' ⟨0, Nat.zero_lt_succ k⟩
              have hl := C.dag.fwdRank_le (C.dag.next vp.1 ⟨0, Nat.zero_lt_succ k⟩)
              have hjr : (packPair jr.1 jr.2).val < stepMul k := (packPair jr.1 jr.2).isLt
              dsimp only [packPair] at hjr
              change C.dag.fwdRank vp.1 * stepMul k + (jr.1.val * k + jr.2.val) ≤
                C.dag.depthBound * stepMul k
              refine Nat.le_of_lt ?_
              calc C.dag.fwdRank vp.1 * stepMul k + (jr.1.val * k + jr.2.val)
                  < C.dag.fwdRank vp.1 * stepMul k + stepMul k := Nat.add_lt_add_left hjr _
                _ = (C.dag.fwdRank vp.1 + 1) * stepMul k := by rw [Nat.succ_mul]
                _ ≤ C.dag.depthBound * stepMul k := Nat.mul_le_mul_right _ (by omega)
          acyclic := fun idx hf bit => by
            dsimp only at hf ⊢
            change C.dag.isTerminal (unpackPair (stepMul_pos hk) idx).1 = false at hf
            have hjr : (packPair (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1
                (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).2).val < stepMul k :=
              (packPair _ _).isLt
            dsimp only [packPair] at hjr
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            by_cases hb : bit.val = 1
            · simp only [hb, ↓reduceIte]
              by_cases hr : (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).2.val + 1 < k
              · simp only [hr, ↓reduceDIte, unpackPair_packPair, hf, Bool.false_eq_true, ↓reduceIte]
                omega
              · simp only [hr, ↓reduceDIte, unpackPair_packPair]
                have ha := C.dag.acyclic (unpackPair (stepMul_pos hk) idx).1 hf
                  (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1
                have hstep : (C.dag.fwdRank (unpackPair (stepMul_pos hk) idx).1 + 1) * stepMul k ≤
                    C.dag.fwdRank (C.dag.next (unpackPair (stepMul_pos hk) idx).1
                      (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1) * stepMul k :=
                  Nat.mul_le_mul_right _ ha
                rw [Nat.succ_mul] at hstep
                split <;> omega
            · simp only [hb, ↓reduceIte]
              by_cases hj : (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1.val + 1 < k + 1
              · simp only [hj, ↓reduceDIte, unpackPair_packPair, hf, Bool.false_eq_true, ↓reduceIte]
                have hmul : ((unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1.val + 1) * k =
                    (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1.val * k + k :=
                  Nat.succ_mul _ k
                have hr_lt := (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).2.isLt
                omega
              · simp only [hj, ↓reduceDIte, unpackPair_packPair]
                have ha := C.dag.acyclic (unpackPair (stepMul_pos hk) idx).1 hf
                  (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1
                have hstep : (C.dag.fwdRank (unpackPair (stepMul_pos hk) idx).1 + 1) * stepMul k ≤
                    C.dag.fwdRank (C.dag.next (unpackPair (stepMul_pos hk) idx).1
                      (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).1) * stepMul k :=
                  Nat.mul_le_mul_right _ ha
                rw [Nat.succ_mul] at hstep
                split <;> omega }
      owner := fun idx => (unpackPair hk (unpackPair (stepMul_pos hk) idx).2).2
      output := fun idx => C.leafLit (unpackPair (stepMul_pos hk) idx).1 }
  comm := fun idx x =>
    let vp := unpackPair (stepMul_pos hk) idx
    let jr := unpackPair hk vp.2
    if C.dag.isTerminal vp.1 = false then
      if C.evalNode (C.dag.next vp.1 jr.1) x = false then ⟨1, by decide⟩ else ⟨0, by decide⟩
    else ⟨0, by decide⟩

private def ScanInv {k n : Nat} (C : ThrCircuit k n) (hk : 1 ≤ k)
    (xs : Fin k → Assignment n) (idx : Fin (C.dag.numNodes * stepMul k)) : Prop :=
  let vp := unpackPair (stepMul_pos hk) idx
  let jr := unpackPair hk vp.2
  (∀ q : Fin k, C.evalNode vp.1 (xs q) = false) ∧
  (C.dag.isTerminal vp.1 = false →
    (∀ j' : Fin (k + 1), j'.val < jr.1.val → ∃ q : Fin k, C.evalNode (C.dag.next vp.1 j') (xs q) = true) ∧
    (∀ r' : Fin k, r'.val < jr.2.val → C.evalNode (C.dag.next vp.1 jr.1) (xs r') = false))

private theorem scanInv_preserved {k n : Nat} (C : ThrCircuit k n) (hk : 1 ≤ k)
    (xs : Fin k → Assignment n) :
    ∀ (p : List (Fin 2)) (u : Fin (C.dag.numNodes * stepMul k)),
      ScanInv C hk xs u →
      (∀ q : Fin k, (circuitToProtocol C hk).PathCompat q (xs q) u p) →
      ScanInv C hk xs ((circuitToProtocol C hk).light.dag.endpoint u p)
  | [], u, hinv, _ => hinv
  | bit :: bs, u, hinv, hpc => by
      have hpc0 := hpc ⟨0, hk⟩
      have hterm : (circuitToProtocol C hk).light.dag.isTerminal u = false := hpc0.1
      let vp := unpackPair (stepMul_pos hk) u
      let jr := unpackPair hk vp.2
      have htv : C.dag.isTerminal vp.1 = false := hterm
      have hbit : (circuitToProtocol C hk).comm u (xs jr.2) = bit := by
        have hown : (circuitToProtocol C hk).light.owner u = jr.2 := rfl
        exact (hpc jr.2).2.1 hown
      have hstepInv : ScanInv C hk xs ((circuitToProtocol C hk).light.dag.next u bit) := by
        obtain ⟨heval, hsc⟩ := hinv
        obtain ⟨hfail, hpass⟩ := hsc htv
        by_cases hb : bit.val = 1
        · have hfalse : C.evalNode (C.dag.next vp.1 jr.1) (xs jr.2) = false := by
            dsimp only [circuitToProtocol] at hbit
            change (if C.dag.isTerminal vp.1 = false then _ else _) = bit at hbit
            simp only [htv, ↓reduceIte] at hbit
            split at hbit <;> rename_i hcb
            · exact hcb
            · rw [← hbit] at hb
              cases hb
          by_cases hr : jr.2.val + 1 < k
          · have hnext : (circuitToProtocol C hk).light.dag.next u bit =
                packPair vp.1 (packPair jr.1 ⟨jr.2.val + 1, hr⟩) := by
              dsimp only [circuitToProtocol]
              change (if C.dag.isTerminal vp.1 = true then u else
                if bit.val = 1 then if hr' : jr.2.val + 1 < k then _ else _ else _) = _
              simp only [htv, Bool.false_eq_true, ↓reduceIte, hb, hr, ↓reduceDIte]
              rfl
            rw [hnext]
            simp only [ScanInv, unpackPair_packPair]
            refine ⟨heval, fun _ => ⟨hfail, fun r' hr' => ?_⟩⟩
            by_cases hlt : r'.val < jr.2.val
            · exact hpass r' hlt
            · have heq : r' = jr.2 := Fin.ext (by omega)
              rwa [heq]
          · have hnext : (circuitToProtocol C hk).light.dag.next u bit =
                packPair (C.dag.next vp.1 jr.1) (packPair ⟨0, Nat.zero_lt_succ k⟩ ⟨0, hk⟩) := by
              dsimp only [circuitToProtocol]
              change (if C.dag.isTerminal vp.1 = true then u else
                if bit.val = 1 then if hr' : jr.2.val + 1 < k then _ else _ else _) = _
              simp only [htv, Bool.false_eq_true, ↓reduceIte, hb, hr, ↓reduceDIte]
              rfl
            rw [hnext]
            simp only [ScanInv, unpackPair_packPair]
            refine ⟨fun q => ?_, fun _ => ⟨fun _ h0 => by simp at h0, fun _ h0 => by simp at h0⟩⟩
            by_cases hlt : q.val < jr.2.val
            · exact hpass q hlt
            · have heq : q = jr.2 := Fin.ext (by have := q.isLt; omega)
              rwa [heq]
        · have htrue : C.evalNode (C.dag.next vp.1 jr.1) (xs jr.2) = true := by
            dsimp only [circuitToProtocol] at hbit
            change (if C.dag.isTerminal vp.1 = false then _ else _) = bit at hbit
            simp only [htv, ↓reduceIte] at hbit
            split at hbit <;> rename_i hcb
            · exfalso; apply hb; rw [← hbit]
            · exact Bool.eq_true_of_not_eq_false hcb
          by_cases hj : jr.1.val + 1 < k + 1
          · have hnext : (circuitToProtocol C hk).light.dag.next u bit =
                packPair vp.1 (packPair ⟨jr.1.val + 1, hj⟩ ⟨0, hk⟩) := by
              dsimp only [circuitToProtocol]
              change (if C.dag.isTerminal vp.1 = true then u else
                if bit.val = 1 then _ else if hj' : jr.1.val + 1 < k + 1 then _ else _) = _
              simp only [htv, Bool.false_eq_true, ↓reduceIte, hb, hj, ↓reduceDIte]
              rfl
            rw [hnext]
            simp only [ScanInv, unpackPair_packPair]
            refine ⟨heval, fun _ => ⟨fun j' hj' => ?_, fun _ h0 => by simp at h0⟩⟩
            by_cases hlt : j'.val < jr.1.val
            · exact hfail j' hlt
            · have heq : j' = jr.1 := Fin.ext (by omega)
              exact ⟨jr.2, by rwa [heq]⟩
          · exfalso
            have hgate : ∀ q : Fin k,
                thrKp1_2 k (fun j' => C.evalNode (C.dag.next vp.1 j') (xs q)) = false := by
              intro q
              have hq := heval q
              rwa [C.evalNode_nonterminal htv] at hq
            obtain ⟨j₀, hj₀⟩ := thrKp1_2_pigeonhole_all_false _ hgate
            have hne : j₀ ≠ jr.1 := by
              intro h
              have h0 := hj₀ jr.2
              rw [h, htrue] at h0
              cases h0
            have hlt : j₀.val < jr.1.val := by
              have h1 := j₀.isLt
              have h2 : j₀.val ≠ jr.1.val := fun h => hne (Fin.ext h)
              omega
            obtain ⟨q, hq⟩ := hfail j₀ hlt
            have h0 := hj₀ q
            rw [hq] at h0
            cases h0
      exact scanInv_preserved C hk xs bs ((circuitToProtocol C hk).light.dag.next u bit)
        hstepInv (fun q => (hpc q).2.2)

/-- Every `{THR^{k+1}_2}` circuit `C ≤ f` compiles computably into a protocol solving the `mode`
game for `f` with depth at most `(k + 1) * k * C.depth`. -/
theorem circuitToProtocol_computesGame {mode : GameMode} {k n : Nat} (hk : 1 ≤ k)
    (C : ThrCircuit k n) {f : Assignment n → Bool} (hval : C.ValidFor mode)
    (hC : C.LowerBounds f) :
    DagProtocol.ComputesGame mode (circuitToProtocol C hk) f ∧
    (circuitToProtocol C hk).light.dag.depthBound ≤ (k + 1) * k * C.depth := by
  refine ⟨⟨fun t ht => ?_, fun xs hxs t ht hvis r => ?_⟩, ?_⟩
  · cases mode with
    | qk =>
        dsimp only [circuitToProtocol]
        exact hval _ ht
    | rk => trivial
  · obtain ⟨p, _, hend, hpc⟩ := hvis
    have hstart : ScanInv C hk xs (circuitToProtocol C hk).light.dag.start := by
      dsimp only [ScanInv, circuitToProtocol]
      rw [unpackPair_packPair]
      dsimp only
      rw [unpackPair_packPair]
      refine ⟨fun q => hC (xs q) (hxs q), fun _ => ⟨fun _ h0 => by simp at h0, fun _ h0 => by simp at h0⟩⟩
    have hend_inv := scanInv_preserved C hk xs p (circuitToProtocol C hk).light.dag.start hstart hpc
    rw [hend] at hend_inv
    have hv := hend_inv.1 r
    have htv : C.dag.isTerminal (unpackPair (stepMul_pos hk) t).1 = true := ht
    rw [C.evalNode_terminal htv] at hv
    dsimp only [circuitToProtocol]
    refine ⟨?_, (litEval_eq_false_iff _ _).mp hv⟩
    cases mode with
    | qk => exact hval _ htv
    | rk => trivial
  · change C.dag.depthBound * ((k + 1) * k) ≤ (k + 1) * k * C.depth
    exact Nat.le_of_eq (Nat.mul_comm _ _)

private theorem pathCompat_mapOutput {k : Nat} {X Y Z : Type} (g : Y → Z)
    (π : DagProtocol k X Y) (i : Fin k) (x : X) (u : Fin π.light.dag.numNodes) (p : List (Fin 2)) :
    (π.mapOutput g).PathCompat i x u p ↔ π.PathCompat i x u p := by
  induction p generalizing u with
  | nil => rfl
  | cons b bs ih =>
      change (π.light.dag.isTerminal u = false ∧ (π.light.owner u = i → π.comm u x = b) ∧
          (π.mapOutput g).PathCompat i x (π.light.dag.next u b) bs) ↔
        (π.light.dag.isTerminal u = false ∧ (π.light.owner u = i → π.comm u x = b) ∧
          π.PathCompat i x (π.light.dag.next u b) bs)
      rw [ih]

private theorem visits_mapOutput {k : Nat} {X Y Z : Type} (g : Y → Z)
    (π : DagProtocol k X Y) (xs : Fin k → X) (v : Fin (π.mapOutput g).light.dag.numNodes) :
    (π.mapOutput g).Visits xs v ↔ π.Visits xs v := by
  constructor <;> rintro ⟨p, hpv, hend, hpc⟩ <;> refine ⟨p, hpv, hend, fun i => ?_⟩
  · exact (pathCompat_mapOutput g π i (xs i) π.light.dag.start p).mp (hpc i)
  · exact (pathCompat_mapOutput g π i (xs i) π.light.dag.start p).mpr (hpc i)

/-- **`Proposition 14` (`prop14_qk_circuit_to_protocol`):**
for any `k ≥ 1` and monotone `{THR^{k+1}_2}` circuit `C ≤ f`, `circuitToProtocol C hk` solves the
`Q_k`-communication game for `f` in depth at most `(k + 1) * k * C.depth`. -/
theorem prop14_qk_circuit_to_protocol {k n : Nat} (hk : 1 ≤ k)
    (C : ThrCircuit k n) {f : Assignment n → Bool} (hmono : C.IsMonotone)
    (hC : C.LowerBounds f) :
    DagProtocol.ComputesQk ((circuitToProtocol C hk).mapOutput Prod.fst) f ∧
    ((circuitToProtocol C hk).mapOutput Prod.fst).light.dag.depthBound ≤ (k + 1) * k * C.depth := by
  have hmain := circuitToProtocol_computesGame (mode := .qk) hk C hmono hC
  refine ⟨⟨fun t ht => rfl, fun xs hxs t ht hvis r => ?_⟩, hmain.2⟩
  dsimp only [DagProtocol.mapOutput] at ht ⊢
  have hvis1 : ((circuitToProtocol C hk).mapOutput Prod.fst).Visits xs t :=
    (visits_mapOutput (fun i => (i, false)) ((circuitToProtocol C hk).mapOutput Prod.fst) xs t).mp hvis
  have hvis2 : (circuitToProtocol C hk).Visits xs t :=
    (visits_mapOutput Prod.fst (circuitToProtocol C hk) xs t).mp hvis1
  obtain ⟨hok1, hok2⟩ := hmain.1.2 xs hxs t ht hvis2 r
  refine ⟨rfl, ?_⟩
  have hm := hmain.1.1 t ht
  dsimp only [circuitToProtocol] at hm hok2 ⊢
  rw [← hm]
  exact hok2

/-- **`Proposition 15` (`prop15_rk_circuit_to_protocol`):**
for any `k ≥ 1` and `{THR^{k+1}_2}` literal circuit `C ≤ f`, `circuitToProtocol C hk` solves
the `R_k`-communication game for `f` in depth at most `(k + 1) * k * C.depth`. -/
theorem prop15_rk_circuit_to_protocol {k n : Nat} (hk : 1 ≤ k)
    (C : ThrCircuit k n) {f : Assignment n → Bool} (hC : C.LowerBounds f) :
    DagProtocol.ComputesRk (circuitToProtocol C hk) f ∧
    (circuitToProtocol C hk).light.dag.depthBound ≤ (k + 1) * k * C.depth :=
  circuitToProtocol_computesGame (mode := .rk) hk C trivial hC

/-! ## Section 3: Non-Effective Protocols to Circuits (`Lemmas 17–18`, `Props 16 & 19`, `Thms 6 & 7`) -/

/-- Completeness predicate for a candidate node table `U : Fin m → V` and coloring `g` over
inputs satisfying `Z` (`KP '20 Section 5.2`). -/
def WeakComplete {k X : Nat} {Y : Type} {m : Nat} {π : DagProtocol k (Assignment X) Y}
    (U : Fin m → Fin π.light.dag.numNodes) (g : Assignment X → Fin k)
    (Z : Assignment X → Prop) : Prop :=
  ∀ c : Fin k → Fin k, ∃ idx : Fin m, ∀ zs : Fin k → Assignment X,
    (∀ r : Fin k, Z (zs r) ∧ g (zs r) = c r) → π.Visits zs (U idx)

/-- Communication profile bit of input `z` at node `v` of protocol `π`: `false` at terminals,
otherwise `(π.comm v z).val == 1`. -/
def commProfile {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n × Bool))
    (v : Fin π.light.dag.numNodes) (z : Assignment n) : Bool :=
  if π.light.dag.isTerminal v = true then false else (π.comm v z).val == 1

/-- Convert a communication profile bit to a DAG edge label `Fin 2`. -/
def bitOfProfile (b : Bool) : Fin 2 :=
  if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- **`Lemma 18` (`communication_profile_lemma`):**
if `xs` visits non-terminal `v` and the owning party's communication profile bit on `xs (owner v)`
equals `b`, then `xs` visits `π.light.dag.next v (bitOfProfile b)`. -/
theorem lemma18_communication_profile_step {k n : Nat}
    (π : DagProtocol k (Assignment n) (Fin n × Bool))
    {xs : Fin k → Assignment n} {v : Fin π.light.dag.numNodes} {b : Bool}
    (hvis : π.Visits xs v) (hv : π.light.dag.isTerminal v = false)
    (hprof : commProfile π v (xs (π.light.owner v)) = b) :
    π.Visits xs (π.light.dag.next v (bitOfProfile b)) := by
  obtain ⟨p, hpv, hend, hpc⟩ := hvis
  let edge := bitOfProfile b
  refine ⟨p ++ [edge], (π.light.dag.validPath_append _ p [edge]).mpr ⟨hpv, ?_⟩, ?_, fun i => ?_⟩
  · rw [hend]; exact ⟨hv, trivial⟩
  · rw [π.light.dag.endpoint_append, hend]; rfl
  · refine (π.pathCompat_append i (xs i) π.light.dag.start p [edge]).mpr ⟨hpc i, ?_⟩
    rw [hend]
    refine ⟨hv, fun ho => ?_, trivial⟩
    subst ho
    dsimp only [edge, bitOfProfile]
    rcases hcv : π.comm v (xs (π.light.owner v)) with ⟨bv, hbv⟩
    have hp : (if π.light.dag.isTerminal v = true then false else bv == 1) = b := by
      simpa [commProfile, hcv] using hprof
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at hp
    rcases bv with _ | _ | bv
    · have hb : b = false := by simpa using hp.symm
      ext; simp [hb]
    · have hb : b = true := by simpa using hp.symm
      ext; simp [hb]
    · omega

section NonEffective
open scoped Classical

/-- **`Lemma 17` (`complete_lemma`):**
if a node table `U` of terminals is complete for `Z ⊆ f⁻¹(0)`, then there exists a single valid
terminal literal `(i, neg)` evaluating to `false` on all `z ∈ Z`. -/
theorem lemma17_complete_set_terminal {mode : GameMode} {k n m : Nat}
    (_hk : 1 ≤ k) (hn : 0 < n)
    {π : DagProtocol k (Assignment n) (Fin n × Bool)} {f : Assignment n → Bool}
    (hcomp : DagProtocol.ComputesGame mode π f)
    {Z : Assignment n → Prop} (hZf : ∀ z, Z z → f z = false)
    {U : Fin m → Fin π.light.dag.numNodes} (hUT : ∀ idx, π.light.dag.isTerminal (U idx) = true)
    {g : Assignment n → Fin k} (hcompl : WeakComplete U g Z) :
    ∃ l : Fin n × Bool, (match mode with | .qk => l.2 = false | .rk => True) ∧
      ∀ z, Z z → litEval l z = false := by
  by_cases hne : ∃ z₀, Z z₀
  · obtain ⟨z₀, hz₀⟩ := hne
    let img : Finset (Fin k) := Finset.univ.filter (fun y : Fin k => ∃ z, Z z ∧ g z = y)
    have himg_ne : img.Nonempty := ⟨g z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, rfl⟩⟩
    let L := img.toList
    have hL_len_pos : 0 < L.length := by
      rw [Finset.length_toList]
      exact Finset.card_pos.mpr himg_ne
    have hL_len_le : L.length ≤ k := by
      rw [Finset.length_toList]
      simpa [Fintype.card_fin] using Finset.card_le_univ img
    let c : Fin k → Fin k := fun r => L.getD r.val (g z₀)
    have hc_mem : ∀ r : Fin k, ∃ w, Z w ∧ g w = c r := by
      intro r
      dsimp only [c]
      by_cases hr : r.val < L.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        have hm : L[r.val] ∈ img := Finset.mem_toList.mp (List.getElem_mem hr)
        exact (Finset.mem_filter.mp hm).2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr),
          Option.getD_none]
        exact ⟨z₀, hz₀, rfl⟩
    obtain ⟨idx, hidx⟩ := hcompl c
    let v := U idx
    have hvT : π.light.dag.isTerminal v = true := hUT idx
    refine ⟨π.light.output v, ?_, fun z hz => ?_⟩
    · cases mode with
      | qk => exact hcomp.1 v hvT
      | rk => trivial
    · have hmem : g z ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, z, hz, rfl⟩)
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_k : j < k := Nat.lt_of_lt_of_le hj_lt hL_len_le
      let r₀ : Fin k := ⟨j, hj_k⟩
      have hr₀ : c r₀ = g z := by
        dsimp only [c, r₀]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact hj_eq
      let zs : Fin k → Assignment n := fun r => if r = r₀ then z else (hc_mem r).choose
      have hzs : ∀ r, Z (zs r) ∧ g (zs r) = c r := by
        intro r
        by_cases hrr : r = r₀
        · subst hrr; simp [zs, hz, hr₀]
        · simp only [zs, hrr, ↓reduceIte]
          exact (hc_mem r).choose_spec
      have hvis := hidx zs hzs
      have hfzs : ∀ r, f (zs r) = false := fun r => hZf (zs r) (hzs r).1
      have hok := hcomp.2 zs hfzs v hvT hvis r₀
      have hzr₀ : zs r₀ = z := by simp [zs]
      rw [hzr₀] at hok
      exact (litEval_eq_false_iff (π.light.output v) z).mpr hok.2
  · refine ⟨(⟨0, hn⟩, false), ?_, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
    cases mode with
    | qk => rfl
    | rk => trivial

/-- Dimension `k ^ k` of `[k]^k` node arrays and communication profile domains. -/
abbrev kpDim (k : Nat) : Nat := k ^ k

/-- Number `2 ^ (k ^ k)` of distinct `[k]^k`-array communication profiles. -/
abbrev kpProfCount (k : Nat) : Nat := 2 ^ kpDim k

/-- Total candidate profile-color pairs `2 ^ (k ^ k) * k`. -/
abbrev kpPairCount (k : Nat) : Nat := kpProfCount k * k

/-- Effective depth bound `min depthBound numNodes` of a protocol light form. -/
abbrev kpDepthBound {k : Nat} {Y : Type} (L : DagProtocolLight k Y) : Nat :=
  min L.dag.depthBound L.dag.numNodes

/-- `kpDim k` is positive when `1 ≤ k`. -/
theorem kpDim_pos {k : Nat} (hk : 1 ≤ k) : 0 < kpDim k :=
  Nat.pow_pos hk

/-- `kpPairCount k` is positive when `1 ≤ k`. -/
theorem kpPairCount_pos {k : Nat} (hk : 1 ≤ k) : 0 < kpPairCount k :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hk

private noncomputable def buildElimInner {mode : GameMode} {k n : Nat} (hk : 1 ≤ k)
    (pairOf : Assignment n → Fin (kpPairCount k))
    (remBound : Nat) (Z₀ : Assignment n → Prop)
    (onBase : ∀ (Z' : Assignment n → Prop) (Cands' : Finset (Fin (kpPairCount k))),
      (∀ z, Z' z → Z₀ z) → (∀ z, Z' z → pairOf z ∈ Cands') → Cands'.card ≤ k →
      { φ : ThrFormula k n // φ.ValidFor mode ∧ φ.depth ≤ remBound ∧
        ∀ z, Z' z → φ.eval z = false })
    (Cands : Finset (Fin (kpPairCount k)))
    (Z : Assignment n → Prop) (hZsub : ∀ z, Z z → Z₀ z)
    (hcov : ∀ z, Z z → pairOf z ∈ Cands) :
    { φ : ThrFormula k n // φ.ValidFor mode ∧ φ.depth ≤ remBound + (Cands.card - k) ∧
      ∀ z, Z z → φ.eval z = false } :=
  if hle : Cands.card ≤ k then
    let res := onBase Z Cands hZsub hcov hle
    ⟨res.1, res.2.1, Nat.le_trans res.2.2.1 (Nat.le_add_right _ _), res.2.2.2⟩
  else
    have hbig : k + 1 ≤ Cands.toList.length := by
      rw [Finset.length_toList]; omega
    let cand : Fin (k + 1) → Fin (kpPairCount k) := fun j => Cands.toList[j.val]'(by omega)
    have hcand_mem : ∀ j : Fin (k + 1), cand j ∈ Cands := fun j =>
      Finset.mem_toList.mp (List.getElem_mem (by omega))
    have hcand_inj : Function.Injective cand := by
      intro j₁ j₂ heq
      have hnd := Cands.nodup_toList
      have heq' := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j₁.val, by omega⟩) (a₂ := ⟨j₂.val, by omega⟩) heq
      exact Fin.ext (by simpa using congrArg Fin.val heq')
    let sub : (j : Fin (k + 1)) → { φ : ThrFormula k n // φ.ValidFor mode ∧
        φ.depth ≤ remBound + ((Cands.card - 1) - k) ∧
        ∀ z, (Z z ∧ pairOf z ≠ cand j) → φ.eval z = false } := fun j =>
      have hcard_er : (Cands.erase (cand j)).card = Cands.card - 1 :=
        Finset.card_erase_of_mem (hcand_mem j)
      have _hdec : (Cands.erase (cand j)).card < Cands.card :=
        Finset.card_erase_lt_of_mem (hcand_mem j)
      let res := buildElimInner hk pairOf remBound Z₀ onBase (Cands.erase (cand j))
        (fun z => Z z ∧ pairOf z ≠ cand j) (fun z hz => hZsub z hz.1)
        (fun z hz => Finset.mem_erase.mpr ⟨hz.2, hcov z hz.1⟩)
      ⟨res.1, res.2.1, by simpa [hcard_er] using res.2.2.1, res.2.2.2⟩
    ⟨.gate (fun j => (sub j).1),
      by cases mode with | qk => exact fun j => (sub j).2.1 | rk => trivial,
      by
        dsimp only [ThrFormula.depth]
        have hsup : Finset.univ.sup (fun j : Fin (k + 1) => (sub j).1.depth) ≤
            remBound + ((Cands.card - 1) - k) :=
          Finset.sup_le fun j _ => (sub j).2.2.1
        omega,
      fun z hz => by
        dsimp only [ThrFormula.eval]
        apply thrKp1_2_eq_false_of_false_card
        let avoid := Finset.univ.filter (fun j : Fin (k + 1) => pairOf z ≠ cand j)
        have hsub : avoid ⊆ Finset.univ.filter (fun j : Fin (k + 1) => (sub j).1.eval z = false) := by
          intro j hj
          simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (sub j).2.2.2 z ⟨hz, hj⟩
        have hcomp : Finset.univ \ avoid ⊆ Finset.univ.filter (fun j : Fin (k + 1) => cand j = pairOf z) := by
          intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, avoid, Finset.mem_filter, true_and, not_not] at hj ⊢
          exact hj.symm
        have hhit : (Finset.univ.filter (fun j : Fin (k + 1) => cand j = pairOf z)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hcand_inj (hj₁.trans hj₂.symm)
        have hsdiff : (Finset.univ \ avoid).card = k + 1 - avoid.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hle_avoid : k ≤ avoid.card := by
          have h1 := Finset.card_le_card hcomp
          omega
        exact Nat.le_trans hle_avoid (Finset.card_le_card hsub)⟩
termination_by Cands.card

private noncomputable def buildElimOuter {mode : GameMode} {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) (f : Assignment n → Bool)
    (hcomp : DagProtocol.ComputesGame mode π f)
    (rem : Nat) (h : Nat) (hh : h + rem = kpDepthBound π.light)
    (Z : Assignment n → Prop) (hZf : ∀ z, Z z → f z = false)
    (U : Fin (kpDim k) → Fin π.light.dag.numNodes) (hU : ∀ idx, π.light.dag.IsHLow h (U idx))
    (g : Assignment n → Fin k) (hcompl : WeakComplete U g Z) :
    { φ : ThrFormula k n // φ.ValidFor mode ∧ φ.depth ≤ rem * kpPairCount k ∧
      ∀ z, Z z → φ.eval z = false } :=
  match rem with
  | 0 =>
      let hUT : ∀ idx, π.light.dag.isTerminal (U idx) = true := fun idx =>
        OrderedDAG.isHLow_terminal_of_le (t := 2) (by decide) π.light.dag
          (show kpDepthBound π.light ≤ h by omega) (hU idx)
      let litRes := lemma17_complete_set_terminal hk hn hcomp hZf hUT hcompl
      ⟨.leaf litRes.choose.1 litRes.choose.2,
        by
          cases mode with
          | qk => exact litRes.choose_spec.1
          | rk => trivial,
        by simp [ThrFormula.depth],
        fun z hz => litRes.choose_spec.2 z hz⟩
  | rem' + 1 =>
      let pairOf : Assignment n → Fin (kpPairCount k) := fun z =>
        packPair (finOfBoolVec (kpDim k) (fun idx => commProfile π (U idx) z)) (g z)
      let onBase : ∀ (Z' : Assignment n → Prop) (Cands' : Finset (Fin (kpPairCount k))),
          (∀ z, Z' z → Z z) → (∀ z, Z' z → pairOf z ∈ Cands') → Cands'.card ≤ k →
          { φ : ThrFormula k n // φ.ValidFor mode ∧ φ.depth ≤ rem' * kpPairCount k ∧
            ∀ z, Z' z → φ.eval z = false } := fun Z' Cands' hZsub hcov' hle' =>
        let L := Cands'.toList
        let defPair : Fin (kpPairCount k) := ⟨0, kpPairCount_pos hk⟩
        let g' : Assignment n → Fin k := fun z =>
          let idx := L.idxOf (pairOf z)
          if hlt : idx < k then ⟨idx, hlt⟩ else ⟨0, hk⟩
        let idxMap : (Fin k → Fin k) → Fin (kpDim k) := fun cOld => (hcompl cOld).choose
        let U' : Fin (kpDim k) → Fin π.light.dag.numNodes := fun cidx =>
          let c := unpackVec k hk k cidx
          let cOld : Fin k → Fin k := fun r => (unpackPair hk (L.getD (c r).val defPair)).2
          let cOldIdx := idxMap cOld
          let u := U cOldIdx
          if π.light.dag.isTerminal u = true then u
          else
            let w := π.light.owner u
            let profFin := (unpackPair hk (L.getD (c w).val defPair)).1
            let b := boolVecOfFin (kpDim k) profFin cOldIdx
            π.light.dag.next u (bitOfProfile b)
        have hU' : ∀ cidx, π.light.dag.IsHLow (h + 1) (U' cidx) := by
          intro cidx
          dsimp only [U']
          let c := unpackVec k hk k cidx
          let cOld : Fin k → Fin k := fun r => (unpackPair hk (L.getD (c r).val defPair)).2
          let cOldIdx := idxMap cOld
          have hlo := hU cOldIdx
          split <;> rename_i ht
          · exact ⟨hlo.1, Or.inl ht⟩
          · exact π.light.dag.isHLow_step hlo (Bool.eq_false_iff.mpr ht) _
        have hcompl' : WeakComplete U' g' Z' := by
          intro c
          let cOld : Fin k → Fin k := fun r => (unpackPair hk (L.getD (c r).val defPair)).2
          let idx₀ := idxMap cOld
          have hidx₀ := (hcompl cOld).choose_spec
          let cidx := packVec k k c
          refine ⟨cidx, fun zs hzs => ?_⟩
          have hzs_old : ∀ r, Z (zs r) ∧ g (zs r) = cOld r := by
            intro r
            have hzr := hzs r
            refine ⟨hZsub (zs r) hzr.1, ?_⟩
            have hmem : pairOf (zs r) ∈ L := Finset.mem_toList.mpr (hcov' (zs r) hzr.1)
            have hidx_lt : L.idxOf (pairOf (zs r)) < L.length := List.idxOf_lt_length_iff.mpr hmem
            have hL_le : L.length ≤ k := by dsimp only [L]; rw [Finset.length_toList]; exact hle'
            have hg_eq : (g' (zs r)).val = L.idxOf (pairOf (zs r)) := by
              have hklt : L.idxOf (pairOf (zs r)) < k := Nat.lt_of_lt_of_le hidx_lt hL_le
              simp [g', hklt]
            have hc_val : (c r).val = L.idxOf (pairOf (zs r)) := by
              rw [← hg_eq, hzr.2]
            have hget : L.getD (c r).val defPair = pairOf (zs r) := by
              rw [hc_val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
                Option.getD_some, List.getElem_idxOf]
            dsimp only [cOld]
            rw [hget]
            dsimp only [pairOf]
            rw [unpackPair_packPair hk]
          have hvis : π.Visits zs (U idx₀) := hidx₀ zs hzs_old
          dsimp only [U', cidx]
          rw [unpackVec_packVec k hk k c]
          split <;> rename_i ht
          · exact hvis
          · have htf : π.light.dag.isTerminal (U idx₀) = false := Bool.eq_false_iff.mpr ht
            apply lemma18_communication_profile_step π hvis htf
            let w := π.light.owner (U idx₀)
            have hzw := hzs w
            have hmem : pairOf (zs w) ∈ L := Finset.mem_toList.mpr (hcov' (zs w) hzw.1)
            have hidx_lt : L.idxOf (pairOf (zs w)) < L.length := List.idxOf_lt_length_iff.mpr hmem
            have hL_le : L.length ≤ k := by dsimp only [L]; rw [Finset.length_toList]; exact hle'
            have hg_eq : (g' (zs w)).val = L.idxOf (pairOf (zs w)) := by
              have hklt : L.idxOf (pairOf (zs w)) < k := Nat.lt_of_lt_of_le hidx_lt hL_le
              simp [g', hklt]
            have hc_val : (c w).val = L.idxOf (pairOf (zs w)) := by
              rw [← hg_eq, hzw.2]
            have hget : L.getD (c w).val defPair = pairOf (zs w) := by
              rw [hc_val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
                Option.getD_some, List.getElem_idxOf]
            change commProfile π (U idx₀) (zs w) =
              boolVecOfFin (kpDim k) (unpackPair hk (L.getD (c w).val defPair)).1 idx₀
            rw [hget]
            dsimp only [pairOf]
            rw [unpackPair_packPair hk, boolVecOfFin_finOfBoolVec]
        buildElimOuter hk hn π f hcomp rem' (h + 1) (by omega) Z'
          (fun z hz => hZf z (hZsub z hz)) U' hU' g' hcompl'
      let allCands : Finset (Fin (kpPairCount k)) := Finset.univ
      let inner := buildElimInner hk pairOf (rem' * kpPairCount k) Z onBase allCands
        Z (fun _ h => h) (fun z _ => Finset.mem_univ _)
      have h1 : inner.1.depth ≤ rem' * kpPairCount k + (kpPairCount k - k) := by
        simpa [allCands] using inner.2.2.1
      ⟨inner.1, inner.2.1, by
        calc inner.1.depth
            ≤ rem' * kpPairCount k + (kpPairCount k - k) := h1
          _ ≤ rem' * kpPairCount k + kpPairCount k := Nat.add_le_add_left (Nat.sub_le _ _) _
          _ = (rem' + 1) * kpPairCount k := by rw [Nat.succ_mul],
        inner.2.2.2⟩

/-- Non-effective compilation of any weakly computing protocol `π` (`ComputesGame mode π f`)
into a `{THR^{k+1}_2}` circuit `C ≤ f` of depth at most `kpPairCount k * min depthBound numNodes`
(`KP '20 Propositions 16 & 19`). -/
theorem protocolToThrCircuit_nonEffective {mode : GameMode} {k n : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (π : DagProtocol k (Assignment n) (Fin n × Bool))
    {f : Assignment n → Bool} (hcomp : DagProtocol.ComputesGame mode π f) :
    ∃ C : ThrCircuit k n, C.ValidFor mode ∧ C.LowerBounds f ∧
      C.depth ≤ kpPairCount k * min π.light.dag.depthBound π.light.dag.numNodes := by
  let U₀ : Fin (kpDim k) → Fin π.light.dag.numNodes := fun _ => π.light.dag.start
  have hU₀ : ∀ idx, π.light.dag.IsHLow 0 (U₀ idx) := fun _ => π.light.dag.isHLow_zero
  let g₀ : Assignment n → Fin k := fun _ => ⟨0, hk⟩
  have hcompl₀ : WeakComplete U₀ g₀ (fun z => f z = false) := by
    intro c
    refine ⟨⟨0, kpDim_pos hk⟩, fun zs _ => ⟨[], trivial, rfl, fun _ => trivial⟩⟩
  let res := buildElimOuter hk hn π f hcomp (kpDepthBound π.light) 0 (by simp)
    (fun z => f z = false) (fun _ hz => hz) U₀ hU₀ g₀ hcompl₀
  refine ⟨res.1.toThrCircuit, res.1.toThrCircuit_validFor mode res.2.1, fun z hz => ?_, ?_⟩
  · rw [res.1.toThrCircuit_eval z]
    exact res.2.2.2 z hz
  · rw [(res.1.toThrCircuit_depth_size).1]
    exact Nat.le_trans res.2.2.1 (Nat.le_of_eq (Nat.mul_comm _ _))

/-- **`Proposition 16` (`prop16_qk_protocol_to_circuit`):**
any protocol computing the `Q_k`-game for `f` yields a monotone `{THR^{k+1}_2}` circuit `C ≤ f`
of depth `O_k(depth(π))`. -/
theorem prop16_qk_protocol_to_circuit {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool}
    (hcomp : DagProtocol.ComputesGame .qk π f) :
    ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧
      C.depth ≤ kpPairCount k * min π.light.dag.depthBound π.light.dag.numNodes :=
  protocolToThrCircuit_nonEffective hk hn π hcomp

/-- **`Proposition 19` (`prop19_rk_protocol_to_circuit`):**
any protocol computing the `R_k`-game for `f` yields a `{THR^{k+1}_2}` literal circuit `C ≤ f`
of depth `O_k(depth(π))`. -/
theorem prop19_rk_protocol_to_circuit {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool}
    (hcomp : DagProtocol.ComputesGame .rk π f) :
    ∃ C : ThrCircuit k n, C.LowerBounds f ∧
      C.depth ≤ kpPairCount k * min π.light.dag.depthBound π.light.dag.numNodes := by
  obtain ⟨C, _, hC, hd⟩ := protocolToThrCircuit_nonEffective hk hn π hcomp
  exact ⟨C, hC, hd⟩

/-- **`Theorem 6` (`theorem6_qk_depth_equivalence`):**
for `k ≥ 2`, `Q_k`-game dag-like communication depth and monotone `{THR^{k+1}_2}` circuit depth
for `f` agree up to constant factors depending only on `k`. -/
theorem theorem6_qk_depth_equivalence {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n)
    (f : Assignment n → Bool) :
    (∀ d, (∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ d) →
      ∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .qk π f ∧ π.light.dag.depthBound ≤ (k + 1) * k * d) ∧
    (∀ d, (∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .qk π f ∧
        min π.light.dag.depthBound π.light.dag.numNodes ≤ d) →
      ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ kpPairCount k * d) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun d ⟨C, hm, hC, hCd⟩ => ?_, fun d ⟨π, hp, hpd⟩ => ?_⟩
  · refine ⟨circuitToProtocol C hk1, (circuitToProtocol_computesGame (mode := .qk) hk1 C hm hC).1, ?_⟩
    exact Nat.le_trans (circuitToProtocol_computesGame (mode := .qk) hk1 C hm hC).2
      (Nat.mul_le_mul_left _ hCd)
  · obtain ⟨C, hm, hC, hCd⟩ := prop16_qk_protocol_to_circuit hk1 hn π hp
    exact ⟨C, hm, hC, Nat.le_trans hCd (Nat.mul_le_mul_left _ hpd)⟩

/-- **`Theorem 7` (`theorem7_rk_depth_equivalence`):**
for `k ≥ 2`, `R_k`-game dag-like communication depth and general `{THR^{k+1}_2}` literal-circuit
depth for `f` agree up to constant factors depending only on `k`. -/
theorem theorem7_rk_depth_equivalence {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n)
    (f : Assignment n → Bool) :
    (∀ d, (∃ C : ThrCircuit k n, C.LowerBounds f ∧ C.depth ≤ d) →
      ∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .rk π f ∧ π.light.dag.depthBound ≤ (k + 1) * k * d) ∧
    (∀ d, (∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .rk π f ∧
        min π.light.dag.depthBound π.light.dag.numNodes ≤ d) →
      ∃ C : ThrCircuit k n, C.LowerBounds f ∧ C.depth ≤ kpPairCount k * d) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun d ⟨C, hC, hCd⟩ => ?_, fun d ⟨π, hp, hpd⟩ => ?_⟩
  · refine ⟨circuitToProtocol C hk1, (circuitToProtocol_computesGame (mode := .rk) hk1 C trivial hC).1, ?_⟩
    exact Nat.le_trans (circuitToProtocol_computesGame (mode := .rk) hk1 C trivial hC).2
      (Nat.mul_le_mul_left _ hCd)
  · obtain ⟨C, hC, hCd⟩ := prop19_rk_protocol_to_circuit hk1 hn π hp
    exact ⟨C, hC, Nat.le_trans hCd (Nat.mul_le_mul_left _ hpd)⟩

end NonEffective

/-! ## Section 4: Effective Symbolic `[k]^k`-Array Compiler (`Lemma 22`, `Theorems 21 & 23`) -/

/-- Number of `[k]^k` node arrays `L.dag.numNodes ^ (k ^ k)`. -/
abbrev kpArrayCount {k : Nat} {Y : Type} (L : DagProtocolLight k Y) : Nat :=
  L.dag.numNodes ^ kpDim k

/-- Number of candidate bitmasks `2 ^ (2^(k^k) * k)`. -/
abbrev kpMaskCount (k : Nat) : Nat := 2 ^ kpPairCount k

/-- Exact node count of the compiled `{THR^{k+1}_2}` circuit for light form `L`. -/
abbrev kpNumStates {k : Nat} {Y : Type} (L : DagProtocolLight k Y) : Nat :=
  (kpDepthBound L + 1) * (kpArrayCount L * kpMaskCount k)

/-- `kpArrayCount L` is positive. -/
theorem kpArrayCount_pos {k : Nat} {Y : Type} (L : DagProtocolLight k Y) : 0 < kpArrayCount L :=
  Nat.pow_pos L.dag.numNodes_pos

/-- `kpMaskCount k` is positive. -/
theorem kpMaskCount_pos (k : Nat) : 0 < kpMaskCount k :=
  Nat.pow_pos (by decide)

/-- `kpNumStates L` is positive. -/
theorem kpNumStates_pos {k : Nat} {Y : Type} (L : DagProtocolLight k Y) : 0 < kpNumStates L :=
  Nat.mul_pos (Nat.zero_lt_succ _) (Nat.mul_pos (kpArrayCount_pos L) (kpMaskCount_pos k))

/-- Pack a symbolic working-tape state `(h, M, alive)` into `Fin (kpNumStates L)`. -/
def packTapeState {k : Nat} {Y : Type} (L : DagProtocolLight k Y)
    (h : Fin (kpDepthBound L + 1)) (M : Fin (kpDim k) → Fin L.dag.numNodes)
    (alive : Fin (kpPairCount k) → Bool) : Fin (kpNumStates L) :=
  packPair h (packPair (packVec L.dag.numNodes (kpDim k) M) (finOfBoolVec (kpPairCount k) alive))

/-- Unpack `v : Fin (kpNumStates L)` into iteration `h`, `[k]^k` array `M`, and `alive` mask. -/
def unpackTapeState {k : Nat} {Y : Type} (L : DagProtocolLight k Y) (v : Fin (kpNumStates L)) :
    Fin (kpDepthBound L + 1) × (Fin (kpDim k) → Fin L.dag.numNodes) ×
      (Fin (kpPairCount k) → Bool) :=
  let p1 := unpackPair (Nat.mul_pos (kpArrayCount_pos L) (kpMaskCount_pos k)) v
  let p2 := unpackPair (kpMaskCount_pos k) p1.2
  (p1.1, unpackVec L.dag.numNodes L.dag.numNodes_pos (kpDim k) p2.1,
    boolVecOfFin (kpPairCount k) p2.2)

/-- Unpacking a packed symbolic working-tape state recovers `(h, M, alive)`. -/
theorem unpackTapeState_packTapeState {k : Nat} {Y : Type} (L : DagProtocolLight k Y)
    (h : Fin (kpDepthBound L + 1)) (M : Fin (kpDim k) → Fin L.dag.numNodes)
    (alive : Fin (kpPairCount k) → Bool) :
    unpackTapeState L (packTapeState L h M alive) = (h, M, alive) := by
  dsimp only [unpackTapeState, packTapeState]
  rw [unpackPair_packPair (Nat.mul_pos (kpArrayCount_pos L) (kpMaskCount_pos k))]
  dsimp only
  rw [unpackPair_packPair (kpMaskCount_pos k)]
  dsimp only
  rw [unpackVec_packVec, boolVecOfFin_finOfBoolVec]

/-- Advance `[k]^k`-array `M_h` to `M_{h+1}` using only the surviving `≤ k` pairs in `alive` and
light form `L` (`KP '20 Section 6`): `M_{h+1}[d] = step(M_h[c_{d}], p_{d_{owner}})` without
materializing `{0,1}^{U_h}`. -/
def stepArray {k : Nat} {Y : Type} (L : DagProtocolLight k Y) (hk : 1 ≤ k)
    (M : Fin (kpDim k) → Fin L.dag.numNodes) (alive : Fin (kpPairCount k) → Bool) :
    Fin (kpDim k) → Fin L.dag.numNodes :=
  let al := aliveIndices (kpPairCount k) alive
  let rem : Fin k → Fin (kpPairCount k) := fun r => al.getD r.val ⟨0, kpPairCount_pos hk⟩
  fun dIdx =>
    let d := unpackVec k hk k dIdx
    let c : Fin k → Fin k := fun t => (unpackPair hk (rem (d t))).2
    let cIdx : Fin (kpDim k) := packVec k k c
    let u := M cIdx
    if L.dag.isTerminal u = true then u
    else
      let w := L.owner u
      let pIdx := (unpackPair hk (rem (d w))).1
      let b := boolVecOfFin (kpDim k) pIdx cIdx
      L.dag.next u (bitOfProfile b)

/-- Computable symbolic compiler from protocol light form `L` to a `{THR^{k+1}_2}` circuit
(`KP '20 Theorems 21 & 23`). Zero `Finset.powerset` materialization and zero `Classical.choice`. -/
def compileProtocolLightToThrCircuit (k n : Nat) (hk : 1 ≤ k)
    (L : DagProtocolLight k (Fin n × Bool)) : ThrCircuit k n where
  dag :=
    { numNodes := kpNumStates L
      numNodes_pos := kpNumStates_pos L
      start := packTapeState L ⟨0, Nat.zero_lt_succ _⟩ (fun _ => L.dag.start) (fun _ => true)
      isTerminal := fun v => decide (kpDepthBound L ≤ (unpackTapeState L v).1.val)
      next := fun v j =>
        let st := unpackTapeState L v
        if hlt : st.1.val < kpDepthBound L then
          let al := aliveIndices (kpPairCount k) st.2.2
          if hbig : k + 1 ≤ al.length then
            let cand := al[j.val]'(Nat.lt_of_lt_of_le j.isLt hbig)
            packTapeState L st.1 st.2.1 (fun i => if i = cand then false else st.2.2 i)
          else
            packTapeState L ⟨st.1.val + 1, by omega⟩ (stepArray L hk st.2.1 st.2.2) (fun _ => true)
        else v
      depthBound := kpDepthBound L * (kpPairCount k + 1)
      fwdRank := fun v =>
        let st := unpackTapeState L v
        if st.1.val < kpDepthBound L then
          st.1.val * (kpPairCount k + 1) +
            (kpPairCount k - (aliveIndices (kpPairCount k) st.2.2).length)
        else
          kpDepthBound L * (kpPairCount k + 1)
      fwdRank_start := by
        dsimp only
        rw [unpackTapeState_packTapeState]
        dsimp only
        by_cases hpos : 0 < kpDepthBound L
        · simp [hpos, aliveIndices_allTrue_length]
        · have hz : kpDepthBound L = 0 := by omega
          simp [hz]
      fwdRank_le := fun v => by
        dsimp only
        split <;> rename_i hlt
        · have hle : kpPairCount k - (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length <
              kpPairCount k + 1 := by omega
          have hd : (unpackTapeState L v).1.val + 1 ≤ kpDepthBound L := hlt
          exact Nat.le_of_lt (calc (unpackTapeState L v).1.val * (kpPairCount k + 1) +
                (kpPairCount k - (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length)
              < (unpackTapeState L v).1.val * (kpPairCount k + 1) + (kpPairCount k + 1) :=
                Nat.add_lt_add_left hle _
            _ = ((unpackTapeState L v).1.val + 1) * (kpPairCount k + 1) := by rw [Nat.succ_mul]
            _ ≤ kpDepthBound L * (kpPairCount k + 1) := Nat.mul_le_mul_right _ hd)
        · exact Nat.le_refl _
      acyclic := fun v hf j => by
        dsimp only at hf ⊢
        rw [decide_eq_false_iff_not] at hf
        have hlt : (unpackTapeState L v).1.val < kpDepthBound L := by omega
        simp only [hlt, ↓reduceDIte, ↓reduceIte]
        by_cases hbig : k + 1 ≤ (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length
        · simp only [hbig, ↓reduceDIte, unpackTapeState_packTapeState, hlt, ↓reduceIte]
          let al := aliveIndices (kpPairCount k) (unpackTapeState L v).2.2
          let cand := al[j.val]'(Nat.lt_of_lt_of_le j.isLt hbig)
          have hmem : cand ∈ al := List.getElem_mem _
          have halive : (unpackTapeState L v).2.2 cand = true := mem_aliveIndices_iff.mp hmem
          have hdec := aliveIndices_flipFalse_length (unpackTapeState L v).2.2 halive
          have hleB : (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length ≤
              kpPairCount k := aliveIndices_length_le _ _
          have hpos : 1 ≤ (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length := by
            omega
          change (unpackTapeState L v).1.val * (kpPairCount k + 1) +
              (kpPairCount k - (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length) + 1 ≤
              (unpackTapeState L v).1.val * (kpPairCount k + 1) +
                (kpPairCount k - (aliveIndices (kpPairCount k)
                  (fun i => if i = cand then false else (unpackTapeState L v).2.2 i)).length)
          omega
        · simp only [hbig, ↓reduceDIte, unpackTapeState_packTapeState, aliveIndices_allTrue_length]
          have hleB : (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length ≤ kpPairCount k :=
            aliveIndices_length_le _ _
          have hsucc : (unpackTapeState L v).1.val * (kpPairCount k + 1) +
              (kpPairCount k - (aliveIndices (kpPairCount k) (unpackTapeState L v).2.2).length) + 1 ≤
              ((unpackTapeState L v).1.val + 1) * (kpPairCount k + 1) := by
            rw [Nat.succ_mul]; omega
          split
          · simpa using hsucc
          · have heq : (unpackTapeState L v).1.val + 1 = kpDepthBound L := by omega
            simpa [heq] using hsucc }
  leafLit := fun v =>
    let st := unpackTapeState L v
    let u := st.2.1 (packVec k k (fun i => i))
    if L.dag.isTerminal u = true then L.output u else ((L.output u).1, false)

/-- Exact depth, size, and `O_k(size(π)^{k^k + 1})` polynomial size bounds for
`compileProtocolLightToThrCircuit`. -/
theorem compileProtocolLightToThrCircuit_depth_size (k n : Nat) (hk : 1 ≤ k)
    (L : DagProtocolLight k (Fin n × Bool)) :
    (compileProtocolLightToThrCircuit k n hk L).depth =
      kpDepthBound L * (kpPairCount k + 1) ∧
    (compileProtocolLightToThrCircuit k n hk L).size =
      (kpDepthBound L + 1) * (L.dag.numNodes ^ (k ^ k)) * (2 ^ kpPairCount k) ∧
    (compileProtocolLightToThrCircuit k n hk L).size ≤
      2 * (2 ^ kpPairCount k) * L.dag.numNodes ^ (k ^ k + 1) := by
  refine ⟨rfl, ?_, ?_⟩
  · change kpNumStates L = _
    dsimp only [kpNumStates, kpArrayCount, kpMaskCount, kpDim]
    rw [Nat.mul_assoc]
  · change kpNumStates L ≤ _
    dsimp only [kpNumStates, kpArrayCount, kpMaskCount, kpDim]
    have hD : kpDepthBound L ≤ L.dag.numNodes := min_le_right _ _
    have hpos : 1 ≤ L.dag.numNodes := L.dag.numNodes_pos
    have hD2 : kpDepthBound L + 1 ≤ 2 * L.dag.numNodes := by omega
    calc (kpDepthBound L + 1) * (L.dag.numNodes ^ (k ^ k) * 2 ^ kpPairCount k)
        ≤ (2 * L.dag.numNodes) * (L.dag.numNodes ^ (k ^ k) * 2 ^ kpPairCount k) :=
          Nat.mul_le_mul_right _ hD2
      _ = 2 * 2 ^ kpPairCount k * (L.dag.numNodes ^ (k ^ k) * L.dag.numNodes) := by ring
      _ = 2 * 2 ^ kpPairCount k * L.dag.numNodes ^ (k ^ k + 1) := by rw [Nat.pow_succ]

/-- `compileProtocolLightToThrCircuit` preserves `mode`-validity (`IsMonotone` when `mode = .qk`). -/
theorem compileProtocolLightToThrCircuit_validFor {mode : GameMode} {k n : Nat} (hk : 1 ≤ k)
    (L : DagProtocolLight k (Fin n × Bool))
    (hL : ∀ t : Fin L.dag.numNodes, L.dag.isTerminal t = true →
      match mode with | .qk => (L.output t).2 = false | .rk => True) :
    (compileProtocolLightToThrCircuit k n hk L).ValidFor mode := by
  cases mode with
  | rk => trivial
  | qk =>
      intro v _
      dsimp only [compileProtocolLightToThrCircuit]
      split <;> rename_i ht
      · exact hL _ ht
      · rfl

/-- Strong `[k]^k`-array completeness (`KP '20 Section 6`): `g(z)` determines that `z` is
`i`-compatible with `M[c]` whenever `c_i = g(z)`. -/
def StrongComplete {k n : Nat} {π : DagProtocol k (Assignment n) (Fin n × Bool)}
    (M : Fin (kpDim k) → Fin π.light.dag.numNodes)
    (Z : Assignment n → Prop) (g : (z : Assignment n) → Z z → Fin k) : Prop :=
  ∀ (c : Fin k → Fin k) (i : Fin k) (z : Assignment n) (hz : Z z),
    c i = g z hz → π.NodeCompat i z (M (packVec k k c))

/-- **`Lemma 22` (`complete_lemma_2`):**
if a `[k]^k`-array `M` of terminals is strongly complete for `Z ⊆ f⁻¹(0)`, then the output at
the diagonal terminal `M[0, 1, ..., k-1]` is valid for every `z ∈ Z`. -/
theorem lemma22_complete_array_terminal {mode : GameMode} {k n : Nat}
    {π : DagProtocol k (Assignment n) (Fin n × Bool)} {f : Assignment n → Bool}
    (hstrong : DagProtocol.StronglyComputesGame mode π f)
    {Z : Assignment n → Prop} (hZf : ∀ z, Z z → f z = false)
    {M : Fin (kpDim k) → Fin π.light.dag.numNodes}
    (hMT : π.light.dag.isTerminal (M (packVec k k (fun i => i))) = true)
    {g : (z : Assignment n) → Z z → Fin k} (hcompl : StrongComplete M Z g) :
    ∀ z, Z z →
      DagProtocol.LitAnswerOk mode (π.light.output (M (packVec k k (fun i => i)))) z := by
  intro z hz
  have hnc : π.NodeCompat (g z hz) z (M (packVec k k (fun i => i))) :=
    hcompl (fun i => i) (g z hz) z hz rfl
  exact hstrong.2 _ hMT z (hZf z hz) (g z hz) hnc

/-- **`Invariant 2` (`StrongInvariant`):**
array `M` is `h`-low at every `[k]^k` entry and strongly complete for `Z ⊆ f⁻¹(0)`. -/
def StrongInvariant {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n × Bool))
    (f : Assignment n → Bool) (h : Nat)
    (M : Fin (kpDim k) → Fin π.light.dag.numNodes) (Z : Assignment n → Prop) : Prop :=
  (∀ z, Z z → f z = false) ∧
  (∀ c : Fin (kpDim k), π.light.dag.IsHLow h (M c)) ∧
  ∃ g : (z : Assignment n) → Z z → Fin k, StrongComplete M Z g

section EffectiveSound
open scoped Classical

private theorem evalNode_false_of_strongInvariant {mode : GameMode} {k n : Nat}
    (hk : 1 ≤ k) (π : DagProtocol k (Assignment n) (Fin n × Bool))
    (f : Assignment n → Bool) (hstrong : DagProtocol.StronglyComputesGame mode π f) :
    ∀ (rem h : Nat) (hh : h + rem = kpDepthBound π.light)
      (M : Fin (kpDim k) → Fin π.light.dag.numNodes) (Z : Assignment n → Prop),
        StrongInvariant π f h M Z →
        ∀ z, Z z →
          (compileProtocolLightToThrCircuit k n hk π.light).evalNode
            (packTapeState π.light ⟨h, by omega⟩ M (fun _ => true)) z = false
  | 0, h, hh, M, Z, ⟨hZf, hM, g, hcompl⟩, z, hz => by
      let C := compileProtocolLightToThrCircuit k n hk π.light
      let v := packTapeState π.light ⟨h, by omega⟩ M (fun _ => true)
      have hterm : C.dag.isTerminal v = true := by
        dsimp only [C, compileProtocolLightToThrCircuit, v]
        rw [unpackTapeState_packTapeState]
        simp [show kpDepthBound π.light ≤ h by omega]
      rw [C.evalNode_terminal hterm]
      have hMT : π.light.dag.isTerminal (M (packVec k k (fun i => i))) = true :=
        OrderedDAG.isHLow_terminal_of_le (t := 2) (by decide) π.light.dag
          (show kpDepthBound π.light ≤ h by omega)
          (hM (packVec k k (fun i => i)))
      have hlit : C.leafLit v = π.light.output (M (packVec k k (fun i => i))) := by
        dsimp only [C, compileProtocolLightToThrCircuit, v]
        rw [unpackTapeState_packTapeState]
        simp [hMT]
      rw [hlit]
      have hok := lemma22_complete_array_terminal hstrong hZf hMT hcompl z hz
      exact (litEval_eq_false_iff _ _).mpr hok.2
  | rem' + 1, h, hh, M, Z_base, ⟨hZf, hM, g, hcompl⟩, z, hz => by
      let C := compileProtocolLightToThrCircuit k n hk π.light
      let hfin : Fin (kpDepthBound π.light + 1) := ⟨h, by omega⟩
      have hstep : ∀ (m : Nat) (alive : Fin (kpPairCount k) → Bool),
          (aliveIndices (kpPairCount k) alive).length = m →
          ∀ (Z_cur : Assignment n → Prop) (hsub : ∀ z, Z_cur z → Z_base z),
            (∀ (z : Assignment n) (hz : Z_cur z),
              alive (packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) z))
                (g z (hsub z hz))) = true) →
            ∀ z, Z_cur z → C.evalNode (packTapeState π.light hfin M alive) z = false := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
            intro alive hm Z_cur hsub halive z hz
            let s := packTapeState π.light hfin M alive
            have hnt : C.dag.isTerminal s = false := by
              dsimp only [C, compileProtocolLightToThrCircuit, s]
              rw [unpackTapeState_packTapeState]
              simp only [decide_eq_false_iff_not, not_le]
              dsimp only [hfin]
              omega
            rw [C.evalNode_nonterminal hnt]
            by_cases hbig : k + 1 ≤ (aliveIndices (kpPairCount k) alive).length
            · let al := aliveIndices (kpPairCount k) alive
              let cand : Fin (k + 1) → Fin (kpPairCount k) := fun j =>
                al[j.val]'(Nat.lt_of_lt_of_le j.isLt hbig)
              have hcand_inj : Function.Injective cand := by
                intro j₁ j₂ heq
                have hnd := aliveIndices_nodup (kpPairCount k) alive
                have heq' := (List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨j₁.val, Nat.lt_of_lt_of_le j₁.isLt hbig⟩)
                  (a₂ := ⟨j₂.val, Nat.lt_of_lt_of_le j₂.isLt hbig⟩) heq
                exact Fin.ext (by simpa using congrArg Fin.val heq')
              apply thrKp1_2_eq_false_of_false_card
              let myPair := packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) z))
                (g z (hsub z hz))
              let avoid := Finset.univ.filter (fun j : Fin (k + 1) => myPair ≠ cand j)
              have havoid_sub : avoid ⊆ Finset.univ.filter (fun j : Fin (k + 1) =>
                  C.evalNode (C.dag.next s j) z = false) := by
                intro j hj
                simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have hnext : C.dag.next s j = packTapeState π.light hfin M
                    (fun i => if i = cand j then false else alive i) := by
                  have hlt : hfin.val < kpDepthBound π.light := by dsimp only [hfin]; omega
                  simp only [C, compileProtocolLightToThrCircuit, s,
                    unpackTapeState_packTapeState, hlt, ↓reduceDIte, hbig]
                  rfl
                rw [hnext]
                have hmem : cand j ∈ al := List.getElem_mem _
                have halive_cand : alive (cand j) = true := mem_aliveIndices_iff.mp hmem
                have hlen_dec := aliveIndices_flipFalse_length alive halive_cand
                have hm_lt : (aliveIndices (kpPairCount k)
                    (fun i => if i = cand j then false else alive i)).length < m := by
                  rw [← hm]; omega
                let Z_j : Assignment n → Prop := fun y => ∃ hy : Z_cur y,
                  packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                    (g y (hsub y hy)) ≠ cand j
                have hsub_j : ∀ y, Z_j y → Z_base y := fun y ⟨hy, _⟩ => hsub y hy
                have halive_j : ∀ (y : Assignment n) (hy : Z_j y),
                    (fun i => if i = cand j then false else alive i)
                      (packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                        (g y (hsub_j y hy))) = true := by
                  rintro y ⟨hy, hne⟩
                  simp only [hne, ↓reduceIte]
                  exact halive y hy
                exact ih _ hm_lt _ rfl Z_j hsub_j halive_j z ⟨hz, hj⟩
              have hcomp : Finset.univ \ avoid ⊆
                  Finset.univ.filter (fun j : Fin (k + 1) => cand j = myPair) := by
                intro j hj
                simp only [Finset.mem_sdiff, Finset.mem_univ, avoid, Finset.mem_filter, true_and,
                  not_not] at hj ⊢
                exact hj.symm
              have hhit : (Finset.univ.filter (fun j : Fin (k + 1) => cand j = myPair)).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro j₁ hj₁ j₂ hj₂
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                exact hcand_inj (hj₁.trans hj₂.symm)
              have hsdiff : (Finset.univ \ avoid).card = k + 1 - avoid.card := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin]
              have hle_avoid : k ≤ avoid.card := by
                have h1 := Finset.card_le_card hcomp
                omega
              exact Nat.le_trans hle_avoid (Finset.card_le_card havoid_sub)
            · have hle_k : (aliveIndices (kpPairCount k) alive).length ≤ k := by omega
              let al := aliveIndices (kpPairCount k) alive
              let rem : Fin k → Fin (kpPairCount k) := fun r => al.getD r.val ⟨0, kpPairCount_pos hk⟩
              let M' := stepArray π.light hk M alive
              have hM' : ∀ dIdx, π.light.dag.IsHLow (h + 1) (M' dIdx) := by
                intro dIdx
                dsimp only [M', stepArray]
                let c : Fin k → Fin k := fun t => (unpackPair hk (rem ((unpackVec k hk k dIdx) t))).2
                have hu := hM (packVec k k c)
                split <;> rename_i ht
                · exact ⟨hu.1, Or.inl ht⟩
                · exact π.light.dag.isHLow_step hu (Bool.eq_false_iff.mpr ht) _
              have hg' : ∃ g' : (y : Assignment n) → Z_cur y → Fin k,
                  StrongComplete M' Z_cur g' := by
                have hslot : ∀ (y : Assignment n) (hy : Z_cur y), ∃ r : Fin k,
                    rem r = packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                      (g y (hsub y hy)) := by
                  intro y hy
                  have hmem : packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                      (g y (hsub y hy)) ∈ al :=
                    mem_aliveIndices_iff.mpr (halive y hy)
                  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
                  have hk_lt : idx < k := Nat.lt_of_lt_of_le hidx_lt hle_k
                  refine ⟨⟨idx, hk_lt⟩, ?_⟩
                  dsimp only [rem]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
                    Option.getD_some]
                  exact hidx_eq
                let g' : (y : Assignment n) → Z_cur y → Fin k := fun y hy => (hslot y hy).choose
                refine ⟨g', fun d i y hy hdi => ?_⟩
                have hrem_y : rem (d i) =
                    packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                      (g y (hsub y hy)) := by
                  rw [hdi]; exact (hslot y hy).choose_spec
                let c : Fin k → Fin k := fun t => (unpackPair hk (rem (d t))).2
                let cIdx := packVec k k c
                have hci : c i = g y (hsub y hy) := by
                  dsimp only [c]
                  rw [hrem_y, unpackPair_packPair hk]
                have hnc := hcompl c i y (hsub y hy) hci
                dsimp only [M', stepArray]
                rw [unpackVec_packVec k hk k d]
                split <;> rename_i ht
                · exact hnc
                · have htf : π.light.dag.isTerminal (M cIdx) = false := Bool.eq_false_iff.mpr ht
                  obtain ⟨q, hpc, hend⟩ := hnc
                  let w := π.light.owner (M cIdx)
                  let pIdx := (unpackPair hk (rem (d w))).1
                  let edge := bitOfProfile (boolVecOfFin (kpDim k) pIdx cIdx)
                  refine ⟨q ++ [edge], (π.pathCompat_append i y π.light.dag.start q [edge]).mpr
                    ⟨hpc, ?_⟩, ?_⟩
                  · rw [hend]
                    refine ⟨htf, fun ho => ?_, trivial⟩
                    have hwi : w = i := ho
                    have hrem_w : rem (d w) =
                        packPair (finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y))
                          (g y (hsub y hy)) := by
                      rw [hwi]; exact hrem_y
                    have hpIdx : pIdx = finOfBoolVec (kpDim k) (fun c => commProfile π (M c) y) := by
                      dsimp only [pIdx]
                      rw [hrem_w, unpackPair_packPair hk]
                    have hbit_eq : boolVecOfFin (kpDim k) pIdx cIdx =
                        commProfile π (M cIdx) y := by
                      rw [hpIdx, boolVecOfFin_finOfBoolVec]
                    dsimp only [edge, bitOfProfile]
                    rw [hbit_eq]
                    rcases hcv : π.comm (M cIdx) y with ⟨bv, hbv⟩
                    have hcp : commProfile π (M cIdx) y = (bv == 1) := by
                      simp [commProfile, htf, hcv]
                    rw [hcp]
                    rcases bv with _ | _ | bv
                    · rfl
                    · rfl
                    · omega
                  · rw [π.light.dag.endpoint_append, hend]
                    rfl
              obtain ⟨g', hcompl'⟩ := hg'
              have hinv' : StrongInvariant π f (h + 1) M' Z_cur :=
                ⟨fun y hy => hZf y (hsub y hy), hM', g', hcompl'⟩
              have hev' := evalNode_false_of_strongInvariant hk π f hstrong rem' (h + 1)
                (by omega) M' Z_cur hinv' z hz
              apply thrKp1_2_eq_false_of_false_card
              have hall : Finset.univ ⊆ Finset.univ.filter (fun j : Fin (k + 1) =>
                  C.evalNode (C.dag.next s j) z = false) := by
                intro j _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hnext : C.dag.next s j = packTapeState π.light ⟨h + 1, by omega⟩ M'
                    (fun _ => true) := by
                  have hlt : hfin.val < kpDepthBound π.light := by dsimp only [hfin]; omega
                  simp only [C, compileProtocolLightToThrCircuit, s,
                    unpackTapeState_packTapeState, hlt, ↓reduceDIte, hbig]
                  rfl
                rw [hnext]
                exact hev'
              have hcard := Finset.card_le_card hall
              rw [Finset.card_univ, Fintype.card_fin] at hcard
              omega
      exact hstep _ (fun _ => true) rfl Z_base (fun _ h => h) (fun _ _ => rfl) z hz

end EffectiveSound

/-- Soundness of `compileProtocolLightToThrCircuit` under `StronglyComputesGame mode π f`:
the compiled circuit lower-bounds `f` (`C ≤ f`) and preserves `ValidFor mode`. -/
theorem compileProtocolLightToThrCircuit_sound {mode : GameMode} {k n : Nat} (hk : 1 ≤ k)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool}
    (hstrong : DagProtocol.StronglyComputesGame mode π f) :
    (compileProtocolLightToThrCircuit k n hk π.light).ValidFor mode ∧
    (compileProtocolLightToThrCircuit k n hk π.light).LowerBounds f := by
  refine ⟨compileProtocolLightToThrCircuit_validFor hk π.light hstrong.1, fun z hfz => ?_⟩
  let M₀ : Fin (kpDim k) → Fin π.light.dag.numNodes := fun _ => π.light.dag.start
  have hM₀ : ∀ c : Fin (kpDim k), π.light.dag.IsHLow 0 (M₀ c) := fun _ => π.light.dag.isHLow_zero
  let g₀ : (y : Assignment n) → f y = false → Fin k := fun _ _ => ⟨0, hk⟩
  have hcompl₀ : StrongComplete M₀ (fun y => f y = false) g₀ := fun c i y _ _ =>
    ⟨[], trivial, rfl⟩
  have hinv₀ : StrongInvariant π f 0 M₀ (fun y => f y = false) :=
    ⟨fun _ h => h, hM₀, g₀, hcompl₀⟩
  exact evalNode_false_of_strongInvariant hk π f hstrong (kpDepthBound π.light) 0 (by simp)
    M₀ (fun y => f y = false) hinv₀ z hfz

/-- **`Theorem 21` (`theorem21_effective_qk_protocol_to_circuit`):**
given any protocol `π` strongly computing the `Q_k`-game for `f` (`k ≥ 1`),
`compileProtocolLightToThrCircuit k n hk π.light` deterministically constructs a monotone
`{THR^{k+1}_2}` circuit `C ≤ f` of depth `O_k(depth(π))` and polynomial size `O_k(size(π)^{k^k + 1})`. -/
theorem theorem21_effective_qk_protocol_to_circuit {k n : Nat} (hk : 1 ≤ k)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool}
    (hstrong : DagProtocol.StronglyComputesGame .qk π f) :
    let C := compileProtocolLightToThrCircuit k n hk π.light
    C.IsMonotone ∧ C.LowerBounds f ∧
    C.depth ≤ (kpPairCount k + 1) * min π.light.dag.depthBound π.light.dag.numNodes ∧
    C.size ≤ 2 * (2 ^ kpPairCount k) * π.light.dag.numNodes ^ (k ^ k + 1) := by
  have hsound := compileProtocolLightToThrCircuit_sound hk π hstrong
  have hds := compileProtocolLightToThrCircuit_depth_size k n hk π.light
  refine ⟨hsound.1, hsound.2, ?_, hds.2.2⟩
  rw [hds.1]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

/-- **`Theorem 23` (`theorem23_effective_rk_protocol_to_circuit`):**
given any protocol `π` strongly computing the `R_k`-game for `f` (`k ≥ 1`),
`compileProtocolLightToThrCircuit k n hk π.light` deterministically constructs a `{THR^{k+1}_2}`
literal circuit `C ≤ f` of depth `O_k(depth(π))` and polynomial size `O_k(size(π)^{k^k + 1})`. -/
theorem theorem23_effective_rk_protocol_to_circuit {k n : Nat} (hk : 1 ≤ k)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool}
    (hstrong : DagProtocol.StronglyComputesGame .rk π f) :
    let C := compileProtocolLightToThrCircuit k n hk π.light
    C.LowerBounds f ∧
    C.depth ≤ (kpPairCount k + 1) * min π.light.dag.depthBound π.light.dag.numNodes ∧
    C.size ≤ 2 * (2 ^ kpPairCount k) * π.light.dag.numNodes ^ (k ^ k + 1) := by
  have hsound := compileProtocolLightToThrCircuit_sound hk π hstrong
  have hds := compileProtocolLightToThrCircuit_depth_size k n hk π.light
  refine ⟨hsound.2, ?_, hds.2.2⟩
  rw [hds.1]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

end PNP.KP20MultipartyKWThresholdEquivTheorem