/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KSSRegularArithmeticFormulaCore

/-!
# Cutting a Regular Formula into a Depth-4 `ΣΠ^{[a]}ΣΠ^{[t]}` Circuit

This module proves the structural reduction behind the Kayal–Saha–Saptharishi lower bound for
regular arithmetic formulas (*STOC 2014*, pp. 146–153, `doi:10.1145/2591796.2591847`): a formula
with alternating layers of uniform fan-in can be cut below any block, and expanding the part
above the cut writes the output as an exact `ΣΠΣΠ` circuit whose factors are the subformulas at
the cut.

1. **Algebra of depth-4 circuits (Section 1).** For the `SigmaPiSigmaPi` circuits of
   `PNP.ShiftedPartialDerivativesCore`, `circOne`, `circMul`, `circSmul`, `circAdd`,
   `circProdFin` and `circSumFin` realize `1`, products, scalar multiples, sums, finite products
   and weighted finite sums. Each comes with exact evaluation and size identities (sizes multiply
   under products and add under sums), and preserves the `ΣΠ^{[a]}ΣΠ^{[t]}` bounds with product
   fan-ins adding under products.
2. **The cut theorem (Section 2).** For a layer profile `P` and blocks `j ≤ c ≤ depth`, write
   `W(j, i) = ∏_{j ≤ k < i} prodFan k` and
   `cutSize P j c = ∏_{j ≤ i < c} sumFan i ^ W(j, i)`. `exists_cut_depth4` proves that every
   formula conforming to `P` from block `j` computes the same polynomial as a `ΣΠΣΠ` circuit of
   top fan-in at most `cutSize P j c`, product fan-in at most `cutFanin P j c = W(j, c)`, and
   bottom degree at most `profDeg P c`. The factors of the circuit are exactly the subformulas
   at block `c`.
3. **Degree-sum form and top fan-in versus size (Section 3).** Because
   `cutFanin P j c · profDeg P c = profDeg P j` (`cutFanin_mul_profDeg`), the cut circuit also
   satisfies the degree-sum bound `HasDegSumBounds (profDeg P j) (profDeg P c)`
   (`exists_cut_depth4_degSum`), the hypothesis of the library's homogeneous depth-4 bounds.
   Its top fan-in is at most `s ^ W(0, c)` for the size `s` of the formula
   (`cutSize_le_leafCount_pow`). This is the KSS estimate `s^{O(D / t)}` for formal degree `D` and
   bottom degree `t`.

## Comparison with general formulas

For a general (homogeneous) formula, the Hrubeš–Yehudayoff decomposition of
`PNP.HomogeneousFormulaDecompCore` and the depth reductions behind
`PNP.FLMSTavenasOptimalityAndChasm` find a cut only up to constant factors in degree. They pay for
this with an extra logarithmic factor in the number of product gates. In a regular formula every
node of a layer has the same formal degree, so the cut below block `c` is exact: every factor has
formal degree exactly `profDeg P c` and every product gate has exactly `W(0, c)` factors. The
refined count `cutSize` (rather than `s ^ W(0, c)`) also records that block `i` contributes only
`W(0, i)` copies of `log sumFan i`. The next module in this chain exploits this when it combines
the cuts at all blocks.
-/

namespace PNP.KSSFormulaToDepth4ReductionCore

open scoped BigOperators
open PNP.ShiftedPartialDerivativesCore
open PNP.KSSRegularArithmeticFormulaCore
open PNP.KSSRegularArithmeticFormulaCore.AFormula

variable {F : Type} {N : Nat}

/-! ## Section 1: Algebra of depth-4 circuits -/

/-- The product of two product gates: multiply the scalars and concatenate the factor lists. -/
def gateMul [CommSemiring F] (G H : SPSPGate F N) : SPSPGate F N :=
  ⟨G.coeff * H.coeff, G.factors ++ H.factors⟩

/-- The product gate `gateMul G H` computes `eval G · eval H`. -/
theorem gateMul_eval [CommSemiring F] (G H : SPSPGate F N) :
    (gateMul G H).eval = G.eval * H.eval := by
  simp only [gateMul, SPSPGate.eval, map_mul, List.prod_append]
  ring

/-- All pairwise products of the gates of two lists, as a list. -/
def mulGates [CommSemiring F] : List (SPSPGate F N) → List (SPSPGate F N) → List (SPSPGate F N)
  | [], _ => []
  | G :: gs, hs => hs.map (gateMul G) ++ mulGates gs hs

/-- The pairwise-product list sums to the product of the sums. -/
theorem mulGates_eval [CommSemiring F] :
    ∀ gs hs : List (SPSPGate F N),
      ((mulGates gs hs).map SPSPGate.eval).sum =
        (gs.map SPSPGate.eval).sum * (hs.map SPSPGate.eval).sum
  | [], hs => by simp [mulGates]
  | G :: gs, hs => by
      simp only [mulGates, List.map_append, List.sum_append, List.map_map, List.map_cons,
        List.sum_cons, mulGates_eval gs hs, add_mul]
      congr 1
      rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun H _ => gateMul_eval G H

/-- The pairwise-product list has `|gs| · |hs|` gates. -/
theorem mulGates_length [CommSemiring F] :
    ∀ gs hs : List (SPSPGate F N), (mulGates gs hs).length = gs.length * hs.length
  | [], hs => by simp [mulGates]
  | G :: gs, hs => by
      simp only [mulGates, List.length_append, List.length_map, mulGates_length gs hs,
        List.length_cons]
      ring

/-- Every gate of a pairwise-product list is a product of a gate of each list. -/
theorem mem_mulGates [CommSemiring F] :
    ∀ {gs hs : List (SPSPGate F N)} {K : SPSPGate F N}, K ∈ mulGates gs hs →
      ∃ G ∈ gs, ∃ H ∈ hs, K = gateMul G H
  | [], hs, K, hK => by simp [mulGates] at hK
  | G :: gs, hs, K, hK => by
      simp only [mulGates, List.mem_append, List.mem_map] at hK
      rcases hK with ⟨H, hH, rfl⟩ | hK
      · exact ⟨G, by simp, H, hH, rfl⟩
      · obtain ⟨G', hG', H, hH, rfl⟩ := mem_mulGates hK
        exact ⟨G', by simp [hG'], H, hH, rfl⟩

/-- The constant circuit `1`: a single empty product gate. -/
def circOne [CommSemiring F] : SigmaPiSigmaPi F N := ⟨[⟨1, []⟩]⟩

/-- The product of two depth-4 circuits. -/
def circMul [CommSemiring F] (C D : SigmaPiSigmaPi F N) : SigmaPiSigmaPi F N :=
  ⟨mulGates C.gates D.gates⟩

/-- The scalar multiple `c · C` of a depth-4 circuit. -/
def circSmul [CommSemiring F] (c : F) (C : SigmaPiSigmaPi F N) : SigmaPiSigmaPi F N :=
  ⟨C.gates.map fun G => ⟨c * G.coeff, G.factors⟩⟩

/-- The sum of two depth-4 circuits. -/
def circAdd [CommSemiring F] (C D : SigmaPiSigmaPi F N) : SigmaPiSigmaPi F N :=
  ⟨C.gates ++ D.gates⟩

/-- The empty circuit `0`. -/
def circZero [CommSemiring F] : SigmaPiSigmaPi F N := ⟨[]⟩

/-- `circOne` computes `1`. -/
theorem circOne_eval [CommSemiring F] : (circOne : SigmaPiSigmaPi F N).eval = 1 := by
  simp [circOne, SigmaPiSigmaPi.eval, SPSPGate.eval]

/-- `circMul` computes the product. -/
theorem circMul_eval [CommSemiring F] (C D : SigmaPiSigmaPi F N) :
    (circMul C D).eval = C.eval * D.eval :=
  mulGates_eval C.gates D.gates

/-- `circSmul` computes the scalar multiple. -/
theorem circSmul_eval [CommSemiring F] (c : F) (C : SigmaPiSigmaPi F N) :
    (circSmul c C).eval = MvPolynomial.C c * C.eval := by
  simp only [circSmul, SigmaPiSigmaPi.eval, List.map_map]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  show MvPolynomial.C (c * G.coeff) * G.factors.prod = MvPolynomial.C c * (MvPolynomial.C G.coeff *
    G.factors.prod)
  rw [map_mul, mul_assoc]

/-- `circAdd` computes the sum. -/
theorem circAdd_eval [CommSemiring F] (C D : SigmaPiSigmaPi F N) :
    (circAdd C D).eval = C.eval + D.eval := by
  simp [circAdd, SigmaPiSigmaPi.eval]

/-- `circZero` computes `0`. -/
theorem circZero_eval [CommSemiring F] : (circZero : SigmaPiSigmaPi F N).eval = 0 := by
  simp [circZero, SigmaPiSigmaPi.eval]

/-- The finite product `∏_{r < p} C r` of depth-4 circuits. -/
def circProdFin [CommSemiring F] : (p : Nat) → (Fin p → SigmaPiSigmaPi F N) → SigmaPiSigmaPi F N
  | 0, _ => circOne
  | p + 1, C => circMul (C 0) (circProdFin p fun r => C r.succ)

/-- The weighted finite sum `∑_{i < k} c_i · C i` of depth-4 circuits. -/
def circSumFin [CommSemiring F] :
    (k : Nat) → (Fin k → F) → (Fin k → SigmaPiSigmaPi F N) → SigmaPiSigmaPi F N
  | 0, _, _ => circZero
  | k + 1, c, C => circAdd (circSmul (c 0) (C 0)) (circSumFin k (fun i => c i.succ)
      fun i => C i.succ)

/-- `circProdFin` computes the product of the polynomials. -/
theorem circProdFin_eval [CommSemiring F] :
    ∀ (p : Nat) (C : Fin p → SigmaPiSigmaPi F N), (circProdFin p C).eval = ∏ r, (C r).eval
  | 0, C => by simp [circProdFin, circOne_eval]
  | p + 1, C => by
      rw [circProdFin, circMul_eval, circProdFin_eval p, Fin.prod_univ_succ]

/-- `circSumFin` computes the weighted sum of the polynomials. -/
theorem circSumFin_eval [CommSemiring F] :
    ∀ (k : Nat) (c : Fin k → F) (C : Fin k → SigmaPiSigmaPi F N),
      (circSumFin k c C).eval = ∑ i, MvPolynomial.C (c i) * (C i).eval
  | 0, c, C => by simp [circSumFin, circZero_eval]
  | k + 1, c, C => by
      rw [circSumFin, circAdd_eval, circSmul_eval, circSumFin_eval k, Fin.sum_univ_succ]

/-- Top fan-in of a product: `size (circMul C D) = size C · size D`. -/
theorem circMul_size [CommSemiring F] (C D : SigmaPiSigmaPi F N) :
    (circMul C D).size = C.size * D.size :=
  mulGates_length C.gates D.gates

/-- Top fan-in of a finite product. -/
theorem circProdFin_size [CommSemiring F] :
    ∀ (p : Nat) (C : Fin p → SigmaPiSigmaPi F N), (circProdFin p C).size = ∏ r, (C r).size
  | 0, C => by simp [circProdFin, circOne, SigmaPiSigmaPi.size]
  | p + 1, C => by
      rw [circProdFin, circMul_size, circProdFin_size p, Fin.prod_univ_succ]

/-- Top fan-in of a weighted finite sum. -/
theorem circSumFin_size [CommSemiring F] :
    ∀ (k : Nat) (c : Fin k → F) (C : Fin k → SigmaPiSigmaPi F N),
      (circSumFin k c C).size = ∑ i, (C i).size
  | 0, c, C => by simp [circSumFin, circZero, SigmaPiSigmaPi.size]
  | k + 1, c, C => by
      rw [circSumFin, Fin.sum_univ_succ, ← circSumFin_size k (fun i => c i.succ)]
      simp [circAdd, circSmul, SigmaPiSigmaPi.size]

/-- Products add product fan-ins and keep the bottom degree. -/
theorem circMul_hasBounds [CommSemiring F] {C D : SigmaPiSigmaPi F N} {a b t : Nat}
    (hC : C.HasBounds a t) (hD : D.HasBounds b t) : (circMul C D).HasBounds (a + b) t := by
  intro K hK
  obtain ⟨G, hG, H, hH, rfl⟩ := mem_mulGates hK
  refine ⟨?_, fun Q hQ => ?_⟩
  · simp only [gateMul, List.length_append]
    exact Nat.add_le_add (hC G hG).1 (hD H hH).1
  · simp only [gateMul, List.mem_append] at hQ
    rcases hQ with hQ | hQ
    · exact (hC G hG).2 Q hQ
    · exact (hD H hH).2 Q hQ

/-- A finite product of `p` circuits with product fan-in `≤ a` has product fan-in `≤ p · a`. -/
theorem circProdFin_hasBounds [CommSemiring F] {a t : Nat} :
    ∀ (p : Nat) (C : Fin p → SigmaPiSigmaPi F N), (∀ r, (C r).HasBounds a t) →
      (circProdFin p C).HasBounds (p * a) t
  | 0, C, _ => by
      intro G hG
      simp only [circProdFin, circOne, List.mem_singleton] at hG
      subst hG
      simp
  | p + 1, C, h => by
      rw [circProdFin, show (p + 1) * a = a + p * a by ring]
      exact circMul_hasBounds (h 0) (circProdFin_hasBounds p _ fun r => h r.succ)

/-- A weighted finite sum keeps the common `ΣΠ^{[a]}ΣΠ^{[t]}` bounds. -/
theorem circSumFin_hasBounds [CommSemiring F] {a t : Nat} :
    ∀ (k : Nat) (c : Fin k → F) (C : Fin k → SigmaPiSigmaPi F N), (∀ i, (C i).HasBounds a t) →
      (circSumFin k c C).HasBounds a t
  | 0, c, C, _ => by
      intro G hG
      simp [circSumFin, circZero] at hG
  | k + 1, c, C, h => by
      intro G hG
      simp only [circSumFin, circAdd, circSmul, List.mem_append, List.mem_map] at hG
      rcases hG with ⟨G', hG', rfl⟩ | hG
      · exact h 0 G' hG'
      · exact circSumFin_hasBounds k _ _ (fun i => h i.succ) G hG

/-! ## Section 2: The cut theorem -/

/-- The product fan-in of the cut below block `c`, measured from block `j`:
`W(j, c) = ∏_{j ≤ k < c} prodFan k`. -/
def cutFanin (P : RegProfile) (j c : Nat) : Nat :=
  ∏ k ∈ Finset.Ico j c, P.prodFan k

/-- The top fan-in of the cut below block `c`, measured from block `j`:
`∏_{j ≤ i < c} sumFan i ^ W(j, i)`. -/
def cutSize (P : RegProfile) (j c : Nat) : Nat :=
  ∏ i ∈ Finset.Ico j c, P.sumFan i ^ cutFanin P j i

/-- The empty cut has product fan-in `1`. -/
theorem cutFanin_self (P : RegProfile) (j : Nat) : cutFanin P j j = 1 := by
  simp [cutFanin]

/-- The empty cut has top fan-in `1`. -/
theorem cutSize_self (P : RegProfile) (j : Nat) : cutSize P j j = 1 := by
  simp [cutSize]

/-- Peeling off block `j` from the product fan-in of a cut. -/
theorem cutFanin_succ (P : RegProfile) {j c : Nat} (hjc : j < c) :
    cutFanin P j c = P.prodFan j * cutFanin P (j + 1) c := by
  unfold cutFanin
  rw [Finset.prod_eq_prod_Ico_succ_bot hjc]

/-- Peeling off block `j` from the top fan-in of a cut:
`cutSize P j c = sumFan j · (cutSize P (j + 1) c) ^ prodFan j`. -/
theorem cutSize_succ (P : RegProfile) {j c : Nat} (hjc : j < c) :
    cutSize P j c = P.sumFan j * cutSize P (j + 1) c ^ P.prodFan j := by
  unfold cutSize
  rw [Finset.prod_eq_prod_Ico_succ_bot hjc, cutFanin_self, pow_one, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  rw [cutFanin_succ P (by omega : j < i), pow_mul, ← pow_mul, ← pow_mul, mul_comm]

/-- `cutFanin P j c · profDeg P c = profDeg P j` for `j ≤ c ≤ depth`. -/
theorem cutFanin_mul_profDeg (P : RegProfile) {j c : Nat} (hjc : j ≤ c) (hc : c ≤ P.depth) :
    cutFanin P j c * P.profDeg c = P.profDeg j := by
  unfold cutFanin RegProfile.profDeg
  exact Finset.prod_Ico_consecutive _ hjc hc

/-- **KSS cut theorem (`exists_cut_depth4`).** Let `Φ` conform to the layer profile `P` from block
`j`, and let `j ≤ c ≤ depth`. Then there is a `ΣΠΣΠ` circuit computing exactly `eval Φ` with top
fan-in at most `cutSize P j c`, product fan-in at most `cutFanin P j c`, and bottom degree at most
`profDeg P c`. -/
theorem exists_cut_depth4 [CommSemiring F] {P : RegProfile} {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) :
    ∀ c, j ≤ c → c ≤ P.depth →
      ∃ C : SigmaPiSigmaPi F N, C.eval = Φ.eval ∧ C.size ≤ cutSize P j c ∧
        C.HasBounds (cutFanin P j c) (P.profDeg c) := by
  induction h with
  | bottom cf g hg =>
      intro c hjc hc
      have hceq : c = P.depth := le_antisymm hc hjc
      subst hceq
      refine ⟨singleGateCircuit _, singleGateCircuit_eval _, ?_, ?_⟩
      · simp [singleGateCircuit, SigmaPiSigmaPi.size, cutSize_self]
      · intro G hG
        simp only [singleGateCircuit, List.mem_singleton] at hG
        subst hG
        refine ⟨by simp [cutFanin_self], fun Q hQ => ?_⟩
        simp only [List.mem_singleton] at hQ
        subst hQ
        exact (Conforms.bottom cf g hg).totalDegree_eval_le_profDeg
  | block j hj cf g hg ih =>
      intro c hjc hc
      rcases Nat.eq_or_lt_of_le hjc with hjc' | hjc'
      · subst hjc'
        refine ⟨singleGateCircuit _, singleGateCircuit_eval _, ?_, ?_⟩
        · simp [singleGateCircuit, SigmaPiSigmaPi.size, cutSize_self]
        · intro G hG
          simp only [singleGateCircuit, List.mem_singleton] at hG
          subst hG
          refine ⟨by simp [cutFanin_self], fun Q hQ => ?_⟩
          simp only [List.mem_singleton] at hQ
          subst hQ
          exact (Conforms.block j hj cf g hg).totalDegree_eval_le_profDeg
      · have hex : ∀ i r, ∃ C : SigmaPiSigmaPi F N, C.eval = (g i r).eval ∧
            C.size ≤ cutSize P (j + 1) c ∧
            C.HasBounds (cutFanin P (j + 1) c) (P.profDeg c) :=
          fun i r => ih i r c (by omega) hc
        choose C hCeval hCsize hCbd using hex
        refine ⟨circSumFin _ cf fun i => circProdFin _ (C i), ?_, ?_, ?_⟩
        · rw [circSumFin_eval, AFormula.eval_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [circProdFin_eval, AFormula.eval_prod]
          simp only [hCeval]
        · rw [circSumFin_size, cutSize_succ P hjc']
          calc ∑ i, (circProdFin _ (C i)).size
              ≤ ∑ _i : Fin (P.sumFan j), cutSize P (j + 1) c ^ P.prodFan j := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [circProdFin_size]
                calc ∏ r, (C i r).size ≤ ∏ _r : Fin (P.prodFan j), cutSize P (j + 1) c :=
                      Finset.prod_le_prod fun r _ => hCsize i r
                  _ = cutSize P (j + 1) c ^ P.prodFan j := by simp
            _ = P.sumFan j * cutSize P (j + 1) c ^ P.prodFan j := by simp
        · rw [cutFanin_succ P hjc']
          exact circSumFin_hasBounds _ _ _ fun i =>
            circProdFin_hasBounds _ _ fun r => hCbd i r

/-! ## Section 3: Degree-sum form and top fan-in versus size -/

/-- A list of naturals each `≤ t` with length `≤ a` sums to at most `a · t`. -/
theorem list_sum_le_mul {l : List Nat} {a t : Nat} (hl : l.length ≤ a) (ht : ∀ x ∈ l, x ≤ t) :
    l.sum ≤ a * t := by
  calc l.sum ≤ l.length * t := by
        simpa using List.sum_le_length_nsmul l t ht
    _ ≤ a * t := Nat.mul_le_mul_right t hl

/-- **Degree-sum form of the cut.** Under the hypotheses of `exists_cut_depth4`, the cut circuit
also satisfies `HasDegSumBounds (profDeg P j) (profDeg P c)`: every factor has degree at most
`profDeg P c` and the factor degrees of every product gate sum to at most `profDeg P j`. -/
theorem exists_cut_depth4_degSum [CommSemiring F] {P : RegProfile} {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) {c : Nat} (hjc : j ≤ c) (hc : c ≤ P.depth) :
    ∃ C : SigmaPiSigmaPi F N, C.eval = Φ.eval ∧ C.size ≤ cutSize P j c ∧
      C.HasBounds (cutFanin P j c) (P.profDeg c) ∧
      C.HasDegSumBounds (P.profDeg j) (P.profDeg c) := by
  obtain ⟨C, hCe, hCs, hCb⟩ := exists_cut_depth4 h c hjc hc
  refine ⟨C, hCe, hCs, hCb, fun G hG => ⟨(hCb G hG).2, ?_⟩⟩
  rw [← cutFanin_mul_profDeg P hjc hc]
  refine list_sum_le_mul (by simpa using (hCb G hG).1) fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨Q, hQ, rfl⟩ := hx
  exact (hCb G hG).2 Q hQ

/-- The product fan-ins `W(j, i)` are monotone in `i` when every product fan-in is positive. -/
theorem cutFanin_mono (P : RegProfile) {j i c : Nat} (hji : j ≤ i) (hic : i ≤ c)
    (hp : ∀ k, j ≤ k → k < c → 0 < P.prodFan k) : cutFanin P j i ≤ cutFanin P j c := by
  unfold cutFanin
  rw [← Finset.prod_Ico_consecutive _ hji hic]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  exact hp k (by omega) hk.2

/-- **Top fan-in versus sum fan-ins:**
`cutSize P j c ≤ (∏_{j ≤ i < c} sumFan i) ^ W(j, c)` when every product fan-in is positive. -/
theorem cutSize_le_prod_pow (P : RegProfile) {j c : Nat}
    (hp : ∀ k, j ≤ k → k < c → 0 < P.prodFan k) :
    cutSize P j c ≤ (∏ i ∈ Finset.Ico j c, P.sumFan i) ^ cutFanin P j c := by
  unfold cutSize
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  have hW := cutFanin_mono P hi.1 hi.2.le hp
  have hpos : 0 < cutFanin P j i := by
    unfold cutFanin
    exact Finset.prod_pos fun k hk => by
      rw [Finset.mem_Ico] at hk
      exact hp k hk.1 (by omega)
  rcases Nat.eq_zero_or_pos (P.sumFan i) with h0 | h0
  · rw [h0, zero_pow hpos.ne']
    exact Nat.zero_le _
  · exact Nat.pow_le_pow_right h0 hW

/-- **KSS top fan-in bound (`cutSize_le_leafCount_pow`).** For a formula `Φ` conforming to `P`
from the root and computing a polynomial of positive degree, the cut below block `c ≤ depth` has
top fan-in at most `(leafCount Φ) ^ W(0, c)`, where `W(0, c) = profDeg P 0 / profDeg P c` is the
number of factors of each product gate. -/
theorem cutSize_le_leafCount_pow [CommSemiring F] {P : RegProfile} {Φ : AFormula F N}
    (h : Conforms P 0 Φ) (hdeg : 0 < Φ.eval.totalDegree) {c : Nat} (hc : c ≤ P.depth) :
    cutSize P 0 c ≤ Φ.leafCount ^ cutFanin P 0 c := by
  have hp := h.prodFan_pos_of_totalDegree_pos hdeg
  refine (cutSize_le_prod_pow P fun k hk hkc => hp k hk (by omega)).trans ?_
  refine Nat.pow_le_pow_left ?_ _
  refine le_trans ?_ (h.prod_sumFan_le_leafCount hdeg)
  rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le c) hc]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  exact h.sumFan_pos_of_totalDegree_pos hdeg k (Nat.zero_le _) hk.2

end PNP.KSSFormulaToDepth4ReductionCore
