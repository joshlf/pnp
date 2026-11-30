/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1FregeReflectionCore

/-!
# Cook–Nguyen Chapter X §3: `NC¹`-Frege Encoding Lengths & Constructive Adequacy

Proves `nc1EncodeSigma_lengths`, internal `nc1IsoCheck` soundness, node/step/CNF syntactic
validity (`nc1ValidCode`), `pktSatCNF` equivalence, and polynomial adequacy (`nc1Code_adequate`
and `nc1Code_adequate_logDepth`) for `PNP.VNC1FregeReflectionCore`.
-/

namespace PNP.VNC1FregeReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VTC0PKTReflection
open PNP.VNC1ToFregeTranslation

private theorem nc1EncodeSigma_lengths {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    ∀ p ∈ nc1LenCtx,
      (nc1EncodeSigma π α p.1).length = p.2.eval (nc1EncodeRho π) (nc1EncodeSigma π α) := by
  intro p hp
  have hclLen : (clampDAGProof π).steps.length = π.steps.length := List.length_map ..
  simp only [nc1LenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals dsimp only [sAlpha, sCPos, sCNeg, nsTop, nsBot, nsVar, nsNeg, nsAnd, nsOr, nsVarLit,
    nsAxK, nsAxS, nsAxTop, nsAxBotE, nsAxNegI, nsAxNegE, nsAxDNE, nsAxAndI, nsAxAndEL, nsAxAndER,
    nsAxOrIL, nsAxOrIR, nsAxOrE, nsMP, nsMPL, nsMPR, nsIso, nsInCnfAnd, nsClauseRoot, nsInClause,
    nvN, nvC, nvA, nvM, nc1TwoA, nc1GridLen, NumTerm.eval, NumTerm.evalLen]
  all_goals simp only [nc1EncodeSigma, nc1EncodeRho]
  · rw [List.length_ofFn]
  · dsimp only [nc1WordCPos]; rw [nc1Tab2D_length]
  · dsimp only [nc1WordCNeg]; rw [nc1Tab2D_length]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1TagWord]; rw [nc1Tab2D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1WordVarLit]; rw [nc1Tab3D_length, hclLen, Nat.two_mul]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordRule]; rw [List.length_map, List.length_range]
  · dsimp only [nc1WordMPL]; rw [nc1Tab2D_length]
  · dsimp only [nc1WordMPR]; rw [nc1Tab2D_length]
  · dsimp only [nc1WordIso]; rw [nc1Tab3D_length, Nat.two_mul, Nat.mul_assoc]
  · dsimp only [nc1WordIso]; rw [nc1Tab3D_length, Nat.two_mul, Nat.mul_assoc]
  · dsimp only [nc1WordIso]; rw [nc1Tab3D_length, Nat.two_mul, Nat.mul_assoc]
  · dsimp only [nc1WordIso]; rw [nc1Tab3D_length, Nat.two_mul, Nat.mul_assoc]
  · dsimp only [nc1WordInCnfAnd]; rw [List.length_map, List.length_range, Nat.two_mul]
  · dsimp only [nc1WordClauseRoot]; rw [nc1Tab2D_length, Nat.two_mul]
  · dsimp only [nc1WordInClause]; rw [nc1Tab2D_length, Nat.two_mul]

private theorem satSigmaB0_andListForm_iff (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ fs : List SigmaB0Form,
      satSigmaB0 ρ σ (andListForm fs) = true ↔ ∀ f ∈ fs, satSigmaB0 ρ σ f = true
  | [] => by simp [andListForm, satSigmaB0]
  | [f] => by simp [andListForm]
  | f :: g :: rest => by
      dsimp only [andListForm, satSigmaB0]
      rw [Bool.and_eq_true, satSigmaB0_andListForm_iff ρ σ (g :: rest)]
      refine ⟨fun ⟨h1, h2⟩ x hx => ?_, fun h => ⟨h f List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact h2 x hx'

private theorem satSigmaB0_orListForm_iff (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ fs : List SigmaB0Form,
      satSigmaB0 ρ σ (orListForm fs) = true ↔ ∃ f ∈ fs, satSigmaB0 ρ σ f = true
  | [] => by simp [orListForm, satSigmaB0]
  | [f] => by simp [orListForm]
  | f :: g :: rest => by
      dsimp only [orListForm, satSigmaB0]
      rw [Bool.or_eq_true, satSigmaB0_orListForm_iff ρ σ (g :: rest)]
      refine ⟨fun h => ?_, fun ⟨x, hx, h2⟩ => ?_⟩
      · rcases h with h1 | ⟨x, hx, h2⟩
        · exact ⟨f, List.mem_cons_self, h1⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, h2⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl h2
        · exact Or.inr ⟨x, hx', h2⟩

private theorem nc1Lookup_at {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {X : Nat} {p : HeapTag → Bool}
    (hX : nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p)
    {m t : Nat} (hm1 : 1 ≤ m) (hm2 : m < 2 * nc1HeapA π) (ht : t < π.steps.length) :
    OracleCircuit.lookup (nc1EncodeSigma π α X) (m * π.steps.length + t) =
      p (bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m) := by
  have hclLen : (clampDAGProof π).steps.length = π.steps.length := List.length_map ..
  have ht' : t < (clampDAGProof π).steps.length := hclLen ▸ ht
  rw [hX, ← hclLen]; dsimp only [nc1TagWord]
  rw [nc1Tab2D_lookup _ hm2 ht', decide_eq_true hm1, Bool.true_and]

private theorem nc1Lookup_varLit {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {m t v : Nat} (hm1 : 1 ≤ m) (hm2 : m < 2 * nc1HeapA π) (ht : t < π.steps.length) (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsVarLit) ((m * π.steps.length + t) * n + v) =
      decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m = .var v) := by
  have hclLen : (clampDAGProof π).steps.length = π.steps.length := List.length_map ..
  have ht' : t < (clampDAGProof π).steps.length := hclLen ▸ ht
  rw [show nc1EncodeSigma π α nsVarLit =
      nc1Tab3D (2 * nc1HeapA π) (clampDAGProof π).steps.length n fun m t v =>
        decide (1 ≤ m ∧ bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m = .var v) from rfl]
  rw [← hclLen, nc1Tab3D_lookup _ hm2 ht' hv]
  exact decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨hm1, h⟩⟩

private theorem satSigmaB0_nc1At {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (ρ : Nat → Nat) (tT mT : NumTerm) {X : Nat} {p : HeapTag → Bool}
    (hX : nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p)
    (hM : ρ nvM = π.steps.length)
    (ht1 : tT.eval ρ (nc1EncodeSigma π α) < π.steps.length)
    (hm1 : 1 ≤ mT.eval ρ (nc1EncodeSigma π α))
    (hm2 : mT.eval ρ (nc1EncodeSigma π α) < 2 * nc1HeapA π) :
    satSigmaB0 ρ (nc1EncodeSigma π α) (nc1At tT mT X) =
      p (bFormHeapTag (nc1StepForm (clampDAGProof π).steps (tT.eval ρ (nc1EncodeSigma π α))) 1
        (mT.eval ρ (nc1EncodeSigma π α))) := by
  dsimp only [nc1At, mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  rw [hM]
  exact nc1Lookup_at π α hX hm1 hm2 ht1

private theorem satSigmaB0_nc1VarLit {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (ρ : Nat → Nat) (tT mT vT : NumTerm)
    (hN : ρ nvN = n) (hM : ρ nvM = π.steps.length)
    (ht1 : tT.eval ρ (nc1EncodeSigma π α) < π.steps.length)
    (hm1 : 1 ≤ mT.eval ρ (nc1EncodeSigma π α))
    (hm2 : mT.eval ρ (nc1EncodeSigma π α) < 2 * nc1HeapA π)
    (hv : vT.eval ρ (nc1EncodeSigma π α) < n) :
    satSigmaB0 ρ (nc1EncodeSigma π α) (mem3D nsVarLit (.var nvM) (.var nvN) mT tT vT) =
      decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps (tT.eval ρ (nc1EncodeSigma π α))) 1
        (mT.eval ρ (nc1EncodeSigma π α)) = .var (vT.eval ρ (nc1EncodeSigma π α))) := by
  dsimp only [mem3D, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  rw [hN, hM]
  exact nc1Lookup_varLit π α hm1 hm2 ht1 hv

private theorem nc1Lookup_iso {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {slot t u v : Nat} (hslot : slot < 4)
    (ht : t < π.steps.length) (hu : u < 2 * nc1HeapA π) (hv : v < 2 * nc1HeapA π) :
    OracleCircuit.lookup (nc1EncodeSigma π α (nsIso slot))
        ((t * (2 * nc1HeapA π) + u) * (2 * nc1HeapA π) + v) =
      decide ((u, v) ∈ nc1StepIsoList (clampDAGProof π).steps t slot) := by
  rcases slot with _ | _ | _ | _ | slot
  · rw [show nc1EncodeSigma π α (nsIso 0) =
        nc1Tab3D π.steps.length (2 * nc1HeapA π) (2 * nc1HeapA π) fun t u v =>
          decide ((u, v) ∈ nc1StepIsoList (clampDAGProof π).steps t 0) from rfl]
    exact nc1Tab3D_lookup _ ht hu hv
  · rw [show nc1EncodeSigma π α (nsIso 1) =
        nc1Tab3D π.steps.length (2 * nc1HeapA π) (2 * nc1HeapA π) fun t u v =>
          decide ((u, v) ∈ nc1StepIsoList (clampDAGProof π).steps t 1) from rfl]
    exact nc1Tab3D_lookup _ ht hu hv
  · rw [show nc1EncodeSigma π α (nsIso 2) =
        nc1Tab3D π.steps.length (2 * nc1HeapA π) (2 * nc1HeapA π) fun t u v =>
          decide ((u, v) ∈ nc1StepIsoList (clampDAGProof π).steps t 2) from rfl]
    exact nc1Tab3D_lookup _ ht hu hv
  · rw [show nc1EncodeSigma π α (nsIso 3) =
        nc1Tab3D π.steps.length (2 * nc1HeapA π) (2 * nc1HeapA π) fun t u v =>
          decide ((u, v) ∈ nc1StepIsoList (clampDAGProof π).steps t 3) from rfl]
    exact nc1Tab3D_lookup _ ht hu hv
  · omega

private theorem nc1Lookup_rule {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {R t : Nat} (hR : R ∈ nc1RuleTags) (ht : t < π.steps.length) :
    OracleCircuit.lookup (nc1EncodeSigma π α R) t =
      nc1RuleTagBool R ((clampDAGProof π).steps.getD t (.ax .axTop)) := by
  simp only [nc1RuleTags, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [nsAxK, nsAxS, nsAxTop, nsAxBotE, nsAxNegI, nsAxNegE, nsAxDNE,
    nsAxAndI, nsAxAndEL, nsAxAndER, nsAxOrIL, nsAxOrIR, nsAxOrE, nsMP]
  all_goals (simp only [nc1EncodeSigma, nc1WordRule, OracleCircuit.lookup, List.getElem?_map,
    List.getElem?_range ht, Option.map_some, Option.getD_some]; rfl)

private theorem satSigmaB0_nc1IsImp {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (ρ : Nat → Nat) (tT mT : NumTerm) {ψ α₀ β₀ : BForm}
    (hA : ρ nvA = nc1HeapA π) (hM : ρ nvM = π.steps.length)
    (ht : tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < π.steps.length)
    (hform : nc1StepForm (clampDAGProof π).steps (tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) = ψ)
    (hmpos : 0 < mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))
    (ha_sub : (mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) + 1) *
        4 ^ (BForm.imp α₀ β₀).bDepth ≤ nc1HeapA π)
    (hmatch : bFormSubtreeMatches ψ (mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) (.imp α₀ β₀)) :
    satSigmaB0 ρ (nc1EncodeSigma π α) (nc1IsImp tT mT) = true := by
  have himp := bFormSubtreeMatches_imp_tag hmpos ha_sub hmatch
  have h4a : 4 * mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < 2 * nc1HeapA π := himp.1
  have hm2 : mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < 2 * nc1HeapA π := by omega
  have h2m2 : 2 * mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < 2 * nc1HeapA π := by omega
  dsimp only [nc1IsImp]
  rw [satSigmaB0_andListForm_iff]
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · simp only [satSigmaB0, nc1TwoA, NumTerm.eval, NumTerm.evalLen, hA]
    rw [show (numConst 4).evalLen ρ (fun X => (nc1EncodeSigma π α X).length) = 4 from
      numConst_eval ρ (nc1EncodeSigma π α) 4]
    exact decide_eq_true (by omega)
  · rw [satSigmaB0_nc1At π α ρ tT mT (p := fun t => match t with | .or => true | _ => false)
      rfl hM ht hmpos hm2]
    dsimp only [NumTerm.eval]
    change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps
        (tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))) 1
        (mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) with
      | .or => true | _ => false) = true
    rw [hform, himp.2.1]
  · have hsum : (mT.add mT).eval ρ (nc1EncodeSigma π α) =
        2 * mT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) := by
      dsimp only [NumTerm.eval, NumTerm.evalLen]; omega
    rw [satSigmaB0_nc1At π α ρ tT (.add mT mT) (p := fun t => match t with | .neg => true | _ => false)
      rfl hM ht (by rw [hsum]; omega) (by rw [hsum]; omega)]
    dsimp only [NumTerm.eval] at hsum ⊢
    change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps
        (tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))) 1
        ((mT.add mT).evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) with
      | .neg => true | _ => false) = true
    rw [hsum, hform, himp.2.2]

private theorem numTerm_evalLen_upd_false (t : NumTerm) (x v : Nat) (ρ : Nat → Nat) (L : Nat → Nat)
    (h : numTermHasVar x t = false) :
    t.evalLen (updateEnv ρ x v) L = t.evalLen ρ L := by
  induction t with
  | zero | one | len _ => rfl
  | var y =>
      dsimp only [numTermHasVar] at h
      have hy : y ≠ x := of_decide_eq_false h
      dsimp only [NumTerm.evalLen, updateEnv]; simp [hy]
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [numTermHasVar] at h
      cases ha : numTermHasVar x a <;> cases hb : numTermHasVar x b <;> simp [ha, hb] at h
      dsimp only [NumTerm.evalLen]; rw [iha ha, ihb hb]

private theorem satSigmaB0_nc1IsoCheck {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (ρ : Nat → Nat) (slot : Nat) (tT t₁T r₁T t₂T r₂T : NumTerm) {ψ φ₁ φ₂ : BForm}
    (hN : ρ nvN = n) (hA : ρ nvA = nc1HeapA π) (hM : ρ nvM = π.steps.length)
    (ht_fv : ∀ T ∈ [tT, t₁T, t₂T, r₁T, r₂T],
      numTermHasVar 14 T = false ∧ numTermHasVar 15 T = false ∧ numTermHasVar 19 T = false)
    (hslot : slot < 4)
    (ht : tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < π.steps.length)
    (ht₁ : t₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < π.steps.length)
    (ht₂ : t₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < π.steps.length)
    (hf1 : nc1StepForm (clampDAGProof π).steps (t₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) = φ₁)
    (hf2 : nc1StepForm (clampDAGProof π).steps (t₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) = φ₂)
    (hr1_pos : 0 < r₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))
    (hr2_pos : 0 < r₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))
    (ha1 : (r₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) + 1) * 4 ^ ψ.bDepth ≤ nc1HeapA π)
    (ha2 : (r₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) + 1) * 4 ^ ψ.bDepth ≤ nc1HeapA π)
    (hm1 : bFormSubtreeMatches φ₁ (r₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) ψ)
    (hm2 : bFormSubtreeMatches φ₂ (r₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) ψ)
    (hiso : nc1StepIsoList (clampDAGProof π).steps (tT.evalLen ρ (fun X => (nc1EncodeSigma π α X).length)) slot =
      bFormIsoPairs ψ (r₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))
        (r₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length))) :
    satSigmaB0 ρ (nc1EncodeSigma π α) (nc1IsoCheck slot tT t₁T r₁T t₂T r₂T) = true := by
  let L := fun X => (nc1EncodeSigma π α X).length
  let t0 := tT.evalLen ρ L
  let t1 := t₁T.evalLen ρ L
  let t2 := t₂T.evalLen ρ L
  let r1 := r₁T.evalLen ρ L
  let r2 := r₂T.evalLen ρ L
  let a := nc1HeapA π
  have hr1b := bFormIsoPairs_bound ψ hr1_pos hr2_pos ha1 ha2 (head_mem_bFormIsoPairs ψ r1 r2)
  have ht_eq : tT.evalLen ρ L = t0 := rfl
  have h1415 : ∀ T ∈ [tT, t₁T, t₂T], ∀ u v : Nat,
      T.evalLen (updateEnv (updateEnv ρ 14 u) 15 v) L = T.evalLen ρ L := fun T hT u v => by
    have hmem : T ∈ [tT, t₁T, t₂T, r₁T, r₂T] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT ⊢
      rcases hT with rfl | rfl | rfl <;> simp
    have hfv := ht_fv T hmem
    rw [numTerm_evalLen_upd_false T 15 v _ L hfv.2.1, numTerm_evalLen_upd_false T 14 u ρ L hfv.1]
  have h141519 : ∀ T ∈ [t₁T, t₂T], ∀ u v x : Nat,
      T.evalLen (updateEnv (updateEnv (updateEnv ρ 14 u) 15 v) 19 x) L = T.evalLen ρ L :=
    fun T hT u v x => by
      have hmem : T ∈ [tT, t₁T, t₂T, r₁T, r₂T] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT ⊢
        rcases hT with rfl | rfl <;> simp
      have hfv := ht_fv T hmem
      rw [numTerm_evalLen_upd_false T 19 x _ L hfv.2.2,
        numTerm_evalLen_upd_false T 15 v _ L hfv.2.1, numTerm_evalLen_upd_false T 14 u ρ L hfv.1]
  have hM1415 : ∀ u v : Nat, updateEnv (updateEnv ρ 14 u) 15 v nvM = π.steps.length := fun u v => by
    dsimp only [nvM, updateEnv]; exact hM
  have hM19 : ∀ u v x : Nat, updateEnv (updateEnv (updateEnv ρ 14 u) 15 v) 19 x nvM = π.steps.length :=
    fun u v x => by dsimp only [nvM, updateEnv]; exact hM
  have hN19 : ∀ u v x : Nat, updateEnv (updateEnv (updateEnv ρ 14 u) 15 v) 19 x nvN = n :=
    fun u v x => by dsimp only [nvN, updateEnv]; exact hN
  dsimp only [nc1IsoCheck, satSigmaB0]
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · dsimp only [mem3D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
    have hr1Lt : r₁T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < 2 * nc1HeapA π := by
      have := hr1b.2.1; change r1 < a at this; dsimp only [r1, a, L] at this; omega
    have hr2Lt : r₂T.evalLen ρ (fun X => (nc1EncodeSigma π α X).length) < 2 * nc1HeapA π := by
      have := hr1b.2.2.2; change r2 < a at this; dsimp only [r2, a, L] at this; omega
    rw [hA, ← Nat.two_mul a, nc1Lookup_iso π α hslot ht hr1Lt hr2Lt, hiso]
    exact decide_eq_true (head_mem_bFormIsoPairs ψ r1 r2)
  · have h2aOuter : nc1TwoA.eval ρ (nc1EncodeSigma π α) = 2 * a := by
      dsimp only [nc1TwoA, NumTerm.eval, NumTerm.evalLen]; rw [hA]; omega
    have h2aInner : ∀ u, nc1TwoA.eval (updateEnv ρ 14 u) (nc1EncodeSigma π α) = 2 * a := fun u => by
      dsimp only [nc1TwoA, NumTerm.eval, NumTerm.evalLen, updateEnv]
      have h2a' : ρ 2 = a := hA
      change (if nvA = 14 then u else ρ nvA) + (if nvA = 14 then u else ρ nvA) = 2 * a
      dsimp only [nvA]; simp [h2a']; omega
    rw [h2aOuter, List.all_eq_true]; intro u hu
    rw [List.all_eq_true]; intro v hv
    have huLt : u < 2 * a := List.mem_range.mp hu
    have hvLt : v < 2 * a := by
      have hv' := List.mem_range.mp hv
      rw [h2aInner] at hv'; exact hv'
    change satSigmaB0 (updateEnv (updateEnv ρ 14 u) 15 v) (nc1EncodeSigma π α)
        (SigmaB0Form.imp (mem3D (nsIso slot) nc1TwoA nc1TwoA tT (.var 14) (.var 15)) _) = true
    rw [satSigmaB0_imp]
    let ρ' := updateEnv (updateEnv ρ 14 u) 15 v
    have hmem_eval : satSigmaB0 (updateEnv (updateEnv ρ 14 u) 15 v) (nc1EncodeSigma π α)
        (mem3D (nsIso slot) nc1TwoA nc1TwoA tT (.var 14) (.var 15)) =
        decide ((u, v) ∈ bFormIsoPairs ψ r1 r2) := by
      dsimp only [mem3D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
      rw [show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA,
        show updateEnv (updateEnv ρ 14 u) 15 v 14 = u from rfl,
        show updateEnv (updateEnv ρ 14 u) 15 v 15 = v from rfl,
        ← Nat.two_mul a, h1415 tT List.mem_cons_self u v, nc1Lookup_iso π α hslot ht huLt hvLt, hiso]
    rw [hmem_eval]
    by_cases hmemUV : (u, v) ∈ bFormIsoPairs ψ r1 r2
    · rw [decide_eq_true hmemUV]; simp only [Bool.not_true, Bool.false_or]
      have hbd := bFormIsoPairs_bound ψ hr1_pos hr2_pos ha1 ha2 hmemUV
      have hstep := bFormIsoPairs_prop ψ φ₁ φ₂ hr1_pos hr2_pos ha1 ha2 hm1 hm2 hmemUV
      have ht₁' : t₁T.evalLen ρ' L < π.steps.length := by rw [h1415 t₁T (by simp) u v]; exact ht₁
      have ht₂' : t₂T.evalLen ρ' L < π.steps.length := by rw [h1415 t₂T (by simp) u v]; exact ht₂
      have hf₁' : nc1StepForm (clampDAGProof π).steps (t₁T.evalLen ρ' L) = φ₁ := by
        rw [h1415 t₁T (by simp) u v]; exact hf1
      have hf₂' : nc1StepForm (clampDAGProof π).steps (t₂T.evalLen ρ' L) = φ₂ := by
        rw [h1415 t₂T (by simp) u v]; exact hf2
      have hAt₁ : ∀ (X : Nat) (p : HeapTag → Bool) (mT : NumTerm),
          nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
          1 ≤ mT.evalLen ρ' L → mT.evalLen ρ' L < 2 * nc1HeapA π →
          satSigmaB0 ρ' (nc1EncodeSigma π α) (nc1At t₁T mT X) =
            p (bFormHeapTag φ₁ 1 (mT.evalLen ρ' L)) := fun X p mT hX hm1 hm2 => by
        rw [satSigmaB0_nc1At π α ρ' t₁T mT hX (hM1415 u v) ht₁' hm1 hm2]
        dsimp only [NumTerm.eval]; rw [hf₁']
      have hAt₂ : ∀ (X : Nat) (p : HeapTag → Bool) (mT : NumTerm),
          nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
          1 ≤ mT.evalLen ρ' L → mT.evalLen ρ' L < 2 * nc1HeapA π →
          satSigmaB0 ρ' (nc1EncodeSigma π α) (nc1At t₂T mT X) =
            p (bFormHeapTag φ₂ 1 (mT.evalLen ρ' L)) := fun X p mT hX hm1 hm2 => by
        rw [satSigmaB0_nc1At π α ρ' t₂T mT hX (hM1415 u v) ht₂' hm1 hm2]
        dsimp only [NumTerm.eval]; rw [hf₂']
      have hmem2L : 2 * u < 2 * a → 2 * v < 2 * a → (2 * u, 2 * v) ∈ bFormIsoPairs ψ r1 r2 →
          satSigmaB0 ρ' (nc1EncodeSigma π α)
            (mem3D (nsIso slot) nc1TwoA nc1TwoA tT (.add (.var 14) (.var 14)) (.add (.var 15) (.var 15))) =
            true := fun hu2 hv2 hmem' => by
        dsimp only [mem3D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA, ρ']
        have ht0' : tT.evalLen (updateEnv (updateEnv ρ 14 u) 15 v) L < π.steps.length := by
          rw [h1415 tT List.mem_cons_self u v]; exact ht
        rw [show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA,
          show updateEnv (updateEnv ρ 14 u) 15 v 14 = u from rfl,
          show updateEnv (updateEnv ρ 14 u) 15 v 15 = v from rfl,
          ← Nat.two_mul a, ← Nat.two_mul u, ← Nat.two_mul v,
          nc1Lookup_iso π α hslot ht0' hu2 hv2,
          h1415 tT List.mem_cons_self u v, hiso]
        exact decide_eq_true hmem'
      have hmem2R : 2 * u + 1 < 2 * a → 2 * v + 1 < 2 * a → (2 * u + 1, 2 * v + 1) ∈ bFormIsoPairs ψ r1 r2 →
          satSigmaB0 ρ' (nc1EncodeSigma π α)
            (mem3D (nsIso slot) nc1TwoA nc1TwoA tT
              (.add (.add (.var 14) (.var 14)) .one)
              (.add (.add (.var 15) (.var 15)) .one)) =
            true := fun hu2 hv2 hmem' => by
        dsimp only [mem3D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA, ρ']
        have ht0' : tT.evalLen (updateEnv (updateEnv ρ 14 u) 15 v) L < π.steps.length := by
          rw [h1415 tT List.mem_cons_self u v]; exact ht
        rw [show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA,
          show updateEnv (updateEnv ρ 14 u) 15 v 14 = u from rfl,
          show updateEnv (updateEnv ρ 14 u) 15 v 15 = v from rfl,
          ← Nat.two_mul a, ← Nat.two_mul u, ← Nat.two_mul v,
          nc1Lookup_iso π α hslot ht0' hu2 hv2,
          h1415 tT List.mem_cons_self u v, hiso]
        exact decide_eq_true hmem'
      rw [satSigmaB0_andListForm_iff]
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hbd.1
      · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hbd.2.2.1
      · rw [satSigmaB0_orListForm_iff]
        have hAt₁_u : ∀ (X : Nat) (p : HeapTag → Bool),
            nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
            satSigmaB0 ρ' (nc1EncodeSigma π α) (nc1At t₁T (.var 14) X) = p (bFormHeapTag φ₁ 1 u) :=
          fun X p hX => hAt₁ X p (.var 14) hX hbd.1 huLt
        have hAt₂_v : ∀ (X : Nat) (p : HeapTag → Bool),
            nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
            satSigmaB0 ρ' (nc1EncodeSigma π α) (nc1At t₂T (.var 15) X) = p (bFormHeapTag φ₂ 1 v) :=
          fun X p hX => hAt₂ X p (.var 15) hX hbd.2.2.1 hvLt
        rcases hstep with ⟨h1t, h2t⟩ | ⟨h1b, h2b⟩ | ⟨vx, h1v, h2v⟩ |
          ⟨h1n, h2n, huA, hvA, hsub⟩ | ⟨h1a, h2a, huA, hvA, hsub1, hsub2⟩ |
          ⟨h1o, h2o, huA, hvA, hsub1, hsub2⟩
        · refine ⟨_, List.mem_cons_self, ?_⟩
          simp only [satSigmaB0, Bool.and_eq_true]
          exact ⟨by rw [hAt₁_u nsTop (fun t => match t with | .top => true | _ => false) rfl, h1t],
            by rw [hAt₂_v nsTop (fun t => match t with | .top => true | _ => false) rfl, h2t]⟩
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [satSigmaB0, Bool.and_eq_true]
          exact ⟨by rw [hAt₁_u nsBot (fun t => match t with | .bot => true | _ => false) rfl, h1b],
            by rw [hAt₂_v nsBot (fun t => match t with | .bot => true | _ => false) rfl, h2b]⟩
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          rw [satSigmaB0_andListForm_iff]
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hAt₁_u nsVar (fun t => match t with | .var _ => true | _ => false) rfl, h1v]
          · rw [hAt₂_v nsVar (fun t => match t with | .var _ => true | _ => false) rfl, h2v]
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvN = n from by dsimp only [nvN, updateEnv]; exact hN,
              List.all_eq_true]
            intro x hx
            have hxLt : x < n := List.mem_range.mp hx
            have h19_1 : t₁T.evalLen (updateEnv ρ' 19 x) L < π.steps.length := by
              rw [h141519 t₁T (by simp) u v x]; exact ht₁
            have h19_2 : t₂T.evalLen (updateEnv ρ' 19 x) L < π.steps.length := by
              rw [h141519 t₂T (by simp) u v x]; exact ht₂
            have hm19_1 : 1 ≤ (NumTerm.var 14).evalLen (updateEnv ρ' 19 x) L := by
              dsimp only [NumTerm.evalLen, ρ', updateEnv]; exact hbd.1
            have hm19_1' : (NumTerm.var 14).evalLen (updateEnv ρ' 19 x) L < 2 * a := huLt
            have hm19_2 : 1 ≤ (NumTerm.var 15).evalLen (updateEnv ρ' 19 x) L := hbd.2.2.1
            have hm19_2' : (NumTerm.var 15).evalLen (updateEnv ρ' 19 x) L < 2 * a := hvLt
            have hv19 : (NumTerm.var 19).evalLen (updateEnv ρ' 19 x) L < n := hxLt
            rw [VTC0PKTReflection.satSigmaB0_iff,
              satSigmaB0_nc1VarLit π α (updateEnv ρ' 19 x) t₁T (.var 14) (.var 19)
                (hN19 u v x) (hM19 u v x) h19_1 hm19_1 hm19_1' hv19,
              satSigmaB0_nc1VarLit π α (updateEnv ρ' 19 x) t₂T (.var 15) (.var 19)
                (hN19 u v x) (hM19 u v x) h19_2 hm19_2 hm19_2' hv19]
            dsimp only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv]
            have hf1x : nc1StepForm (clampDAGProof π).steps (t₁T.evalLen (updateEnv ρ' 19 x) L) = φ₁ := by
              rw [h141519 t₁T (by simp) u v x]; exact hf1
            have hf2x : nc1StepForm (clampDAGProof π).steps (t₂T.evalLen (updateEnv ρ' 19 x) L) = φ₂ := by
              rw [h141519 t₂T (by simp) u v x]; exact hf2
            change (decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps
                (t₁T.evalLen (updateEnv ρ' 19 x) L)) 1 u = .var x) ==
              decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps
                (t₂T.evalLen (updateEnv ρ' 19 x) L)) 1 v = .var x)) = true
            rw [hf1x, hf2x, h1v, h2v]
            exact beq_self_eq_true _
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)), ?_⟩
          rw [satSigmaB0_andListForm_iff]
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl
          · rw [hAt₁_u nsNeg (fun t => match t with | .neg => true | _ => false) rfl, h1n]
          · rw [hAt₂_v nsNeg (fun t => match t with | .neg => true | _ => false) rfl, h2n]
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true huA
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true hvA
          · exact hmem2L (by omega) (by omega) hsub
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
          rw [satSigmaB0_andListForm_iff]
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hAt₁_u nsAnd (fun t => match t with | .and => true | _ => false) rfl, h1a]
          · rw [hAt₂_v nsAnd (fun t => match t with | .and => true | _ => false) rfl, h2a]
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true huA
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true hvA
          · exact hmem2L (by omega) (by omega) hsub1
          · exact hmem2R (by omega) (by omega) hsub2
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), ?_⟩
          rw [satSigmaB0_andListForm_iff]
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hAt₁_u nsOr (fun t => match t with | .or => true | _ => false) rfl, h1o]
          · rw [hAt₂_v nsOr (fun t => match t with | .or => true | _ => false) rfl, h2o]
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true huA
          · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              show updateEnv (updateEnv ρ 14 u) 15 v nvA = a from by dsimp only [nvA, updateEnv]; exact hA]
            exact decide_eq_true hvA
          · exact hmem2L (by omega) (by omega) hsub1
          · exact hmem2R (by omega) (by omega) hsub2
    · rw [decide_eq_false hmemUV]; rfl

private theorem numConst_hasNumVar (x : Nat) : ∀ k : Nat, numTermHasVar x (numConst k) = false
  | 0 | 1 => rfl
  | k + 2 => by simp only [numConst, numTermHasVar, numConst_hasNumVar x (k + 1)]; rfl

private theorem nc1Lookup_alpha {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {v : Nat} (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α sAlpha) v = α ⟨v, hv⟩ := by
  dsimp only [sAlpha]
  rw [show nc1EncodeSigma π α 0 = List.ofFn α from rfl, OracleCircuit.lookup, List.getElem?_ofFn]
  simp [hv]

private theorem nc1Lookup_cPos {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α sCPos) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true) := by
  dsimp only [sCPos, nc1EncodeSigma, nc1WordCPos]
  exact nc1Tab2D_lookup _ hi hv

private theorem nc1Lookup_cNeg {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α sCNeg) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false) := by
  dsimp only [sCNeg, nc1EncodeSigma, nc1WordCNeg]
  exact nc1Tab2D_lookup _ hi hv

private theorem nc1Lookup_mpL {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t i : Nat} (ht : t < π.steps.length) (hi : i < π.steps.length) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsMPL) (t * π.steps.length + i) =
      (match (clampDAGProof π).steps.getD t (.ax .axTop) with | .mp i0 _ _ => decide (i = i0) | _ => false) := by
  dsimp only [nsMPL, nc1EncodeSigma, nc1WordMPL]
  exact nc1Tab2D_lookup _ ht hi

private theorem nc1Lookup_mpR {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t j : Nat} (ht : t < π.steps.length) (hj : j < π.steps.length) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsMPR) (t * π.steps.length + j) =
      (match (clampDAGProof π).steps.getD t (.ax .axTop) with | .mp _ j0 _ => decide (j = j0) | _ => false) := by
  dsimp only [nsMPR, nc1EncodeSigma, nc1WordMPR]
  exact nc1Tab2D_lookup _ ht hj

private theorem nc1Lookup_inCnfAnd {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {m : Nat} (hm : m < 2 * nc1HeapA π) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsInCnfAnd) m =
      let F := cnfBalIdxForest (List.range cnf.length)
      decide (m ∈ cnfForestTopAddrs 2 F) || decide (m ∈ cnfForestAndAddrs 2 F) ||
        (cnfForestLeafAddrs 2 F).any fun p => decide (p.2 = m) := by
  dsimp only [nsInCnfAnd]
  rw [show nc1EncodeSigma π α 31 = nc1WordInCnfAnd cnf.length (nc1HeapA π) from rfl]
  dsimp only [nc1WordInCnfAnd, OracleCircuit.lookup]
  rw [List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some]

private theorem nc1Lookup_clauseRoot {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i m : Nat} (hi : i < cnf.length) (hm : m < 2 * nc1HeapA π) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsClauseRoot) (i * (2 * nc1HeapA π) + m) =
      decide ((i, m) ∈ cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range cnf.length))) := by
  dsimp only [nsClauseRoot, nc1EncodeSigma, nc1WordClauseRoot]
  exact nc1Tab2D_lookup _ hi hm

private theorem nc1Lookup_inClause {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i m : Nat} (hi : i < cnf.length) (hm : m < 2 * nc1HeapA π) :
    OracleCircuit.lookup (nc1EncodeSigma π α nsInClause) (i * (2 * nc1HeapA π) + m) =
      (cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range cnf.length))).any fun p =>
        decide (p.1 = i) && decide (m ∈ (balOrAddrs p.2 (cnf.getD i [])).1) := by
  dsimp only [nsInClause, nc1EncodeSigma, nc1WordInClause]
  exact nc1Tab2D_lookup _ hi hm

private theorem nc1HeapA_step_bound {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) {t : Nat} (ht : t < π.steps.length) :
    2 * 4 ^ (nc1StepForm (clampDAGProof π).steps t).bDepth ≤ nc1HeapA π := by
  have ht' : t < (clampDAGProof π).steps.length := by rw [clampDAGProof]; simpa using ht
  have hd : ((clampDAGProof π).steps[t]).formula.bDepth ≤ π.dagMaxDepth := by
    rw [← (clampDAGProof_bounds π).2.1]
    exact (clampDAGProof π).bDepth_le_dagMaxDepth ht'
  have hstep : nc1StepForm (clampDAGProof π).steps t = ((clampDAGProof π).steps[t]).formula := by
    dsimp only [nc1StepForm]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
  rw [hstep]
  have hpow : 4 ^ ((clampDAGProof π).steps[t]).formula.bDepth ≤ 4 ^ π.dagMaxDepth :=
    Nat.pow_le_pow_right (by decide) hd
  exact le_trans (Nat.mul_le_mul_left 2 hpow) (le_max_right 64 _)

private theorem nc1HeapA_ge_64 {φ : BForm} (π : DAGFregeProof φ) : 64 ≤ nc1HeapA π :=
  le_max_left 64 _

private theorem nc1_match_bound {a k r : Nat} (φ ψ : BForm)
    (hdepth : ψ.bDepth + k ≤ φ.bDepth) (hcoef : r + 1 ≤ 2 * 4 ^ k)
    (hfull : 2 * 4 ^ φ.bDepth ≤ a) :
    (r + 1) * 4 ^ ψ.bDepth ≤ a := by
  have hpow : 4 ^ k * 4 ^ ψ.bDepth ≤ 4 ^ φ.bDepth := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc (r + 1) * 4 ^ ψ.bDepth ≤ 2 * 4 ^ k * 4 ^ ψ.bDepth := Nat.mul_le_mul_right _ hcoef
    _ = 2 * (4 ^ k * 4 ^ ψ.bDepth) := Nat.mul_assoc _ _ _
    _ ≤ 2 * 4 ^ φ.bDepth := Nat.mul_le_mul_left 2 hpow
    _ ≤ a := hfull

private theorem nc1Code_valid_nodes {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    ∀ t < π.steps.length, ∀ m < 2 * nc1HeapA π, 0 < m →
      let ρ := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 11 m
      satSigmaB0 ρ (nc1EncodeSigma π α)
        (andListForm
          [ orListForm (nc1NodeTags.map fun X => nc1At (.var 10) (.var 11) X)
          , andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
              .neg (.and (nc1At (.var 10) (.var 11) q.1) (nc1At (.var 10) (.var 11) q.2)))
          , .imp (.le (.var nvA) (.var 11)) (nc1IsAtom (.var 10) (.var 11))
          , .imp (.lt (.var 11) (.var nvA)) (andListForm
              [ .imp (nc1At (.var 10) (.var 11) nsTop) (nc1At (.var 10) (.add (.var 11) (.var 11)) nsTop)
              , .imp (nc1At (.var 10) (.var 11) nsBot) (nc1At (.var 10) (.add (.var 11) (.var 11)) nsBot)
              , .imp (nc1At (.var 10) (.var 11) nsVar) (andListForm
                  [ nc1At (.var 10) (.add (.var 11) (.var 11)) nsVar
                  , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19))
                  , .bAll 19 (.var nvN)
                      (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19))
                        (mem3D nsVarLit (.var nvM) (.var nvN) (.add (.var 11) (.var 11))
                          (.var 10) (.var 19))) ]) ])
          , .bAll 19 (.var nvN) (.bAll 18 (.var nvN)
              (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19))
                      (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 18)))
                (.eq (.var 19) (.var 18)))) ]) = true := by
  intro t ht m hm hm0
  let ρ := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 11 m
  let φ := nc1StepForm (clampDAGProof π).steps t
  let σ := nc1EncodeSigma π α
  have hM : ρ nvM = π.steps.length := rfl
  have hN : ρ nvN = n := rfl
  have hA : ρ nvA = nc1HeapA π := rfl
  have hT : (NumTerm.var 10).eval ρ σ = t := rfl
  have hMm : (NumTerm.var 11).eval ρ σ = m := rfl
  have hclVars : bFormVarsLt n φ := by
    have hlt : t < (clampDAGProof π).steps.length := by rw [clampDAGProof]; simpa using ht
    have hmem : (clampDAGProof π).steps[t] ∈ (clampDAGProof π).steps := List.getElem_mem hlt
    have hv := (clampDAGProof_bounds π).2.2 _ hmem
    dsimp only [φ, nc1StepForm]
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hAt : ∀ (X : Nat) (p : HeapTag → Bool) (mT : NumTerm),
      σ X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
      1 ≤ mT.eval ρ σ → mT.eval ρ σ < 2 * nc1HeapA π →
      satSigmaB0 ρ σ (nc1At (.var 10) mT X) = p (bFormHeapTag φ 1 (mT.eval ρ σ)) :=
    fun X p mT hX hm1 hm2 => satSigmaB0_nc1At π α ρ (.var 10) mT hX hM ht hm1 hm2
  have hAtm : ∀ (X : Nat) (p : HeapTag → Bool),
      σ X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p →
      satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) X) = p (bFormHeapTag φ 1 m) :=
    fun X p hX => hAt X p (.var 11) hX hm0 hm
  have hTagTop : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsTop) =
      (match bFormHeapTag φ 1 m with | .top => true | _ => false) :=
    hAtm nsTop (fun t => match t with | .top => true | _ => false) (by dsimp only [σ, nsTop]; rfl)
  have hTagBot : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsBot) =
      (match bFormHeapTag φ 1 m with | .bot => true | _ => false) :=
    hAtm nsBot (fun t => match t with | .bot => true | _ => false) (by dsimp only [σ, nsBot]; rfl)
  have hTagVar : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsVar) =
      (match bFormHeapTag φ 1 m with | .var _ => true | _ => false) :=
    hAtm nsVar (fun t => match t with | .var _ => true | _ => false) (by dsimp only [σ, nsVar]; rfl)
  have hTagNeg : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsNeg) =
      (match bFormHeapTag φ 1 m with | .neg => true | _ => false) :=
    hAtm nsNeg (fun t => match t with | .neg => true | _ => false) (by dsimp only [σ, nsNeg]; rfl)
  have hTagAnd : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsAnd) =
      (match bFormHeapTag φ 1 m with | .and => true | _ => false) :=
    hAtm nsAnd (fun t => match t with | .and => true | _ => false) (by dsimp only [σ, nsAnd]; rfl)
  have hTagOr : satSigmaB0 ρ σ (nc1At (.var 10) (.var 11) nsOr) =
      (match bFormHeapTag φ 1 m with | .or => true | _ => false) :=
    hAtm nsOr (fun t => match t with | .or => true | _ => false) (by dsimp only [σ, nsOr]; rfl)
  rw [satSigmaB0_andListForm_iff]
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rw [satSigmaB0_orListForm_iff]
    cases htag : bFormHeapTag φ 1 m with
    | top => exact ⟨_, List.mem_cons_self, by rw [hTagTop, htag]⟩
    | bot => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hTagBot, htag]⟩
    | var v => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by rw [hTagVar, htag]⟩
    | neg => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [hTagNeg, htag]⟩
    | and => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))), by rw [hTagAnd, htag]⟩
    | or => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), by rw [hTagOr, htag]⟩
  · rw [satSigmaB0_andListForm_iff]
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    simp only [nc1NodeTags, nc1DistinctPairs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [satSigmaB0]
    all_goals try rw [hTagTop]
    all_goals try rw [hTagBot]
    all_goals try rw [hTagVar]
    all_goals try rw [hTagNeg]
    all_goals try rw [hTagAnd]
    all_goals try rw [hTagOr]
    all_goals cases bFormHeapTag φ 1 m <;> rfl
  · rw [satSigmaB0_imp]
    by_cases hma : nc1HeapA π ≤ m
    · have hle : satSigmaB0 ρ σ (.le (.var nvA) (.var 11)) = true := by
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, hA]; exact decide_eq_true hma
      rw [hle]; simp only [Bool.not_true, Bool.false_or]
      dsimp only [nc1IsAtom]
      rw [satSigmaB0_orListForm_iff]
      rcases bFormHeapTag_leaf_atom (by decide) (nc1HeapA_step_bound π ht) hma with h1 | h2 | ⟨v, h3⟩
      · exact ⟨_, List.mem_cons_self, by rw [hTagTop, h1]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hTagBot, h2]⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by
          rw [hTagVar, h3]⟩
    · have hle : satSigmaB0 ρ σ (.le (.var nvA) (.var 11)) = false := by
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, hA]; exact decide_eq_false hma
      rw [hle]; rfl
  · rw [satSigmaB0_imp]
    by_cases hma : m < nc1HeapA π
    · have hlt : satSigmaB0 ρ σ (.lt (.var 11) (.var nvA)) = true := by
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, hA]; exact decide_eq_true hma
      rw [hlt]; simp only [Bool.not_true, Bool.false_or]
      have h2m1 : 1 ≤ (NumTerm.add (.var 11) (.var 11)).eval ρ σ := by
        change 1 ≤ m + m; omega
      have h2m2 : (NumTerm.add (.var 11) (.var 11)).eval ρ σ < 2 * nc1HeapA π := by
        change m + m < 2 * nc1HeapA π; omega
      have h2mEq : (NumTerm.add (.var 11) (.var 11)).eval ρ σ = 2 * m := by
        change m + m = 2 * m; omega
      rw [satSigmaB0_andListForm_iff]
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [satSigmaB0_imp, hTagTop,
          hAt nsTop (fun t => match t with | .top => true | _ => false) (.add (.var 11) (.var 11))
            (by dsimp only [σ, nsTop]; rfl) h2m1 h2m2, h2mEq]
        cases htag : bFormHeapTag φ 1 m with
        | top =>
            rw [bFormHeapTag_imp_left_spine φ (by decide) hm0 (Or.inl rfl) htag]; rfl
        | bot | var _ | neg | and | or => rfl
      · rw [satSigmaB0_imp, hTagBot,
          hAt nsBot (fun t => match t with | .bot => true | _ => false) (.add (.var 11) (.var 11))
            (by dsimp only [σ, nsBot]; rfl) h2m1 h2m2, h2mEq]
        cases htag : bFormHeapTag φ 1 m with
        | bot =>
            rw [bFormHeapTag_imp_left_spine φ (by decide) hm0 (Or.inr (Or.inl rfl)) htag]; rfl
        | top | var _ | neg | and | or => rfl
      · rw [satSigmaB0_imp, hTagVar]
        cases htag : bFormHeapTag φ 1 m with
        | var v₀ =>
            simp only [Bool.not_true, Bool.false_or]
            have hv0 : v₀ < n := bFormHeapTag_varsLt φ 1 m v₀ hclVars htag
            have h2mtag : bFormHeapTag φ 1 (2 * m) = .var v₀ :=
              bFormHeapTag_imp_left_spine φ (by decide) hm0 (Or.inr (Or.inr ⟨v₀, rfl⟩)) htag
            rw [satSigmaB0_andListForm_iff]
            intro q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · rw [hAt nsVar (fun t => match t with | .var _ => true | _ => false) (.add (.var 11) (.var 11))
                (by dsimp only [σ, nsVar]; rfl) h2m1 h2m2, h2mEq, h2mtag]
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.any_eq_true]
              refine ⟨v₀, List.mem_range.mpr hv0, ?_⟩
              have hsat := satSigmaB0_nc1VarLit π α (updateEnv ρ 19 v₀) (.var 10) (.var 11) (.var 19)
                rfl rfl ht hm0 hm hv0
              change satSigmaB0 (updateEnv ρ 19 v₀) σ
                (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19)) = true
              rw [hsat]
              change decide (bFormHeapTag φ 1 m = .var v₀) = true
              rw [htag]; exact decide_eq_true rfl
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true]
              intro v hv
              have hvLt : v < n := List.mem_range.mp hv
              change satSigmaB0 (updateEnv ρ 19 v) σ _ = true
              rw [VTC0PKTReflection.satSigmaB0_iff,
                satSigmaB0_nc1VarLit π α (updateEnv ρ 19 v) (.var 10) (.var 11) (.var 19)
                  rfl rfl ht hm0 hm hvLt,
                satSigmaB0_nc1VarLit π α (updateEnv ρ 19 v) (.var 10) (.add (.var 11) (.var 11)) (.var 19)
                  rfl rfl ht (by change 1 ≤ m + m; omega) (by change m + m < 2 * nc1HeapA π; omega) hvLt]
              change (decide (bFormHeapTag φ 1 m = .var v) ==
                decide (bFormHeapTag φ 1 (m + m) = .var v)) = true
              rw [show m + m = 2 * m by omega, htag, h2mtag]
              exact beq_self_eq_true _
        | top | bot | neg | and | or => rfl
    · have hlt : satSigmaB0 ρ σ (.lt (.var 11) (.var nvA)) = false := by
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, hA]; exact decide_eq_false hma
      rw [hlt]; rfl
  · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true]
    intro v1 hv1 v2 hv2
    have hv1Lt : v1 < n := List.mem_range.mp hv1
    have hv2Lt : v2 < n := List.mem_range.mp hv2
    change satSigmaB0 (updateEnv (updateEnv ρ 19 v1) 18 v2) σ (.imp _ (.eq (.var 19) (.var 18))) = true
    have h1 : satSigmaB0 (updateEnv (updateEnv ρ 19 v1) 18 v2) σ
        (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19)) =
        decide (bFormHeapTag φ 1 m = .var v1) := by
      rw [satSigmaB0_nc1VarLit π α (updateEnv (updateEnv ρ 19 v1) 18 v2) (.var 10) (.var 11) (.var 19)
        rfl rfl ht hm0 hm hv1Lt]
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv, ρ, φ]
    have h2 : satSigmaB0 (updateEnv (updateEnv ρ 19 v1) 18 v2) σ
        (mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 18)) =
        decide (bFormHeapTag φ 1 m = .var v2) := by
      rw [satSigmaB0_nc1VarLit π α (updateEnv (updateEnv ρ 19 v1) 18 v2) (.var 10) (.var 11) (.var 18)
        rfl rfl ht hm0 hm hv2Lt]
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv, ρ, φ]
    rw [satSigmaB0_imp, satSigmaB0_and, h1, h2]
    by_cases htag1 : bFormHeapTag φ 1 m = .var v1
    · by_cases htag2 : bFormHeapTag φ 1 m = .var v2
      · have hv12 : v1 = v2 := by
          have : HeapTag.var v1 = HeapTag.var v2 := htag1.symm.trans htag2
          cases this; rfl
        have heq : satSigmaB0 (updateEnv (updateEnv ρ 19 v1) 18 v2) σ
            (.eq (.var 19) (.var 18)) = true := by
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, hv12]
        rw [heq]; exact Bool.or_true _
      · simp [htag2]
    · simp [htag1]

private theorem nc1Rule_not {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (ρ : Nat → Nat) {R t : Nat} (body : SigmaB0Form)
    (hR : R ∈ nc1RuleTags) (ht : t < π.steps.length) (hT : ρ 10 = t)
    (hfalse : nc1RuleTagBool R ((clampDAGProof π).steps.getD t (.ax .axTop)) = false) :
    satSigmaB0 ρ (nc1EncodeSigma π α) (.imp (.mem (.var 10) R) body) = true := by
  rw [satSigmaB0_imp]
  have hmem : satSigmaB0 ρ (nc1EncodeSigma π α) (.mem (.var 10) R) = false := by
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    rw [hT, nc1Lookup_rule π α hR ht, hfalse]
  rw [hmem]; rfl

private theorem nc1Step_atK {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t r X : Nat} {p : HeapTag → Bool} {sub ψ : BForm}
    (ht : t < π.steps.length) (hf : nc1StepForm (clampDAGProof π).steps t = ψ)
    (hX : nc1EncodeSigma π α X = nc1TagWord (clampDAGProof π).steps (nc1HeapA π) p)
    (hr0 : 0 < r) (hra : r < 2 * nc1HeapA π) (hm : bFormSubtreeMatches ψ r sub)
    (hp : p (match sub with
      | .top => .top | .bot => .bot | .var v => .var v | .neg _ => .neg
      | .and _ _ => .and | .or _ _ => .or | .imp _ _ => .or) = true) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (nc1At (.var 10) (numConst r) X) = true := by
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  rw [satSigmaB0_nc1At π α ρ (.var 10) (numConst r) hX rfl
    (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact ht)
    (by dsimp only [NumTerm.eval]; rw [numConst_evalLen]; exact hr0)
    (by dsimp only [NumTerm.eval]; rw [numConst_evalLen]; exact hra)]
  dsimp only [NumTerm.eval, NumTerm.evalLen]
  rw [show ρ 10 = t from rfl, hf, numConst_evalLen, bFormHeapTag_of_match hr0 hm]
  cases sub <;> exact hp

private theorem nc1Step_isImpK {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t r : Nat} {ψ α₀ β₀ : BForm}
    (ht : t < π.steps.length) (hf : nc1StepForm (clampDAGProof π).steps t = ψ)
    (hr0 : 0 < r) (ha : (r + 1) * 4 ^ (BForm.imp α₀ β₀).bDepth ≤ nc1HeapA π)
    (hm : bFormSubtreeMatches ψ r (.imp α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (nc1IsImp (.var 10) (numConst r)) = true := by
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  have hrl : (numConst r).evalLen ρ (fun X => (nc1EncodeSigma π α X).length) = r :=
    numConst_evalLen _ _ r
  exact satSigmaB0_nc1IsImp π α ρ (.var 10) (numConst r) (ψ := ψ) rfl rfl
    ht hf (hrl.symm ▸ hr0) (hrl.symm ▸ ha) (hrl.symm ▸ hm)

private theorem nc1Step_isoK {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t slot r₁ r₂ : Nat} {ψ φ : BForm}
    (ht : t < π.steps.length) (hf : nc1StepForm (clampDAGProof π).steps t = φ)
    (hslot : slot < 4) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha₁ : (r₁ + 1) * 4 ^ ψ.bDepth ≤ nc1HeapA π)
    (ha₂ : (r₂ + 1) * 4 ^ ψ.bDepth ≤ nc1HeapA π)
    (hm₁ : bFormSubtreeMatches φ r₁ ψ) (hm₂ : bFormSubtreeMatches φ r₂ ψ)
    (hiso : nc1StepIsoList (clampDAGProof π).steps t slot = bFormIsoPairs ψ r₁ r₂) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (nc1IsoCheck slot (.var 10) (.var 10) (numConst r₁) (.var 10) (numConst r₂)) = true := by
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  have hrl₁ : (numConst r₁).evalLen ρ (fun X => (nc1EncodeSigma π α X).length) = r₁ :=
    numConst_evalLen _ _ r₁
  have hrl₂ : (numConst r₂).evalLen ρ (fun X => (nc1EncodeSigma π α X).length) = r₂ :=
    numConst_evalLen _ _ r₂
  have hfv : ∀ T ∈ [NumTerm.var 10, .var 10, .var 10, numConst r₁, numConst r₂],
      numTermHasVar 14 T = false ∧ numTermHasVar 15 T = false ∧ numTermHasVar 19 T = false := by
    intro T hTmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
    rcases hTmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨numConst_hasNumVar _ _, numConst_hasNumVar _ _, numConst_hasNumVar _ _⟩
    · exact ⟨numConst_hasNumVar _ _, numConst_hasNumVar _ _, numConst_hasNumVar _ _⟩
  exact satSigmaB0_nc1IsoCheck π α ρ slot (.var 10) (.var 10) (numConst r₁) (.var 10) (numConst r₂)
    (ψ := ψ) (φ₁ := φ) (φ₂ := φ)
    rfl rfl rfl hfv hslot ht ht ht hf hf (hrl₁.symm ▸ hr₁) (hrl₂.symm ▸ hr₂)
    (hrl₁.symm ▸ ha₁) (hrl₂.symm ▸ ha₂) (hrl₁.symm ▸ hm₁) (hrl₂.symm ▸ hm₂)
    (hrl₁.symm ▸ hrl₂.symm ▸ hiso)

private theorem nc1Step_ruleMem {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (R : Nat) (ht : t < π.steps.length) (hR : R ∈ nc1RuleTags)
    (htag : nc1RuleTagBool R ((clampDAGProof π).steps.getD t (.ax .axTop)) = true) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (orListForm (nc1RuleTags.map fun R => .mem (.var 10) R)) = true := by
  rw [satSigmaB0_orListForm_iff]
  refine ⟨.mem (.var 10) R, List.mem_map.mpr ⟨R, hR, rfl⟩, ?_⟩
  dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  rw [show updateEnv (nc1EncodeRho π) 10 t 10 = t from rfl, nc1Lookup_rule π α hR ht, htag]

private theorem nc1ValidStep_axK {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axK α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axK α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd_imp2 : (BForm.imp β₀ α₀).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_α : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp α₀ (.imp β₀ α₀)) := bFormSubtreeMatches_refl _
  have hm3 : bFormSubtreeMatches s.formula 3 (.imp β₀ α₀) := bFormSubtreeMatches_impR (by decide) hm1
  have hm4 : bFormSubtreeMatches s.formula 4 α₀ := bFormSubtreeMatches_impL (by decide) hm1
  have hm7 : bFormSubtreeMatches s.formula 7 α₀ := bFormSubtreeMatches_impR (by decide) hm3
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxK ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_isImpK π α ht hf (by decide)
        (nc1_match_bound s.formula (.imp β₀ α₀) hd_imp2 (by decide) hfull) hm3
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hd_α (by decide) hfull)
        (nc1_match_bound s.formula α₀ hd_α (by decide) hfull) hm4 hm7
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axS {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ γ₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axS α₀ β₀ γ₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axS α₀ β₀ γ₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd_L : (BForm.imp α₀ (.imp β₀ γ₀)).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_R : (BForm.imp (.imp α₀ β₀) (.imp α₀ γ₀)).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_LR : (BForm.imp β₀ γ₀).bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_RL : (BForm.imp α₀ β₀).bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_RR : (BForm.imp α₀ γ₀).bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_α2 : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_α3 : α₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_β3 : β₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd_γ3 : γ₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.imp α₀ (.imp β₀ γ₀))
      (.imp (.imp α₀ β₀) (.imp α₀ γ₀))) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm16 := bFormSubtreeMatches_impL (by decide) hm4
  have hm9 := bFormSubtreeMatches_impR (by decide) hm4
  have hm36 := bFormSubtreeMatches_impL (by decide) hm9
  have hm19 := bFormSubtreeMatches_impR (by decide) hm9
  have hm12 := bFormSubtreeMatches_impL (by decide) hm3
  have hm7 := bFormSubtreeMatches_impR (by decide) hm3
  have hm48 := bFormSubtreeMatches_impL (by decide) hm12
  have hm25 := bFormSubtreeMatches_impR (by decide) hm12
  have hm28 := bFormSubtreeMatches_impL (by decide) hm7
  have hm15 := bFormSubtreeMatches_impR (by decide) hm7
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxS ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd_L (by decide) hfull) hm4
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd_LR (by decide) hfull) hm9
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd_R (by decide) hfull) hm3
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd_RL (by decide) hfull) hm12
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd_RR (by decide) hfull) hm7
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hd_α2 (by decide) hfull)
        (nc1_match_bound s.formula α₀ hd_α3 (by decide) hfull) hm16 hm48
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hd_α3 (by decide) hfull)
        (nc1_match_bound s.formula α₀ hd_α3 (by decide) hfull) hm48 hm28
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula β₀ hd_β3 (by decide) hfull)
        (nc1_match_bound s.formula β₀ hd_β3 (by decide) hfull) hm36 hm25
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula γ₀ hd_γ3 (by decide) hfull)
        (nc1_match_bound s.formula γ₀ hd_γ3 (by decide) hfull) hm19 hm15
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axTop {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length)
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax .axTop) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  have hf : nc1StepForm (clampDAGProof π).steps t = .top := by dsimp only [nc1StepForm]; rw [hsD]; rfl
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxTop ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    exact nc1Step_atK π α (r := 1) (X := nsTop) (p := fun t => match t with | .top => true | _ => false)
      (sub := .top) ht hf (by dsimp only [nsTop]; rfl) (by decide)
      (by have := nc1HeapA_ge_64 π; omega) (bFormSubtreeMatches_refl _) rfl

private theorem nc1ValidStep_axBotE {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axBotE α₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axBotE α₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp .bot α₀) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxBotE ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 4) (X := nsBot) (p := fun t => match t with | .bot => true | _ => false)
        (sub := .bot) ht hf (by dsimp only [nsBot]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm4 rfl

private theorem nc1ValidStep_axNegI {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axNegI α₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axNegI α₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd4 : (BForm.imp α₀ .bot).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.imp α₀ .bot) (.neg α₀)) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm16 := bFormSubtreeMatches_impL (by decide) hm4
  have hm9 := bFormSubtreeMatches_impR (by decide) hm4
  have hm6 := bFormSubtreeMatches_neg (by decide) hm3
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxNegI ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula (.imp α₀ .bot) hd4 (by decide) hfull) hm4
    · exact nc1Step_atK π α (r := 9) (X := nsBot) (p := fun t => match t with | .bot => true | _ => false)
        (sub := .bot) ht hf (by dsimp only [nsBot]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm9 rfl
    · exact nc1Step_atK π α (r := 3) (X := nsNeg) (p := fun t => match t with | .neg => true | _ => false)
        (sub := .neg α₀) ht hf (by dsimp only [nsNeg]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm3 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull) hm16 hm6
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axNegE {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axNegE α₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axNegE α₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd3 : (BForm.imp α₀ .bot).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.neg α₀) (.imp α₀ .bot)) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm8 := bFormSubtreeMatches_neg (by decide) hm4
  have hm12 := bFormSubtreeMatches_impL (by decide) hm3
  have hm7 := bFormSubtreeMatches_impR (by decide) hm3
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxNegE ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 4) (X := nsNeg) (p := fun t => match t with | .neg => true | _ => false)
        (sub := .neg α₀) ht hf (by dsimp only [nsNeg]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm4 rfl
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula (.imp α₀ .bot) hd3 (by decide) hfull) hm3
    · exact nc1Step_atK π α (r := 7) (X := nsBot) (p := fun t => match t with | .bot => true | _ => false)
        (sub := .bot) ht hf (by dsimp only [nsBot]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm7 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull) hm8 hm12
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axDNE {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axDNE α₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axDNE α₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hdα : α₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.neg (.neg α₀)) α₀) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm8 := bFormSubtreeMatches_neg (by decide) hm4
  have hm16 := bFormSubtreeMatches_neg (by decide) hm8
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxDNE ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 4) (X := nsNeg) (p := fun t => match t with | .neg => true | _ => false)
        (sub := .neg (.neg α₀)) ht hf (by dsimp only [nsNeg]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm4 rfl
    · exact nc1Step_atK π α (r := 8) (X := nsNeg) (p := fun t => match t with | .neg => true | _ => false)
        (sub := .neg α₀) ht hf (by dsimp only [nsNeg]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm8 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull) hm16 hm3
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axAndI {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axAndI α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axAndI α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd3 : (BForm.imp β₀ (.and α₀ β₀)).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα2 : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα3 : α₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdβ3 : β₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp α₀ (.imp β₀ (.and α₀ β₀))) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm12 := bFormSubtreeMatches_impL (by decide) hm3
  have hm7 := bFormSubtreeMatches_impR (by decide) hm3
  have hm14 := bFormSubtreeMatches_andL (by decide) hm7
  have hm15 := bFormSubtreeMatches_andR (by decide) hm7
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxAndI ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd3 (by decide) hfull) hm3
    · exact nc1Step_atK π α (r := 7) (X := nsAnd) (p := fun t => match t with | .and => true | _ => false)
        (sub := .and α₀ β₀) ht hf (by dsimp only [nsAnd]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm7 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα2 (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα3 (by decide) hfull) hm4 hm14
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula β₀ hdβ3 (by decide) hfull)
        (nc1_match_bound s.formula β₀ hdβ3 (by decide) hfull) hm12 hm15
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axAndEL {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axAndEL α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axAndEL α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hdα : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.and α₀ β₀) α₀) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm8 := bFormSubtreeMatches_andL (by decide) hm4
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxAndEL ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 4) (X := nsAnd) (p := fun t => match t with | .and => true | _ => false)
        (sub := .and α₀ β₀) ht hf (by dsimp only [nsAnd]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm4 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull) hm8 hm3
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axAndER {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axAndER α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axAndER α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hdβ : β₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.and α₀ β₀) β₀) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm9 := bFormSubtreeMatches_andR (by decide) hm4
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxAndER ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 4) (X := nsAnd) (p := fun t => match t with | .and => true | _ => false)
        (sub := .and α₀ β₀) ht hf (by dsimp only [nsAnd]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm4 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula β₀ hdβ (by decide) hfull)
        (nc1_match_bound s.formula β₀ hdβ (by decide) hfull) hm9 hm3
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axOrIL {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axOrIL α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axOrIL α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hdα : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp α₀ (.or α₀ β₀)) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm6 := bFormSubtreeMatches_orL (by decide) hm3
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxOrIL ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 3) (X := nsOr) (p := fun t => match t with | .or => true | _ => false)
        (sub := .or α₀ β₀) ht hf (by dsimp only [nsOr]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm3 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα (by decide) hfull) hm4 hm6
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axOrIR {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axOrIR α₀ β₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axOrIR α₀ β₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hdβ : β₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp β₀ (.or α₀ β₀)) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm7 := bFormSubtreeMatches_orR (by decide) hm3
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxOrIR ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_atK π α (r := 3) (X := nsOr) (p := fun t => match t with | .or => true | _ => false)
        (sub := .or α₀ β₀) ht hf (by dsimp only [nsOr]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm3 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula β₀ hdβ (by decide) hfull)
        (nc1_match_bound s.formula β₀ hdβ (by decide) hfull) hm4 hm7
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_axOrE {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) {α₀ β₀ γ₀ : BForm}
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .ax (.axOrE α₀ β₀ γ₀)) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let s := DAGStep.ax (.axOrE α₀ β₀ γ₀)
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hd4 : (BForm.imp α₀ γ₀).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd3 : (BForm.imp (.imp β₀ γ₀) (.imp (.or α₀ β₀) γ₀)).bDepth + 1 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd12 : (BForm.imp β₀ γ₀).bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hd7 : (BForm.imp (.or α₀ β₀) γ₀).bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα2 : α₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdα3 : α₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdβ3 : β₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdγ2 : γ₀.bDepth + 2 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hdγ3 : γ₀.bDepth + 3 ≤ s.formula.bDepth := by
    dsimp only [s, DAGStep.formula, FregeAxiom.formula, BForm.bDepth]; omega
  have hm1 : bFormSubtreeMatches s.formula 1 (.imp (.imp α₀ γ₀)
      (.imp (.imp β₀ γ₀) (.imp (.or α₀ β₀) γ₀))) := bFormSubtreeMatches_refl _
  have hm4 := bFormSubtreeMatches_impL (by decide) hm1
  have hm3 := bFormSubtreeMatches_impR (by decide) hm1
  have hm16 := bFormSubtreeMatches_impL (by decide) hm4
  have hm9 := bFormSubtreeMatches_impR (by decide) hm4
  have hm12 := bFormSubtreeMatches_impL (by decide) hm3
  have hm7 := bFormSubtreeMatches_impR (by decide) hm3
  have hm48 := bFormSubtreeMatches_impL (by decide) hm12
  have hm25 := bFormSubtreeMatches_impR (by decide) hm12
  have hm28 := bFormSubtreeMatches_impL (by decide) hm7
  have hm15 := bFormSubtreeMatches_impR (by decide) hm7
  have hm56 := bFormSubtreeMatches_orL (by decide) hm28
  have hm57 := bFormSubtreeMatches_orR (by decide) hm28
  rw [satSigmaB0_andListForm_iff]; intro f hf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
  rcases hf_mem with rfl | rfl
  · exact nc1Step_ruleMem π α nsAxOrE ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
  · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
    rw [satSigmaB0_imp, Bool.or_eq_true]; right
    rw [satSigmaB0_andListForm_iff]; intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact nc1Step_isImpK π α ht hf (r := 1) (by decide) hfull hm1
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd4 (by decide) hfull) hm4
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd3 (by decide) hfull) hm3
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd12 (by decide) hfull) hm12
    · exact nc1Step_isImpK π α ht hf (by decide) (nc1_match_bound s.formula _ hd7 (by decide) hfull) hm7
    · exact nc1Step_atK π α (r := 28) (X := nsOr) (p := fun t => match t with | .or => true | _ => false)
        (sub := .or α₀ β₀) ht hf (by dsimp only [nsOr]; rfl) (by decide)
        (by have := nc1HeapA_ge_64 π; omega) hm28 rfl
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula α₀ hdα2 (by decide) hfull)
        (nc1_match_bound s.formula α₀ hdα3 (by decide) hfull) hm16 hm56
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula β₀ hdβ3 (by decide) hfull)
        (nc1_match_bound s.formula β₀ hdβ3 (by decide) hfull) hm48 hm57
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula γ₀ hdγ2 (by decide) hfull)
        (nc1_match_bound s.formula γ₀ hdγ3 (by decide) hfull) hm9 hm25
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)
    · exact nc1Step_isoK π α ht hf (by decide) (by decide) (by decide)
        (nc1_match_bound s.formula γ₀ hdγ3 (by decide) hfull)
        (nc1_match_bound s.formula γ₀ hdγ3 (by decide) hfull) hm25 hm15
        (by dsimp only [nc1StepIsoList]; rw [hsD]; rfl)

private theorem nc1ValidStep_mp {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t i₀ j₀ : Nat} {concl : BForm} (ht : t < π.steps.length)
    (hsD : (clampDAGProof π).steps.getD t (.ax .axTop) = .mp i₀ j₀ concl) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (andListForm [orListForm (nc1RuleTags.map fun R => .mem (.var 10) R),
        nc1StepRuleCond (.var 10)]) = true := by
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  let σ := nc1EncodeSigma π α
  have hclLt : t < (clampDAGProof π).steps.length := by rw [clampDAGProof]; simpa using ht
  let s := DAGStep.mp i₀ j₀ concl
  have hf : nc1StepForm (clampDAGProof π).steps t = s.formula := by dsimp only [nc1StepForm]; rw [hsD]
  have hfull : 2 * 4 ^ s.formula.bDepth ≤ nc1HeapA π := by
    have := nc1HeapA_step_bound π ht; rwa [hf] at this
  have hsEq : (clampDAGProof π).steps[t] = s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclLt, Option.getD_some] at hsD
    exact hsD
  have hv := (clampDAGProof π).valid t hclLt
  rw [hsEq] at hv
  dsimp only [s, DAGStep.isValid] at hv
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take] at hv
  by_cases hit : i₀ < t
  · by_cases hjt : j₀ < t
    · simp only [hit, hjt, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : i₀ < (clampDAGProof π).steps.length),
        List.getElem?_eq_getElem (by omega : j₀ < (clampDAGProof π).steps.length), Option.map_some] at hv
      let fi := ((clampDAGProof π).steps[i₀]).formula
      let fj := ((clampDAGProof π).steps[j₀]).formula
      have hi_lt : i₀ < π.steps.length := by omega
      have hj_lt : j₀ < π.steps.length := by omega
      have hfi : nc1StepForm (clampDAGProof π).steps i₀ = fi := by
        dsimp only [nc1StepForm, fi]; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i₀ < (clampDAGProof π).steps.length), Option.getD_some]
      have hfj : nc1StepForm (clampDAGProof π).steps j₀ = fj := by
        dsimp only [nc1StepForm, fj]; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j₀ < (clampDAGProof π).steps.length), Option.getD_some]
      change (match some fi, some fj with
        | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
        | _, _ => false) = true at hv
      cases hfi_cases : fi with
      | imp ant c =>
          rw [hfi_cases, decide_eq_true_eq] at hv
          obtain ⟨hant, hc⟩ := hv
          have hs_form : s.formula = concl := rfl
          have hfull_i : 2 * 4 ^ fi.bDepth ≤ nc1HeapA π := by
            have := nc1HeapA_step_bound π hi_lt; rwa [hfi] at this
          have hfull_j : 2 * 4 ^ fj.bDepth ≤ nc1HeapA π := by
            have := nc1HeapA_step_bound π hj_lt; rwa [hfj] at this
          have hd_ant : ant.bDepth + 1 ≤ fi.bDepth := by rw [hfi_cases]; dsimp only [BForm.bDepth]; omega
          have hd_c : concl.bDepth + 1 ≤ fi.bDepth := by rw [hfi_cases, ← hc]; dsimp only [BForm.bDepth]; omega
          have hm_i : bFormSubtreeMatches fi 1 (.imp ant concl) := by
            rw [hfi_cases, ← hc]; exact bFormSubtreeMatches_refl _
          have hm_i4 := bFormSubtreeMatches_impL (by decide) hm_i
          have hm_i3 := bFormSubtreeMatches_impR (by decide) hm_i
          have hm_j1 : bFormSubtreeMatches fj 1 ant := by rw [← hant]; exact bFormSubtreeMatches_refl _
          have hm_t1 : bFormSubtreeMatches s.formula 1 concl := bFormSubtreeMatches_refl _
          rw [satSigmaB0_andListForm_iff]; intro f hf_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
          rcases hf_mem with rfl | rfl
          · exact nc1Step_ruleMem π α nsMP ht (by simp [nc1RuleTags]) (by rw [hsD]; rfl)
          · dsimp only [nc1StepRuleCond]; rw [satSigmaB0_andListForm_iff]
            intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try exact nc1Rule_not π α _ _ (by simp [nc1RuleTags]) ht rfl (by rw [hsD]; rfl)
            rw [satSigmaB0_imp, Bool.or_eq_true]; right
            simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.any_eq_true]
            refine ⟨i₀, List.mem_range.mpr hit, j₀, List.mem_range.mpr hjt, ?_⟩
            let ρij := updateEnv (updateEnv ρ 16 i₀) 17 j₀
            have hTij : (NumTerm.var 10).evalLen ρij (fun X => (σ X).length) = t := rfl
            have hIij : (NumTerm.var 16).evalLen ρij (fun X => (σ X).length) = i₀ := rfl
            have hJij : (NumTerm.var 17).evalLen ρij (fun X => (σ X).length) = j₀ := rfl
            have hc1 : NumTerm.one.evalLen ρij (fun X => (σ X).length) = 1 := rfl
            have hfvMP : ∀ T₁ T₂ T₃ R₁ R₂ : NumTerm,
                T₁ ∈ [NumTerm.var 10, .var 16, .var 17] →
                T₂ ∈ [NumTerm.var 10, .var 16, .var 17] →
                T₃ ∈ [NumTerm.var 10, .var 16, .var 17] →
                (∃ k, R₁ = numConst k) → (∃ k, R₂ = numConst k) →
                ∀ T ∈ [T₁, T₂, T₃, R₁, R₂],
                  numTermHasVar 14 T = false ∧ numTermHasVar 15 T = false ∧
                  numTermHasVar 19 T = false := by
              intro T₁ T₂ T₃ R₁ R₂ h1 h2 h3 ⟨k1, hk1⟩ ⟨k2, hk2⟩ T hTmem
              subst hk1; subst hk2
              have hvar : ∀ X ∈ [NumTerm.var 10, .var 16, .var 17],
                  numTermHasVar 14 X = false ∧ numTermHasVar 15 X = false ∧
                  numTermHasVar 19 X = false := fun X hX => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                rcases hX with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
              rcases hTmem with rfl | rfl | rfl | rfl | rfl
              · exact hvar _ h1
              · exact hvar _ h2
              · exact hvar _ h3
              · exact ⟨numConst_hasNumVar _ _, numConst_hasNumVar _ _, numConst_hasNumVar _ _⟩
              · exact ⟨numConst_hasNumVar _ _, numConst_hasNumVar _ _, numConst_hasNumVar _ _⟩
            rw [satSigmaB0_andListForm_iff]; intro q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl
            · change OracleCircuit.lookup (σ nsMPL) (t * π.steps.length + i₀) = true
              rw [nc1Lookup_mpL π α ht hi_lt, hsD]; exact decide_eq_true rfl
            · change OracleCircuit.lookup (σ nsMPR) (t * π.steps.length + j₀) = true
              rw [nc1Lookup_mpR π α ht hj_lt, hsD]; exact decide_eq_true rfl
            · exact satSigmaB0_nc1IsImp π α ρij (.var 16) .one (ψ := .imp ant concl) rfl rfl hi_lt
                (by rw [hIij, hfi, hfi_cases, ← hc])
                (by rw [hc1]; decide)
                (by rw [hc1, ← hc, ← hfi_cases]; exact hfull_i)
                (hc1.symm ▸ bFormSubtreeMatches_refl (.imp ant concl))
            · have hc4 : (numConst 4).evalLen ρij (fun X => (σ X).length) = 4 := numConst_evalLen _ _ 4
              exact satSigmaB0_nc1IsoCheck π α ρij 0 (.var 10) (.var 16) (numConst 4) (.var 17) .one
                (ψ := ant) (φ₁ := fi) (φ₂ := fj) rfl rfl rfl
                (hfvMP _ _ _ _ _ (by simp) (by simp) (by simp) ⟨4, rfl⟩ ⟨1, rfl⟩)
                (by decide) ht hi_lt hj_lt hfi hfj (hc4.symm ▸ (by decide)) (hc1.symm ▸ (by decide))
                (hc4.symm ▸ nc1_match_bound fi ant hd_ant (by decide) hfull_i)
                (hc1.symm ▸ by simpa only [← hant] using hfull_j) (hc4.symm ▸ hm_i4) (hc1.symm ▸ hm_j1)
                (by dsimp only [nc1StepIsoList]
                    rw [hTij, hc4, hc1, hsD]
                    dsimp only
                    rw [List.getElem?_eq_getElem (by omega : i₀ < (clampDAGProof π).steps.length)]
                    have hstep_i : (clampDAGProof π).steps[i₀].formula = .imp ant concl := by
                      rw [← hc]; exact hfi_cases
                    change (match (clampDAGProof π).steps[i₀].formula with
                      | .imp ant' _ => bFormIsoPairs ant' 4 1 | _ => []) = bFormIsoPairs ant 4 1
                    rw [hstep_i])
            · have hc3 : (numConst 3).evalLen ρij (fun X => (σ X).length) = 3 := numConst_evalLen _ _ 3
              exact satSigmaB0_nc1IsoCheck π α ρij 1 (.var 10) (.var 16) (numConst 3) (.var 10) .one
                (ψ := concl) (φ₁ := fi) (φ₂ := s.formula) rfl rfl rfl
                (hfvMP _ _ _ _ _ (by simp) (by simp) (by simp) ⟨3, rfl⟩ ⟨1, rfl⟩)
                (by decide) ht hi_lt ht hfi hf (hc3.symm ▸ (by decide)) (hc1.symm ▸ (by decide))
                (hc3.symm ▸ nc1_match_bound fi concl hd_c (by decide) hfull_i)
                (hc1.symm ▸ by simpa only [hs_form] using hfull) (hc3.symm ▸ hm_i3) (hc1.symm ▸ hm_t1)
                (by dsimp only [nc1StepIsoList]; rw [hTij, hc3, hc1, hsD]; rfl)
      | var _ | bot | top | neg _ | and _ _ | or _ _ => rw [hfi_cases] at hv; simp at hv
    · simp [hit, hjt] at hv
  · simp [hit] at hv

private theorem nc1Code_valid_steps {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    ∀ t < π.steps.length,
      let ρ := updateEnv (nc1EncodeRho π) 10 t
      satSigmaB0 ρ (nc1EncodeSigma π α)
        (andListForm
          [ orListForm (nc1RuleTags.map fun R => .mem (.var 10) R)
          , nc1StepRuleCond (.var 10) ]) = true := by
  intro t ht
  have hclLt : t < (clampDAGProof π).steps.length := by rw [clampDAGProof]; simpa using ht
  cases hsD : (clampDAGProof π).steps.getD t (.ax .axTop) with
  | ax ax =>
      cases ax with
      | axK _ _ => exact nc1ValidStep_axK π α ht hsD
      | axS _ _ _ => exact nc1ValidStep_axS π α ht hsD
      | axTop => exact nc1ValidStep_axTop π α ht hsD
      | axBotE _ => exact nc1ValidStep_axBotE π α ht hsD
      | axNegI _ => exact nc1ValidStep_axNegI π α ht hsD
      | axNegE _ => exact nc1ValidStep_axNegE π α ht hsD
      | axDNE _ => exact nc1ValidStep_axDNE π α ht hsD
      | axAndI _ _ => exact nc1ValidStep_axAndI π α ht hsD
      | axAndEL _ _ => exact nc1ValidStep_axAndEL π α ht hsD
      | axAndER _ _ => exact nc1ValidStep_axAndER π α ht hsD
      | axOrIL _ _ => exact nc1ValidStep_axOrIL π α ht hsD
      | axOrIR _ _ => exact nc1ValidStep_axOrIR π α ht hsD
      | axOrE _ _ _ => exact nc1ValidStep_axOrE π α ht hsD
  | mp _ _ _ => exact nc1ValidStep_mp π α ht hsD

private theorem nc1Cnf_hform {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) {t : Nat}
    (ht : t < π.steps.length) (hlast : t + 1 = π.steps.length) :
    nc1StepForm (clampDAGProof π).steps t = .neg (cnfToBalBForm cnf) := by
  have hclLt : t < (clampDAGProof π).steps.length := by rw [clampDAGProof]; simpa using ht
  have ht' : t = (clampDAGProof π).steps.length - 1 := by rw [clampDAGProof]; simp; omega
  dsimp only [nc1StepForm]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclLt, Option.getD_some]
  simp only [ht', ← List.getLast_eq_getElem (clampDAGProof π).nonempty, (clampDAGProof π).concl_eq]

private theorem nc1ValidCnf_andLoop {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t : Nat} (ht : t < π.steps.length) (hlast : t + 1 = π.steps.length) :
    satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
      (.bAll 11 nc1TwoA (.imp (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) (orListForm
        [ andListForm
            [ .lt (.var 11) (.var nvA), nc1At (.var 10) (.var 11) nsAnd
            , .mem (.add (.var 11) (.var 11)) nsInCnfAnd
            , .mem (.add (.add (.var 11) (.var 11)) .one) nsInCnfAnd ]
        , nc1At (.var 10) (.var 11) nsTop
        , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)) ]))) = true := by
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  let σ := nc1EncodeSigma π α
  let a := nc1HeapA π
  let F := cnfBalIdxForest (List.range cnf.length)
  let cnfF : Nat → BForm := fun i => clauseToBalBForm (cnf.getD i [])
  have hform := nc1Cnf_hform π ht hlast
  have hfull : 2 * 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ a := by
    have := nc1HeapA_step_bound π ht; rwa [hform] at this
  have hcbfEq : forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF))) = cnfToBalBForm cnf := by
    rw [cnfBalIdxForest_toBal, cnf_map_eq_range]; rfl
  have hMatch2 : bFormSubtreeMatches (.neg (cnfToBalBForm cnf)) 2
      (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))) := by
    rw [hcbfEq]; exact bFormSubtreeMatches_neg (by decide) (bFormSubtreeMatches_refl _)
  have ha2 : (2 + 1) * 4 ^ (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))).bDepth ≤ a := by
    rw [hcbfEq]
    have hpow : 4 * 4 ^ (cnfToBalBForm cnf).bDepth = 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth := by
      rw [BForm.bDepth, Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * 4 ^ (cnfToBalBForm cnf).bDepth ≤ 2 * (4 * 4 ^ (cnfToBalBForm cnf).bDepth) := by
      have hp := pow4_pos (cnfToBalBForm cnf).bDepth; omega
    exact le_trans h1 (by rw [hpow]; exact hfull)
  have hFprops := cnfForestAddrs_props cnfF (.neg (cnfToBalBForm cnf)) a F 2 (by decide) ha2 hMatch2
  have hmemCnf : ∀ m (ρ' : Nat → Nat), m < 2 * a → ρ' 11 = m →
      satSigmaB0 ρ' σ (.mem (.var 11) nsInCnfAnd) =
        (decide (m ∈ cnfForestTopAddrs 2 F) || decide (m ∈ cnfForestAndAddrs 2 F) ||
          (cnfForestLeafAddrs 2 F).any fun p => decide (p.2 = m)) := by
    intro m ρ' hm h11
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h11, nc1Lookup_inCnfAnd π α hm]
  have h2a : nc1TwoA.eval ρ σ = 2 * a := by
    change ρ nvA + ρ nvA = 2 * a; rw [show ρ nvA = a from rfl]; omega
  change (List.range (nc1TwoA.eval ρ σ)).all _ = true
  rw [h2a, List.all_eq_true]
  intro m hm
  have hmLt : m < 2 * a := List.mem_range.mp hm
  let ρm := updateEnv ρ 11 m
  change satSigmaB0 ρm σ (.imp (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) _) = true
  rw [satSigmaB0_imp]
  by_cases hmpos : 0 < m
  · by_cases hc : (decide (m ∈ cnfForestTopAddrs 2 F) || decide (m ∈ cnfForestAndAddrs 2 F) ||
        (cnfForestLeafAddrs 2 F).any fun p => decide (p.2 = m)) = true
    · have hand : satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) = true := by
        change (decide ((0 : Nat) < m) && satSigmaB0 ρm σ (.mem (.var 11) nsInCnfAnd)) = true
        rw [hmemCnf m ρm hmLt rfl, hc, decide_eq_true hmpos]; rfl
      change (!(satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd))) || _) = true
      rw [hand]; simp only [Bool.not_true, Bool.false_or]
      rw [satSigmaB0_orListForm_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
      rcases hc with (htop | handA) | ⟨p, hp1, hp2⟩
      · obtain ⟨_, _, htag⟩ := hFprops.1 m htop
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [satSigmaB0_nc1At π α ρm (.var 10) (.var 11)
          (p := fun t => match t with | .top => true | _ => false) (by dsimp only [σ, nsTop]; rfl) rfl ht hmpos hmLt]
        change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m with
          | .top => true | _ => false) = true
        rw [hform, htag]
      · obtain ⟨_, hma, htag, hcL, hcR⟩ := hFprops.2.2 m handA
        refine ⟨_, List.mem_cons_self, ?_⟩
        rw [satSigmaB0_andListForm_iff]
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hma
        · rw [satSigmaB0_nc1At π α ρm (.var 10) (.var 11)
            (p := fun t => match t with | .and => true | _ => false) (by dsimp only [σ, nsAnd]; rfl) rfl ht hmpos hmLt]
          change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m with
            | .and => true | _ => false) = true
          rw [hform, htag]
        · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [show ρm 11 = m from rfl, show m + m = 2 * m by omega, nc1Lookup_inCnfAnd π α (by omega)]
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          simpa only [or_assoc] using hcL
        · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [show ρm 11 = m from rfl, show m + m + 1 = 2 * m + 1 by omega, nc1Lookup_inCnfAnd π α (by omega)]
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          simpa only [or_assoc] using hcR
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
          show ρm nvC = cnf.length from rfl, List.any_eq_true]
        have hi : p.1 < cnf.length := cnfForestLeafAddrs_mem_lt cnf.length p.1 p.2 hp1
        refine ⟨p.1, List.mem_range.mpr hi, ?_⟩
        dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
        rw [show updateEnv ρm 12 p.1 nvA = a from rfl,
          show updateEnv ρm 12 p.1 12 = p.1 from rfl,
          show updateEnv ρm 12 p.1 11 = m from rfl,
          ← Nat.two_mul a, nc1Lookup_clauseRoot π α hi hmLt, ← hp2]
        exact decide_eq_true hp1
    · have hcF : (decide (m ∈ cnfForestTopAddrs 2 F) || decide (m ∈ cnfForestAndAddrs 2 F) ||
          (cnfForestLeafAddrs 2 F).any fun p => decide (p.2 = m)) = false :=
        Bool.eq_false_iff.mpr hc
      have hand : satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) = false := by
        change (decide ((0 : Nat) < m) && satSigmaB0 ρm σ (.mem (.var 11) nsInCnfAnd)) = false
        rw [hmemCnf m ρm hmLt rfl, hcF, Bool.and_false]
      change (!(satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd))) || _) = true
      rw [hand]; rfl
  · have hand : satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) = false := by
      change (decide ((0 : Nat) < m) && satSigmaB0 ρm σ (.mem (.var 11) nsInCnfAnd)) = false
      rw [decide_eq_false hmpos, Bool.false_and]
    change (!(satSigmaB0 ρm σ (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd))) || _) = true
    rw [hand]; rfl

private theorem nc1ValidCnf_clauseShape {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t i : Nat} (ht : t < π.steps.length) (hlast : t + 1 = π.steps.length) (hiLt : i < cnf.length) :
    let ρi := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 12 i
    satSigmaB0 ρi (nc1EncodeSigma π α)
      (andListForm
        [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)))
        , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
            (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))
                    (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 18)))
              (.eq (.var 11) (.var 18))))
        , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
            [ .imp (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))
                (mem2D nsInClause nc1TwoA (.var 12) (.var 11))
            , .imp (.and (mem2D nsInClause nc1TwoA (.var 12) (.var 11))
                    (.neg (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))))
                (.and (.le (numConst 2) (.var 11))
                  (.bEx 13 (.var 11)
                    (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                            (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                      (andListForm
                        [ .lt (.var 13) (.var nvA)
                        , mem2D nsInClause nc1TwoA (.var 12) (.var 13)
                        , nc1At (.var 10) (.var 13) nsOr ])))) ])) ]) = true := by
  let ρi := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 12 i
  let σ := nc1EncodeSigma π α
  let a := nc1HeapA π
  let F := cnfBalIdxForest (List.range cnf.length)
  let cnfF : Nat → BForm := fun k => clauseToBalBForm (cnf.getD k [])
  have hform := nc1Cnf_hform π ht hlast
  have hfull : 2 * 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ a := by
    have := nc1HeapA_step_bound π ht; rwa [hform] at this
  have hcbfEq : forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF))) = cnfToBalBForm cnf := by
    rw [cnfBalIdxForest_toBal, cnf_map_eq_range]; rfl
  have hMatch2 : bFormSubtreeMatches (.neg (cnfToBalBForm cnf)) 2
      (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))) := by
    rw [hcbfEq]; exact bFormSubtreeMatches_neg (by decide) (bFormSubtreeMatches_refl _)
  have ha2 : (2 + 1) * 4 ^ (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))).bDepth ≤ a := by
    rw [hcbfEq]
    have hpow : 4 * 4 ^ (cnfToBalBForm cnf).bDepth = 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth := by
      rw [BForm.bDepth, Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * 4 ^ (cnfToBalBForm cnf).bDepth ≤ 2 * (4 * 4 ^ (cnfToBalBForm cnf).bDepth) := by
      have hp := pow4_pos (cnfToBalBForm cnf).bDepth; omega
    exact le_trans h1 (by rw [hpow]; exact hfull)
  have hFprops := cnfForestAddrs_props cnfF (.neg (cnfToBalBForm cnf)) a F 2 (by decide) ha2 hMatch2
  obtain ⟨r, hrMem, hrUniq⟩ := cnfForestLeafAddrs_unique cnf.length i hiLt
  obtain ⟨hrPos, hrBound, hrMatch⟩ := hFprops.2.1 (i, r) hrMem
  dsimp only at hrBound hrMatch
  have hrLtA : r < a := by
    have hp := pow4_pos (cnfF i).bDepth
    have : r + 1 ≤ (r + 1) * 4 ^ (cnfF i).bDepth := Nat.le_mul_of_pos_right _ hp
    omega
  have hrLt : r < 2 * a := by omega
  have hbProps := balOrAddrs_props (.neg (cnfToBalBForm cnf)) a (cnf.getD i []) r hrPos hrBound hrMatch
  have hcrIff : ∀ m (ρ' : Nat → Nat), m < 2 * a → ρ' 12 = i → ρ' 11 = m → ρ' nvA = a →
      satSigmaB0 ρ' σ (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)) = decide (m = r) := by
    intro m ρ' hm h12 h11 hA'
    dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
    rw [hA', h12, h11, ← Nat.two_mul a, nc1Lookup_clauseRoot π α hiLt hm]
    exact decide_eq_decide.mpr ⟨fun h => hrUniq m h, fun h => h ▸ hrMem⟩
  have hicIff : ∀ m (ρ' : Nat → Nat), m < 2 * a → ρ' 12 = i → ρ' 11 = m → ρ' nvA = a →
      satSigmaB0 ρ' σ (mem2D nsInClause nc1TwoA (.var 12) (.var 11)) =
        decide (m ∈ (balOrAddrs r (cnf.getD i [])).1) := by
    intro m ρ' hm h12 h11 hA'
    dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
    rw [hA', h12, h11, ← Nat.two_mul a, nc1Lookup_inClause π α hiLt hm]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨p, hp1, hp2, hp3⟩ => ?_, fun h => ⟨(i, r), hrMem, rfl, h⟩⟩
    have heq : p.2 = r := hrUniq p.2 (hp2 ▸ hp1)
    rw [heq] at hp3; exact hp3
  have h2a_i : nc1TwoA.eval ρi σ = 2 * a := by
    change ρi nvA + ρi nvA = 2 * a; rw [show ρi nvA = a from rfl]; omega
  rw [satSigmaB0_andListForm_iff]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · change (List.range (nc1TwoA.eval ρi σ)).any _ = true
    rw [h2a_i, List.any_eq_true]
    refine ⟨r, List.mem_range.mpr hrLt, ?_⟩
    change satSigmaB0 (updateEnv ρi 11 r) σ
      (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))) = true
    rw [satSigmaB0, Bool.and_eq_true]
    exact ⟨by simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hrPos,
      by rw [hcrIff r (updateEnv ρi 11 r) hrLt rfl rfl rfl]; exact decide_eq_true rfl⟩
  · change (List.range (nc1TwoA.eval ρi σ)).all _ = true
    rw [h2a_i, List.all_eq_true]; intro m₁ hm₁
    have hm₁Lt : m₁ < 2 * a := List.mem_range.mp hm₁
    have h2a_m1 : nc1TwoA.eval (updateEnv ρi 11 m₁) σ = 2 * a := by
      change updateEnv ρi 11 m₁ nvA + updateEnv ρi 11 m₁ nvA = 2 * a
      rw [show updateEnv ρi 11 m₁ nvA = a from rfl]; omega
    change (List.range (nc1TwoA.eval (updateEnv ρi 11 m₁) σ)).all _ = true
    rw [h2a_m1, List.all_eq_true]; intro m₂ hm₂
    have hm₂Lt : m₂ < 2 * a := List.mem_range.mp hm₂
    change satSigmaB0 (updateEnv (updateEnv ρi 11 m₁) 18 m₂) σ _ = true
    rw [satSigmaB0_imp]
    let ρm := updateEnv (updateEnv ρi 11 m₁) 18 m₂
    by_cases hmEq : m₁ = r ∧ m₂ = r
    · rw [Bool.or_eq_true]; right
      change decide (m₁ = m₂) = true
      exact decide_eq_true (by omega)
    · have hdisj : satSigmaB0 ρm σ (.and (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))
          (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 18))) = false := by
        dsimp only [satSigmaB0]
        rw [Bool.and_eq_false_iff, hcrIff m₁ ρm hm₁Lt rfl rfl rfl]
        by_cases h1 : m₁ = r
        · have h2 : m₂ ≠ r := fun h => hmEq ⟨h1, h⟩
          right
          dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA, ρm]
          rw [show updateEnv (updateEnv ρi 11 m₁) 18 m₂ nvA = a from rfl,
            show updateEnv (updateEnv ρi 11 m₁) 18 m₂ 12 = i from rfl,
            show updateEnv (updateEnv ρi 11 m₁) 18 m₂ 18 = m₂ from rfl,
            ← Nat.two_mul a, nc1Lookup_clauseRoot π α hiLt hm₂Lt]
          exact decide_eq_false fun h => h2 (hrUniq m₂ h)
        · left; exact decide_eq_false h1
      rw [hdisj]; rfl
  · change (List.range (nc1TwoA.eval ρi σ)).all _ = true
    rw [h2a_i, List.all_eq_true]; intro m hm
    have hmLt : m < 2 * a := List.mem_range.mp hm
    let ρm := updateEnv ρi 11 m
    change satSigmaB0 ρm σ (.imp (.lt .zero (.var 11)) _) = true
    rw [satSigmaB0_imp]
    by_cases hmpos : 0 < m
    · rw [show satSigmaB0 ρm σ (.lt .zero (.var 11)) = true from
        decide_eq_true (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hmpos)]
      simp only [Bool.not_true, Bool.false_or]
      rw [satSigmaB0_andListForm_iff]
      intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [satSigmaB0_imp, hcrIff m ρm hmLt rfl rfl rfl, hicIff m ρm hmLt rfl rfl rfl]
        by_cases hmr : m = r
        · subst hmr; rw [decide_eq_true rfl, decide_eq_true hbProps.1]; rfl
        · rw [decide_eq_false hmr]; rfl
      · rw [satSigmaB0_imp]
        change (!(satSigmaB0 ρm σ (mem2D nsInClause nc1TwoA (.var 12) (.var 11)) &&
          !(satSigmaB0 ρm σ (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)))) || _) = true
        rw [hicIff m ρm hmLt rfl rfl rfl, hcrIff m ρm hmLt rfl rfl rfl]
        by_cases hcond : m ∈ (balOrAddrs r (cnf.getD i [])).1 ∧ m ≠ r
        · rw [decide_eq_true hcond.1, decide_eq_false hcond.2]
          simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or]
          obtain ⟨_, hne⟩ := hbProps.2.1 m hcond.1
          obtain ⟨h2m, p, hpm, hpar, hpa, hpin, hptag⟩ := hne hcond.2
          rw [satSigmaB0, Bool.and_eq_true]
          refine ⟨by
            change decide ((numConst 2).evalLen ρm (fun X => (σ X).length) ≤ m) = true
            rw [numConst_evalLen]; exact decide_eq_true h2m, ?_⟩
          simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.any_eq_true]
          refine ⟨p, List.mem_range.mpr hpm, ?_⟩
          let ρp := updateEnv ρm 13 p
          have hpLt : p < 2 * a := by omega
          have hp0 : 0 < p := by rcases hpar with h | h <;> omega
          change satSigmaB0 ρp σ (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
              (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one))) _) = true
          rw [satSigmaB0, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · change (decide (m = p + p) || decide (m = p + p + 1)) = true
            rcases hpar with h | h <;> simp only [h, Bool.or_eq_true, decide_eq_true_eq]
            · left; omega
            · right; omega
          · rw [satSigmaB0_andListForm_iff]
            intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hpa
            · dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
              rw [show ρp nvA = a from rfl, show ρp 12 = i from rfl, show ρp 13 = p from rfl,
                ← Nat.two_mul a, nc1Lookup_inClause π α hiLt hpLt]
              simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨(i, r), hrMem, rfl, hpin⟩
            · rw [satSigmaB0_nc1At π α ρp (.var 10) (.var 13)
                (p := fun t => match t with | .or => true | _ => false)
                (by dsimp only [σ, nsOr]; rfl) rfl ht hp0 hpLt]
              change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 p with
                | .or => true | _ => false) = true
              rw [hform, hptag]
        · have hfalse : (decide (m ∈ (balOrAddrs r (cnf.getD i [])).1) && !decide (m = r)) = false := by
            by_cases hmIn : m ∈ (balOrAddrs r (cnf.getD i [])).1
            · have hmr : m = r := Classical.byContradiction fun hne => hcond ⟨hmIn, hne⟩
              rw [decide_eq_true hmr]; simp
            · rw [decide_eq_false hmIn, Bool.false_and]
          rw [hfalse]; rfl
    · rw [show satSigmaB0 ρm σ (.lt .zero (.var 11)) = false from
        decide_eq_false (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hmpos)]
      rfl

private theorem nc1ValidCnf_clauseLits {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {t i : Nat} (ht : t < π.steps.length) (hlast : t + 1 = π.steps.length) (hiLt : i < cnf.length) :
    let ρi := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 12 i
    satSigmaB0 ρi (nc1EncodeSigma π α)
      (.bAll 19 (.var nvN) (andListForm
        [ .imp (mem2D sCPos (.var nvN) (.var 12) (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11)
              , mem2D nsInClause nc1TwoA (.var 12) (.var 11)
              , nc1At (.var 10) (.var 11) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19) ]))
        , .imp (mem2D sCNeg (.var nvN) (.var 12) (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
              , mem2D nsInClause nc1TwoA (.var 12) (.var 11)
              , nc1At (.var 10) (.var 11) nsNeg
              , nc1At (.var 10) (.add (.var 11) (.var 11)) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN)
                  (.add (.var 11) (.var 11)) (.var 10) (.var 19) ])) ])) = true := by
  let ρi := updateEnv (updateEnv (nc1EncodeRho π) 10 t) 12 i
  let σ := nc1EncodeSigma π α
  let a := nc1HeapA π
  let F := cnfBalIdxForest (List.range cnf.length)
  let cnfF : Nat → BForm := fun k => clauseToBalBForm (cnf.getD k [])
  have hform := nc1Cnf_hform π ht hlast
  have hfull : 2 * 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ a := by
    have := nc1HeapA_step_bound π ht; rwa [hform] at this
  have hcbfEq : forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF))) = cnfToBalBForm cnf := by
    rw [cnfBalIdxForest_toBal, cnf_map_eq_range]; rfl
  have hMatch2 : bFormSubtreeMatches (.neg (cnfToBalBForm cnf)) 2
      (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))) := by
    rw [hcbfEq]; exact bFormSubtreeMatches_neg (by decide) (bFormSubtreeMatches_refl _)
  have ha2 : (2 + 1) * 4 ^ (forestForm (F.map (Option.map (CNFIdxTree.toBalTree cnfF)))).bDepth ≤ a := by
    rw [hcbfEq]
    have hpow : 4 * 4 ^ (cnfToBalBForm cnf).bDepth = 4 ^ (BForm.neg (cnfToBalBForm cnf)).bDepth := by
      rw [BForm.bDepth, Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * 4 ^ (cnfToBalBForm cnf).bDepth ≤ 2 * (4 * 4 ^ (cnfToBalBForm cnf).bDepth) := by
      have hp := pow4_pos (cnfToBalBForm cnf).bDepth; omega
    exact le_trans h1 (by rw [hpow]; exact hfull)
  have hFprops := cnfForestAddrs_props cnfF (.neg (cnfToBalBForm cnf)) a F 2 (by decide) ha2 hMatch2
  obtain ⟨r, hrMem, hrUniq⟩ := cnfForestLeafAddrs_unique cnf.length i hiLt
  obtain ⟨hrPos, hrBound, hrMatch⟩ := hFprops.2.1 (i, r) hrMem
  have hbProps := balOrAddrs_props (.neg (cnfToBalBForm cnf)) a (cnf.getD i []) r hrPos hrBound hrMatch
  have hicIff : ∀ m (ρ' : Nat → Nat), m < 2 * a → ρ' 12 = i → ρ' 11 = m → ρ' nvA = a →
      satSigmaB0 ρ' σ (mem2D nsInClause nc1TwoA (.var 12) (.var 11)) =
        decide (m ∈ (balOrAddrs r (cnf.getD i [])).1) := by
    intro m ρ' hm h12 h11 hA'
    dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA]
    rw [hA', h12, h11, ← Nat.two_mul a, nc1Lookup_inClause π α hiLt hm]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨p, hp1, hp2, hp3⟩ => ?_, fun h => ⟨(i, r), hrMem, rfl, h⟩⟩
    have heq : p.2 = r := hrUniq p.2 (hp2 ▸ hp1)
    rw [heq] at hp3; exact hp3
  simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true]
  intro v hv
  have hvLt : v < n := List.mem_range.mp hv
  let ρv := updateEnv ρi 19 v
  have h2a_v : nc1TwoA.eval ρv σ = 2 * a := by
    change ρv nvA + ρv nvA = 2 * a; rw [show ρv nvA = a from rfl]; omega
  rw [satSigmaB0_andListForm_iff]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · change satSigmaB0 ρv σ (.imp (mem2D sCPos (.var nvN) (.var 12) (.var 19)) _) = true
    rw [satSigmaB0_imp]
    have hposLookup : satSigmaB0 ρv σ (mem2D sCPos (.var nvN) (.var 12) (.var 19)) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true) := by
      dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      rw [show ρv nvN = n from rfl, show ρv 12 = i from rfl, show ρv 19 = v from rfl,
        nc1Lookup_cPos π α hiLt hvLt]
    rw [hposLookup]
    by_cases hex : ∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true
    · rw [decide_eq_true hex]; simp only [Bool.not_true, Bool.false_or]
      obtain ⟨l, hlMem, hlv, hls⟩ := hex
      obtain ⟨m, hm0, hmb, hmin, hmSub⟩ := hbProps.2.2 l hlMem
      have hlit : litToBForm l = .var v := by dsimp only [litToBForm]; rw [hls, hlv]; rfl
      rw [hlit] at hmb hmSub
      have hmA : m < a := by simp only [BForm.bDepth, Nat.pow_zero, Nat.mul_one] at hmb; omega
      have hmLt : m < 2 * a := by omega
      change (List.range (nc1TwoA.eval ρv σ)).any _ = true
      rw [h2a_v, List.any_eq_true]
      refine ⟨m, List.mem_range.mpr hmLt, ?_⟩
      let ρm := updateEnv ρv 11 m
      rw [satSigmaB0_andListForm_iff]
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hm0
      · exact (hicIff m ρm hmLt rfl rfl rfl).symm ▸ decide_eq_true hmin
      · rw [satSigmaB0_nc1At π α ρm (.var 10) (.var 11)
          (p := fun t => match t with | .var _ => true | _ => false)
          (by dsimp only [σ, nsVar]; rfl) rfl ht hm0 hmLt]
        change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m with
          | .var _ => true | _ => false) = true
        rw [hform, bFormHeapTag_of_match hm0 hmSub]
      · rw [satSigmaB0_nc1VarLit π α ρm (.var 10) (.var 11) (.var 19) rfl rfl ht hm0 hmLt hvLt]
        change decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m = .var v) = true
        rw [hform, bFormHeapTag_of_match hm0 hmSub]
        exact decide_eq_true rfl
    · rw [decide_eq_false hex]; rfl
  · change satSigmaB0 ρv σ (.imp (mem2D sCNeg (.var nvN) (.var 12) (.var 19)) _) = true
    rw [satSigmaB0_imp]
    have hnegLookup : satSigmaB0 ρv σ (mem2D sCNeg (.var nvN) (.var 12) (.var 19)) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false) := by
      dsimp only [mem2D, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      rw [show ρv nvN = n from rfl, show ρv 12 = i from rfl, show ρv 19 = v from rfl,
        nc1Lookup_cNeg π α hiLt hvLt]
    rw [hnegLookup]
    by_cases hex : ∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false
    · rw [decide_eq_true hex]; simp only [Bool.not_true, Bool.false_or]
      obtain ⟨l, hlMem, hlv, hls⟩ := hex
      obtain ⟨m, hm0, hmb, hmin, hmSub⟩ := hbProps.2.2 l hlMem
      have hlit : litToBForm l = .neg (.var v) := by dsimp only [litToBForm]; rw [hls, hlv]; rfl
      rw [hlit] at hmb hmSub
      have hmA : m < a := by simp only [BForm.bDepth] at hmb; omega
      have hmLt : m < 2 * a := by omega
      have hm2Sub := bFormSubtreeMatches_neg hm0 hmSub
      change (List.range (nc1TwoA.eval ρv σ)).any _ = true
      rw [h2a_v, List.any_eq_true]
      refine ⟨m, List.mem_range.mpr hmLt, ?_⟩
      let ρm := updateEnv ρv 11 m
      rw [satSigmaB0_andListForm_iff]
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hm0
      · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hmA
      · exact (hicIff m ρm hmLt rfl rfl rfl).symm ▸ decide_eq_true hmin
      · rw [satSigmaB0_nc1At π α ρm (.var 10) (.var 11)
          (p := fun t => match t with | .neg => true | _ => false)
          (by dsimp only [σ, nsNeg]; rfl) rfl ht hm0 hmLt]
        change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 m with
          | .neg => true | _ => false) = true
        rw [hform, bFormHeapTag_of_match hm0 hmSub]
      · rw [satSigmaB0_nc1At π α ρm (.var 10) (.add (.var 11) (.var 11))
          (p := fun t => match t with | .var _ => true | _ => false)
          (by dsimp only [σ, nsVar]; rfl) rfl ht
          (by change 1 ≤ m + m; omega) (by change m + m < 2 * a; omega)]
        change (match bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 (m + m) with
          | .var _ => true | _ => false) = true
        rw [show m + m = 2 * m by omega, hform, bFormHeapTag_of_match (by omega : 0 < 2 * m) hm2Sub]
      · rw [satSigmaB0_nc1VarLit π α ρm (.var 10) (.add (.var 11) (.var 11)) (.var 19) rfl rfl ht
          (by change 1 ≤ m + m; omega) (by change m + m < 2 * a; omega) hvLt]
        change decide (bFormHeapTag (nc1StepForm (clampDAGProof π).steps t) 1 (m + m) = .var v) = true
        rw [show m + m = 2 * m by omega, hform, bFormHeapTag_of_match (by omega : 0 < 2 * m) hm2Sub]
        exact decide_eq_true rfl
    · rw [decide_eq_false hex]; rfl

private theorem nc1Code_valid_cnf {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    ∀ t < π.steps.length, t + 1 = π.steps.length →
      let ρ := updateEnv (nc1EncodeRho π) 10 t
      satSigmaB0 ρ (nc1EncodeSigma π α)
        (andListForm
          [ nc1At (.var 10) .one nsNeg
          , .mem (numConst 2) nsInCnfAnd
          , .bAll 11 nc1TwoA (.imp (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) (orListForm
              [ andListForm
                  [ .lt (.var 11) (.var nvA), nc1At (.var 10) (.var 11) nsAnd
                  , .mem (.add (.var 11) (.var 11)) nsInCnfAnd
                  , .mem (.add (.add (.var 11) (.var 11)) .one) nsInCnfAnd ]
              , nc1At (.var 10) (.var 11) nsTop
              , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)) ]))
          , .bAll 12 (.var nvC) (andListForm
              [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)))
              , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
                  (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))
                          (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 18)))
                    (.eq (.var 11) (.var 18))))
              , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
                  [ .imp (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))
                      (mem2D nsInClause nc1TwoA (.var 12) (.var 11))
                  , .imp (.and (mem2D nsInClause nc1TwoA (.var 12) (.var 11))
                          (.neg (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11))))
                      (.and (.le (numConst 2) (.var 11))
                        (.bEx 13 (.var 11)
                          (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                                  (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                            (andListForm
                              [ .lt (.var 13) (.var nvA)
                              , mem2D nsInClause nc1TwoA (.var 12) (.var 13)
                              , nc1At (.var 10) (.var 13) nsOr ])))) ]))
              , .bAll 19 (.var nvN) (andListForm
                  [ .imp (mem2D sCPos (.var nvN) (.var 12) (.var 19))
                      (.bEx 11 nc1TwoA (andListForm
                        [ .lt .zero (.var 11)
                        , mem2D nsInClause nc1TwoA (.var 12) (.var 11)
                        , nc1At (.var 10) (.var 11) nsVar
                        , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var 10) (.var 19) ]))
                  , .imp (mem2D sCNeg (.var nvN) (.var 12) (.var 19))
                      (.bEx 11 nc1TwoA (andListForm
                        [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
                        , mem2D nsInClause nc1TwoA (.var 12) (.var 11)
                        , nc1At (.var 10) (.var 11) nsNeg
                        , nc1At (.var 10) (.add (.var 11) (.var 11)) nsVar
                        , mem3D nsVarLit (.var nvM) (.var nvN)
                            (.add (.var 11) (.var 11)) (.var 10) (.var 19) ])) ]) ]) ]) = true := by
  intro t ht hlast
  let ρ := updateEnv (nc1EncodeRho π) 10 t
  let σ := nc1EncodeSigma π α
  let F := cnfBalIdxForest (List.range cnf.length)
  have hform := nc1Cnf_hform π ht hlast
  rw [satSigmaB0_andListForm_iff]
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact nc1Step_atK π α (r := 1) (X := nsNeg) (p := fun t => match t with | .neg => true | _ => false)
      (sub := .neg (cnfToBalBForm cnf)) ht hform (by dsimp only [nsNeg]; rfl) (by decide)
      (by have := nc1HeapA_ge_64 π; omega) (bFormSubtreeMatches_refl _) rfl
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    rw [numConst_evalLen, nc1Lookup_inCnfAnd π α (by have := nc1HeapA_ge_64 π; omega)]
    rcases cnfForestAddrs_root F 2 with h1 | h2 | ⟨p, hp1, hp2⟩
    · simp [F, h1]
    · simp [F, h2]
    · simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨p, hp1, hp2⟩
  · exact nc1ValidCnf_andLoop π α ht hlast
  · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true]
    intro i hi
    have hiLt : i < cnf.length := List.mem_range.mp hi
    have hShape := (satSigmaB0_andListForm_iff _ _ _).mp
      (nc1ValidCnf_clauseShape π α ht hlast hiLt)
    have hLits := nc1ValidCnf_clauseLits π α ht hlast hiLt
    rw [satSigmaB0_andListForm_iff]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hShape _ List.mem_cons_self
    · exact hShape _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hShape _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hLits

private theorem nc1Code_satCNF_iff {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    cnf.eval α = true ↔ satSigmaB0 (nc1EncodeRho π) (nc1EncodeSigma π α) pktSatCNF = true := by
  dsimp only [pktSatCNF, CNF.eval, satSigmaB0, NumTerm.eval, NumTerm.evalLen, vC, vN]
  rw [show nc1EncodeRho π 1 = cnf.length from rfl, List.all_eq_true, List.all_eq_true]
  refine ⟨fun h i hi => ?_, fun h C hC => ?_⟩
  · have hiLt : i < cnf.length := List.mem_range.mp hi
    have hCi : (cnf.getD i []).eval α = true := by
      have hm := h (cnf.getD i []) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
        exact List.getElem_mem hiLt)
      exact hm
    dsimp only [Clause.eval] at hCi
    obtain ⟨l, hlMem, hlEval⟩ := List.any_eq_true.mp hCi
    rw [List.any_eq_true]
    refine ⟨l.var.val, List.mem_range.mpr l.var.isLt, ?_⟩
    let ρ' := updateEnv (updateEnv (nc1EncodeRho π) 11 i) 19 l.var.val
    change satSigmaB0 ρ' (nc1EncodeSigma π α)
      (.or (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
        (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))) = true
    dsimp only [satSigmaB0, mem2D, NumTerm.eval, NumTerm.evalLen, vN]
    rw [show ρ' 0 = n from rfl, show ρ' 11 = i from rfl, show ρ' 19 = l.var.val from rfl,
      nc1Lookup_cPos π α hiLt l.var.isLt, nc1Lookup_cNeg π α hiLt l.var.isLt, nc1Lookup_alpha π α l.var.isLt]
    dsimp only [Lit.eval] at hlEval
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_true_eq]
    cases hs : l.sign <;> simp [hs] at hlEval
    · right; exact ⟨⟨l, hlMem, rfl, hs⟩, hlEval⟩
    · left; exact ⟨⟨l, hlMem, rfl, hs⟩, hlEval⟩
  · obtain ⟨i, hiLt, rfl⟩ := List.mem_iff_getElem.mp hC
    have hs := h i (List.mem_range.mpr hiLt)
    rw [List.any_eq_true] at hs
    obtain ⟨v, hv, hsat⟩ := hs
    have hvLt : v < n := List.mem_range.mp hv
    let ρ' := updateEnv (updateEnv (nc1EncodeRho π) 11 i) 19 v
    change satSigmaB0 ρ' (nc1EncodeSigma π α)
      (.or (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
        (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))) = true at hsat
    dsimp only [satSigmaB0, mem2D, NumTerm.eval, NumTerm.evalLen, vN] at hsat
    rw [show ρ' 0 = n from rfl, show ρ' 11 = i from rfl, show ρ' 19 = v from rfl,
      nc1Lookup_cPos π α hiLt hvLt, nc1Lookup_cNeg π α hiLt hvLt, nc1Lookup_alpha π α hvLt] at hsat
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsat
    dsimp only [Clause.eval]; rw [List.any_eq_true]
    rcases hsat with ⟨⟨l, hlMem, hlv, hls⟩, hα⟩ | ⟨⟨l, hlMem, hlv, hls⟩, hα⟩
    · have hlMem' : l ∈ cnf[i] := by
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some] using hlMem
      refine ⟨l, hlMem', ?_⟩
      have hvarEq : l.var = ⟨v, hvLt⟩ := Fin.ext hlv
      dsimp only [Lit.eval]; rw [hls, hvarEq, hα]; rfl
    · have hlMem' : l ∈ cnf[i] := by
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some] using hlMem
      refine ⟨l, hlMem', ?_⟩
      have hvarEq : l.var = ⟨v, hvLt⟩ := Fin.ext hlv
      dsimp only [Lit.eval]; rw [hls, hvarEq, hα]; rfl

/-- **Constructive Adequacy of `NC¹`-Frege Proof Encoding (`nc1Code_adequate`):**
Every `DAGFregeProof` refuting `cnfToBalBForm cnf` and assignment `α : Fin n → Bool` produce bounded
environments `(nc1EncodeRho π, nc1EncodeSigma π α)` satisfying `nc1LenCtx`, `nc1ValidCode`, and
`cnf.eval α = true ↔ pktSatCNF`. -/
theorem nc1Code_adequate {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) :
    (∀ x, nc1EncodeRho π x ≤ max 64 (2 * 4 ^ π.dagMaxDepth) + π.dagSize + cnf.length + n) ∧
    (∀ p ∈ nc1LenCtx,
      (nc1EncodeSigma π α p.1).length = p.2.eval (nc1EncodeRho π) (nc1EncodeSigma π α)) ∧
    satSigmaB0 (nc1EncodeRho π) (nc1EncodeSigma π α) nc1ValidCode = true ∧
    (cnf.eval α = true ↔ satSigmaB0 (nc1EncodeRho π) (nc1EncodeSigma π α) pktSatCNF = true) := by
  refine ⟨?_, nc1EncodeSigma_lengths π α, ?_, nc1Code_satCNF_iff π α⟩
  · intro x
    have hM : π.steps.length ≤ π.dagSize := π.length_le_dagSize
    rcases x with _ | _ | _ | _ | x <;> simp only [nc1EncodeRho, nc1HeapA] <;> omega
  · rw [nc1ValidCode, satSigmaB0_andListForm_iff]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, numConst_evalLen,
        show nc1EncodeRho π nvA = nc1HeapA π from rfl]
      exact decide_eq_true (nc1HeapA_ge_64 π)
    · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
        show nc1EncodeRho π nvM = π.steps.length from rfl]
      exact decide_eq_true (list_length_pos_of_ne_nil π.nonempty)
    · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, nc1TwoA,
        show ∀ t, updateEnv (nc1EncodeRho π) 10 t nvA = nc1HeapA π from fun _ => rfl,
        show nc1EncodeRho π nvM = π.steps.length from rfl, List.all_eq_true]
      intro t ht m hm
      have htLt : t < π.steps.length := List.mem_range.mp ht
      have hmLt : m < 2 * nc1HeapA π := by
        have := List.mem_range.mp hm; omega
      change satSigmaB0 (updateEnv (updateEnv (nc1EncodeRho π) 10 t) 11 m) (nc1EncodeSigma π α)
        (.imp (.lt .zero (.var 11)) _) = true
      rw [satSigmaB0_imp]
      by_cases hm0 : 0 < m
      · rw [show satSigmaB0 (updateEnv (updateEnv (nc1EncodeRho π) 10 t) 11 m) (nc1EncodeSigma π α)
            (.lt .zero (.var 11)) = true from decide_eq_true (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hm0)]
        simp only [Bool.not_true, Bool.false_or]
        exact nc1Code_valid_nodes π α t htLt m hmLt hm0
      · rw [show satSigmaB0 (updateEnv (updateEnv (nc1EncodeRho π) 10 t) 11 m) (nc1EncodeSigma π α)
            (.lt .zero (.var 11)) = false from
            decide_eq_false (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hm0)]
        rfl
    · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
        show nc1EncodeRho π nvM = π.steps.length from rfl, List.all_eq_true]
      intro t ht
      exact nc1Code_valid_steps π α t (List.mem_range.mp ht)
    · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
        show nc1EncodeRho π nvM = π.steps.length from rfl, List.all_eq_true]
      intro t ht
      have htLt : t < π.steps.length := List.mem_range.mp ht
      change satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
        (.imp (.eq (.add (.var 10) .one) (.var nvM)) _) = true
      rw [satSigmaB0_imp]
      by_cases hlast : t + 1 = π.steps.length
      · rw [show satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
            (.eq (.add (.var 10) .one) (.var nvM)) = true from
            decide_eq_true (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hlast)]
        simp only [Bool.not_true, Bool.false_or]
        exact nc1Code_valid_cnf π α t htLt hlast
      · rw [show satSigmaB0 (updateEnv (nc1EncodeRho π) 10 t) (nc1EncodeSigma π α)
            (.eq (.add (.var 10) .one) (.var nvM)) = false from
            decide_eq_false (by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact hlast)]
        rfl

/-- **Polynomial Numeric Bound for Logarithmic-Depth `NC¹`-Frege (`nc1Code_adequate_logDepth`):**
When `π` lies in `logDepthFregeCNFSystem C₁ C₂`, every numeric dimension in `nc1EncodeRho π.1` is
polynomially bounded in `π.1.dagSize + cnf.length + n`. -/
theorem nc1Code_adequate_logDepth {C₁ C₂ n : Nat} {cnf : CNF n}
    (π : (logDepthFregeCNFSystem C₁ C₂).Proof cnf) (α : Fin n → Bool) :
    (∀ x, nc1EncodeRho π.1 x ≤
        64 + 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) + π.1.dagSize + cnf.length + n) ∧
    (∀ p ∈ nc1LenCtx,
      (nc1EncodeSigma π.1 α p.1).length = p.2.eval (nc1EncodeRho π.1) (nc1EncodeSigma π.1 α)) ∧
    satSigmaB0 (nc1EncodeRho π.1) (nc1EncodeSigma π.1 α) nc1ValidCode = true ∧
    (cnf.eval α = true ↔ satSigmaB0 (nc1EncodeRho π.1) (nc1EncodeSigma π.1 α) pktSatCNF = true) := by
  obtain ⟨hbound, hlen, hval, hsat⟩ := nc1Code_adequate π.1 α
  have hlog : 2 ^ Nat.log2 (π.1.dagSize + 2) ≤ π.1.dagSize + 2 := Nat.log2_self_le (by omega)
  have h4log : 4 ^ Nat.log2 (π.1.dagSize + 2) ≤ (π.1.dagSize + 2) ^ 2 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hlog 2
  have hpowD : 4 ^ π.1.dagMaxDepth ≤ 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) := by
    calc 4 ^ π.1.dagMaxDepth ≤ 4 ^ (C₁ * Nat.log2 (π.1.dagSize + 2) + C₂) :=
          Nat.pow_le_pow_right (by decide) π.2
      _ = 4 ^ (C₁ * Nat.log2 (π.1.dagSize + 2)) * 4 ^ C₂ := Nat.pow_add _ _ _
      _ = 4 ^ C₂ * (4 ^ Nat.log2 (π.1.dagSize + 2)) ^ C₁ := by
          rw [Nat.mul_comm C₁, Nat.pow_mul, Nat.mul_comm]
      _ ≤ 4 ^ C₂ * ((π.1.dagSize + 2) ^ 2) ^ C₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4log C₁)
      _ = 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) := by rw [← Nat.pow_mul]
  have hA : max 64 (2 * 4 ^ π.1.dagMaxDepth) ≤ 64 + 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) := by
    have : 2 * 4 ^ π.1.dagMaxDepth ≤ 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) := by
      calc 2 * 4 ^ π.1.dagMaxDepth ≤ 2 * (4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁)) :=
            Nat.mul_le_mul_left 2 hpowD
        _ = 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) := (Nat.mul_assoc _ _ _).symm
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨fun x => le_trans (hbound x) (by omega), hlen, hval, hsat⟩

end PNP.VNC1FregeReflection

