/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kucera23BCTAndMVSDNNFCore

/-!
# Compiling Binary Constraint Trees to Smooth Structured DNNFs (`Kučera 2023`, `Theorem 9`)

Formalizes Section 3 (`Lemmas 11–13`, `Theorem 9`) and the Section 6 determinism observation of
Petr Kučera, *"Binary Constraint Trees and Structured Decomposability"* (*29th CP 2023*, LIPIcs
Vol. 280, Art. 22, pp. 22:1–22:19, `doi:10.4230/LIPIcs.CP.2023.22`):

1. **Bottom-Up Dead-Branch-Filtered Compilation (`Lemmas 11–13`):** Filtering unreachable/dead
   `0`-branches bottom-up in step `(A2a)` preserves smoothness even when dead and live child
   subcircuits mix, yields a deterministic smooth structured DNNF prior to forgetting, and satisfies
   the exact bounds `(3m - 2)d + 1` nodes and `(2m - 1)d + s` edges (`s = ∑ |rel(c)|`).
2. **Hidden-Variable Forgetting & `Theorem 9`:** Bottom-up `1`-propagation paired with
   `restrictVtreeToOrig` projects away auxiliary variables while preserving smoothness, v-tree
   respect, and both node and edge bounds.
-/

set_option autoImplicit false

namespace PNP.Kucera23BCTToSDNNFTheorem

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore
open PNP.Kucera23BCTAndMVSDNNFCore

/-! ## Section 1: Bottom-Up Filtered `BCT → MV-SDNNF` Compilation (`Lemmas 11–13`) -/

/-- Bottom-up DAG compiler state storing the append-only node table and per-`(i, a)` live index. -/
structure BCTCompileState (m : Nat) where
  -- Accumulated bottom-up `MVNNF` nodes.
  nodes : List (MVNNFNode m)
  -- Live vertex index `D_{i,a}` for each processed `(i, a)`, or `none` if dead/unprocessed.
  table : Fin m → Nat → Option Nat

/-- Filtered list of live child indices `D_{c, b}` supporting `(i, a)` along edge `(i, c)`. -/
def liveKids {m : Nat} (P : BCT m) (table : Fin m → Nat → Option Nat)
    (i : Fin m) (a : Nat) (c : Fin m) : List Nat :=
  (finsetNatToList (P.csp.dom c)).filterMap fun b => if P.csp.rel i c a b then table c b else none

/-- Left-associative binary conjunction chain for `(A2b)` Equations (1)–(2). -/
def compileAndChain {m : Nat} (P : BCT m) (table : Fin m → Nat → Option Nat) (i : Fin m) (a : Nat) :
    List (MVNNFNode m) → Nat → List (Fin m) → List (MVNNFNode m) × Nat
  | nodes, accIdx, [] => (nodes, accIdx)
  | nodes, accIdx, c :: rest =>
    let eIdx := nodes.length; let nodes1 := nodes ++ [.orNode (liveKids P table i a c)]
    compileAndChain P table i a (nodes1 ++ [.andNode [accIdx, eIdx]]) nodes1.length rest

/-- Compiles a single variable-value pair `(i, a)` using bottom-up dead-branch filtering. -/
def compileNodeVal {m : Nat} (P : BCT m) (st : BCTCompileState m) (i : Fin m) (a : Nat) :
    BCTCompileState m :=
  match P.tree.children i with
  | [] => ⟨st.nodes ++ [.lit i a], fun j b => if j = i ∧ b = a then some st.nodes.length else st.table j b⟩
  | c0 :: rest =>
    if (c0 :: rest).all (fun c => !(liveKids P st.table i a c).isEmpty) then
      let (nodes2, chainIdx) := compileAndChain P st.table i a
        (st.nodes ++ [.orNode (liveKids P st.table i a c0)]) st.nodes.length rest
      let nodes3 := nodes2 ++ [.lit i a]
      ⟨nodes3 ++ [.andNode [nodes2.length, chainIdx]],
        fun j b => if j = i ∧ b = a then some nodes3.length else st.table j b⟩
    else st

/-- Compiles all domain values `a ∈ dom(i)` for vertex `i`. -/
def compileNode {m : Nat} (P : BCT m) (st : BCTCompileState m) (i : Fin m) : BCTCompileState m :=
  (finsetNatToList (P.csp.dom i)).foldl (fun s a => compileNodeVal P s i a) st

/-- Reverse topological loop processing vertices `m - 1, m - 2, ..., m - k`. -/
def compileLoop {m : Nat} (P : BCT m) : Nat → BCTCompileState m
  | 0 => ⟨[], fun _ _ => none⟩
  | k + 1 => if h : k < m then compileNode P (compileLoop P k) ⟨m - 1 - k, by omega⟩ else compileLoop P k

/-- Full bottom-up filtered `BCT → MV-SDNNF` compiler (`Section 3`, `Step (7)`). -/
def compileBCT {m : Nat} (P : BCT m) : MVNNF m :=
  let st := compileLoop P m; let r := P.tree.root
  let rootKids := (finsetNatToList (P.csp.dom r)).filterMap fun a => st.table r a
  if rootKids.isEmpty then MVNNF.constDAG m false else ⟨st.nodes ++ [.orNode rootKids], st.nodes.length⟩

/-- Extended prefix invariant for `compileBCT` adding determinism, all-sat, and domain membership. -/
structure ChainPrefixInv {m : Nat} (P : BCT m) (nodes : List (MVNNFNode m)) : Prop where
  -- Core smooth structured prefix invariant.
  smoothInv : SmoothPrefixInv (bctVtree P.tree) nodes
  -- Determinism of all accumulated disjunctions.
  det : ∀ (idx : Nat) (kids : List Nat), nodes[idx]? = some (.orNode kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ σ, ¬(mvEvalAt nodes σ kids[p] = true ∧ mvEvalAt nodes σ kids[q] = true)
  -- Every accumulated vertex is satisfiable.
  allSat : ∀ (idx : Nat), idx < nodes.length → ∃ σ, mvEvalAt nodes σ idx = true
  -- Every emitted literal value belongs to `P.csp.dom w`.
  litInDom : ∀ (idx : Nat) (w : Fin m) (a : Nat), nodes[idx]? = some (.lit w a) → a ∈ P.csp.dom w

/-- Exact table entry specification for a compiled `(j, a)` pair in `nodes`. -/
def EntrySpec {m : Nat} (P : BCT m) (nodes : List (MVNNFNode m)) (table : Fin m → Nat → Option Nat)
    (j : Fin m) (a : Nat) : Prop :=
  (∀ idx, table j a = some idx →
    idx < nodes.length ∧ mvVarsAt nodes idx = P.tree.subtreeVars j ∧
    (∀ σ, mvEvalAt nodes σ idx = true ↔ P.IsSubtreeSol j σ ∧ σ j = a)) ∧
  (table j a = none → ∀ σ, ¬(P.IsSubtreeSol j σ ∧ σ j = a))

/-- Prefix invariant for `BCTCompileState` after processing all vertices with `j.val ≥ cutoff`. -/
structure CompileInv {m : Nat} (P : BCT m) (cutoff : Nat) (st : BCTCompileState m) : Prop where
  -- Accumulated DAG prefix invariant.
  prefixInv : ChainPrefixInv P st.nodes
  -- Exact table specification for every processed vertex `j.val ≥ cutoff`.
  tableSpec : ∀ j : Fin m, cutoff ≤ j.val → ∀ a : Nat, EntrySpec P st.nodes st.table j a

private theorem entrySpec_append {m : Nat} {P : BCT m} {nodes tail : List (MVNNFNode m)}
    (hwf : MVWFPrefix nodes) {table : Fin m → Nat → Option Nat} {j : Fin m} {a : Nat}
    (h : EntrySpec P nodes table j a) : EntrySpec P (nodes ++ tail) table j a :=
  ⟨fun idx htb => by
    have hsp := h.1 idx htb
    exact ⟨Nat.lt_of_lt_of_le hsp.1 (by simp),
      by rw [mvVarsAt_append hwf hsp.1]; exact hsp.2.1,
      fun σ => by rw [mvEvalAt_append hwf hsp.1]; exact hsp.2.2 σ⟩, h.2⟩

private theorem chainPrefixInv_append_one {m : Nat} {P : BCT m} {nodes : List (MVNNFNode m)}
    (h : ChainPrefixInv P nodes) (nd : MVNNFNode m) (hlt : ∀ c ∈ nd.children, c < nodes.length)
    (hbin : ∀ kids, nd = .andNode kids → ∃ l r, kids = [l, r])
    (hrespL : ∀ w a, nd = .lit w a → w ∈ (bctVtree P.tree).vars)
    (hrespA : ∀ l r, nd = .andNode [l, r] →
      ∃ vL vR, (Vtree.node vL vR).Subtree (bctVtree P.tree) ∧
        ((mvVarsAt nodes l ⊆ vL.vars ∧ mvVarsAt nodes r ⊆ vR.vars) ∨
         (mvVarsAt nodes l ⊆ vR.vars ∧ mvVarsAt nodes r ⊆ vL.vars)))
    (hsmooth : ∀ kids, nd = .orNode kids →
      ∀ c ∈ kids, mvVarsAt nodes c = mvVarsAt (nodes ++ [nd]) nodes.length)
    (hdet : ∀ kids, nd = .orNode kids → ∀ p q : Fin kids.length, p.val < q.val →
      ∀ σ, ¬(mvEvalAt (nodes ++ [nd]) σ kids[p] = true ∧ mvEvalAt (nodes ++ [nd]) σ kids[q] = true))
    (hnoC : ∀ b, nd ≠ .const b) (hneOr : ∀ kids, nd = .orNode kids → kids ≠ [])
    (hsat : ∃ σ, mvEvalAt (nodes ++ [nd]) σ nodes.length = true)
    (hlitD : ∀ w a, nd = .lit w a → a ∈ P.csp.dom w) : ChainPrefixInv P (nodes ++ [nd]) :=
  ⟨h.smoothInv.append_one nd hlt hbin hrespL hrespA hsmooth hnoC hneOr,
   fun idx ks hnd p q hpq σ => by
     rcases getElem?_append_one_cases hnd with ⟨hi, h0⟩ | ⟨_, h0⟩
     · have hp := h.smoothInv.wf idx _ h0 ks[p] (List.getElem_mem _)
       have hq := h.smoothInv.wf idx _ h0 ks[q] (List.getElem_mem _)
       rw [mvEvalAt_append h.smoothInv.wf (Nat.lt_trans hp hi),
           mvEvalAt_append h.smoothInv.wf (Nat.lt_trans hq hi)]; exact h.det idx ks h0 p q hpq σ
     · exact hdet ks h0.symm p q hpq σ,
   fun idx hidx => by
     simp only [List.length_append, List.length_singleton] at hidx
     by_cases hi : idx < nodes.length
     · rcases h.allSat idx hi with ⟨σ, hσ⟩
       exact ⟨σ, by rw [mvEvalAt_append h.smoothInv.wf hi]; exact hσ⟩
     · have : idx = nodes.length := by omega
       subst this; exact hsat,
   fun idx w a hnd => by
     rcases getElem?_append_one_cases hnd with ⟨_, h0⟩ | ⟨_, h0⟩
     · exact h.litInDom idx w a h0
     · exact hlitD w a h0.symm⟩

private theorem filterMap_distinct_preimages_nat {α : Type} (l : List α) (hnd : l.Nodup)
    (f : α → Option Nat) (p q : Nat) (hp : p < (l.filterMap f).length)
    (hq : q < (l.filterMap f).length) (hpq : p < q) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ f a₁ = some (l.filterMap f)[p] ∧ f a₂ = some (l.filterMap f)[q] := by
  induction l generalizing p q with
  | nil => simp at hp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa] at hp hq ⊢
      exact ih hnd.2 p q hp hq hpq
    | some k =>
      simp only [List.filterMap_cons, hfa, List.length_cons] at hp hq ⊢
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have hq' : q' < (rest.filterMap f).length := by omega
          rcases List.mem_filterMap.1 (List.getElem_mem hq') with ⟨a₂, ha₂, hfa₂⟩
          exact ⟨a, a₂, fun heq => hnd.1 (heq ▸ ha₂), hfa, hfa₂⟩
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' => exact ih hnd.2 p' q' (by omega) (by omega) (by omega)

private theorem filterMap_distinct_preimages {α : Type} (l : List α) (hnd : l.Nodup)
    (f : α → Option Nat) (p q : Fin (l.filterMap f).length) (hpq : p.val < q.val) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ f a₁ = some (l.filterMap f)[p] ∧ f a₂ = some (l.filterMap f)[q] :=
  filterMap_distinct_preimages_nat l hnd f p.val q.val p.isLt q.isLt hpq

private theorem filterMap_length_le {α β : Type} (l : List α) (f : α → Option β) :
    (l.filterMap f).length ≤ l.length := by
  induction l with | nil => simp | cons a t ih => simp only [List.filterMap_cons]; cases f a <;> simp <;> omega

private theorem liveKids_length_le {m : Nat} (P : BCT m) (table : Fin m → Nat → Option Nat)
    (i : Fin m) (a : Nat) (c : Fin m) :
    (liveKids P table i a c).length ≤ ((P.csp.dom c).filter fun b => P.csp.rel i c a b).card := by
  have h1 : (liveKids P table i a c).length ≤
      ((finsetNatToList (P.csp.dom c)).filter fun b => P.csp.rel i c a b).length := by
    unfold liveKids; generalize finsetNatToList (P.csp.dom c) = l
    induction l with | nil => simp | cons b rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases P.csp.rel i c a b
      · simp [ih]
      · simp only [↓reduceIte]; cases table c b <;> simp <;> omega
  have h2 : ((finsetNatToList (P.csp.dom c)).filter fun b => P.csp.rel i c a b).toFinset =
      (P.csp.dom c).filter fun b => P.csp.rel i c a b := by ext b; simp [mem_finsetNatToList]
  have h3 := List.toFinset_card_of_nodup
    (List.Nodup.filter (fun b => P.csp.rel i c a b) (nodup_finsetNatToList (P.csp.dom c)))
  rw [h2] at h3; omega

private theorem sum_liveKids_length_le_edgeRelCard {m : Nat} (P : BCT m)
    (table : Fin m → Nat → Option Nat) (i c : Fin m) :
    ((finsetNatToList (P.csp.dom i)).map fun a => (liveKids P table i a c).length).sum ≤
      P.csp.edgeRelCard i c := by
  have htoFin : ((finsetNatToList (P.csp.dom i)).map fun a => (liveKids P table i a c).length).sum =
      ∑ a ∈ P.csp.dom i, (liveKids P table i a c).length := by
    have h1 : (finsetNatToList (P.csp.dom i)).toFinset = P.csp.dom i := by ext a; simp [mem_finsetNatToList]
    have h2 := List.sum_toFinset (fun a => (liveKids P table i a c).length)
      (nodup_finsetNatToList (P.csp.dom i))
    rw [h1] at h2; exact h2.symm
  have hcard : ∑ a ∈ P.csp.dom i, ((P.csp.dom c).filter fun b => P.csp.rel i c a b).card =
      P.csp.edgeRelCard i c := by
    unfold BinaryCSP.edgeRelCard
    have heq : ((P.csp.dom i ×ˢ P.csp.dom c).filter fun ab => P.csp.rel i c ab.1 ab.2) =
        (P.csp.dom i).biUnion fun a =>
          ((P.csp.dom c).filter fun b => P.csp.rel i c a b).image (fun b => (a, b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨ha, hb⟩, hr⟩ => ⟨a, ha, b, ⟨hb, hr⟩, rfl, rfl⟩,
        fun ⟨_, ha', _, ⟨hb', hr⟩, h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨ha', hb'⟩, hr⟩⟩
    rw [heq, Finset.card_biUnion fun a₁ _ a₂ _ hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_image.1 hp₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.1 hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
  rw [htoFin, ← hcard]; exact finset_sum_le fun a _ => liveKids_length_le P table i a c

private theorem append_orGate_spec {m : Nat} {P : BCT m} {cutoff : Nat}
    {st : BCTCompileState m} (hinv : CompileInv P cutoff st)
    {nodes : List (MVNNFNode m)} (hext : ∃ tail, nodes = st.nodes ++ tail)
    (hcpi : ChainPrefixInv P nodes) {i c : Fin m} (hcut : cutoff ≤ c.val)
    {a : Nat} (hne : liveKids P st.table i a c ≠ []) :
    let kids := liveKids P st.table i a c; let nodes1 := nodes ++ [.orNode kids]
    ChainPrefixInv P nodes1 ∧ mvVarsAt nodes1 nodes.length = P.tree.subtreeVars c ∧
    (∀ σ, mvEvalAt nodes1 σ nodes.length = true ↔
      P.csp.rel i c a (σ c) = true ∧ P.IsSubtreeSol c σ) := by
  rcases hext with ⟨tail, rfl⟩; set kids := liveKids P st.table i a c
  have hkidsMem : ∀ k ∈ kids, ∃ b ∈ P.csp.dom c, P.csp.rel i c a b = true ∧ st.table c b = some k :=
    fun k hk => by
      rcases List.mem_filterMap.1 hk with ⟨b, hb, hfb⟩
      by_cases hrel : P.csp.rel i c a b = true
      · simp only [hrel, ↓reduceIte] at hfb; exact ⟨b, (mem_finsetNatToList _ _).1 hb, hrel, hfb⟩
      · simp [hrel] at hfb
  have hkidsInfo : ∀ k ∈ kids, k < (st.nodes ++ tail).length ∧
      mvVarsAt (st.nodes ++ tail) k = P.tree.subtreeVars c := fun k hk => by
    rcases hkidsMem k hk with ⟨b, _, _, htb⟩; have hsp := (hinv.tableSpec c hcut b).1 k htb
    exact ⟨Nat.lt_of_lt_of_le hsp.1 (by simp),
      by rw [mvVarsAt_append hinv.prefixInv.smoothInv.wf hsp.1]; exact hsp.2.1⟩
  have hget : ((st.nodes ++ tail) ++ [.orNode kids])[(st.nodes ++ tail).length]? = some (.orNode kids) := by simp
  have hltK : ∀ k ∈ kids, k < (st.nodes ++ tail).length := fun k hk => (hkidsInfo k hk).1
  have hvars1 : mvVarsAt ((st.nodes ++ tail) ++ [.orNode kids]) (st.nodes ++ tail).length =
      P.tree.subtreeVars c :=
    mvVarsAt_orNode_const hget hne hltK fun k hk => by
      rw [mvVarsAt_append hcpi.smoothInv.wf (hltK k hk), (hkidsInfo k hk).2]
  have heval1 : ∀ σ, mvEvalAt ((st.nodes ++ tail) ++ [.orNode kids]) σ (st.nodes ++ tail).length = true ↔
      P.csp.rel i c a (σ c) = true ∧ P.IsSubtreeSol c σ := fun σ => by
    rw [mvEvalAt_orNode hget hltK, List.any_eq_true]
    constructor
    · rintro ⟨k, hk, hev⟩; rcases hkidsMem k hk with ⟨b, _, hrel, htb⟩
      have hsp := (hinv.tableSpec c hcut b).1 k htb
      rw [mvEvalAt_append hcpi.smoothInv.wf (hltK k hk),
        mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp.1, hsp.2.2] at hev
      exact ⟨hev.2 ▸ hrel, hev.1⟩
    · rintro ⟨hrel, hsub⟩; cases htb : st.table c (σ c) with
      | none => exact False.elim ((hinv.tableSpec c hcut (σ c)).2 htb σ ⟨hsub, rfl⟩)
      | some k =>
        have hk : k ∈ kids := List.mem_filterMap.2
          ⟨σ c, (mem_finsetNatToList _ _).2 (hsub.1 c (.refl c)), by simp [hrel, htb]⟩
        have hsp := (hinv.tableSpec c hcut (σ c)).1 k htb
        exact ⟨k, hk, by
          rw [mvEvalAt_append hcpi.smoothInv.wf (hltK k hk),
            mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp.1, hsp.2.2]; exact ⟨hsub, rfl⟩⟩
  have hsat1 : ∃ σ, mvEvalAt ((st.nodes ++ tail) ++ [.orNode kids]) σ (st.nodes ++ tail).length = true := by
    rcases List.exists_cons_of_ne_nil hne with ⟨k0, _, hk0⟩
    have hm : k0 ∈ kids := by rw [hk0]; exact List.mem_cons_self ..
    rcases hkidsMem k0 hm with ⟨b, _, _, htb⟩; have hsp := (hinv.tableSpec c hcut b).1 k0 htb
    rcases hinv.prefixInv.allSat k0 hsp.1 with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [mvEvalAt_orNode hget hltK, List.any_eq_true]
    exact ⟨k0, hm, by
      rw [mvEvalAt_append hcpi.smoothInv.wf (hltK k0 hm),
        mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp.1]; exact hσ⟩
  have hdet1 : ∀ p q : Fin kids.length, p.val < q.val → ∀ σ,
      ¬(mvEvalAt ((st.nodes ++ tail) ++ [.orNode kids]) σ kids[p] = true ∧
        mvEvalAt ((st.nodes ++ tail) ++ [.orNode kids]) σ kids[q] = true) := fun p q hpq σ ⟨hp, hq⟩ => by
    rcases filterMap_distinct_preimages _ (nodup_finsetNatToList _) _ p q hpq with ⟨b₁, b₂, hneB, hf1, hf2⟩
    have htb1 : st.table c b₁ = some kids[p] := by
      by_cases hr : P.csp.rel i c a b₁ = true <;> simp [hr] at hf1; exact hf1
    have htb2 : st.table c b₂ = some kids[q] := by
      by_cases hr : P.csp.rel i c a b₂ = true <;> simp [hr] at hf2; exact hf2
    have hsp1 := (hinv.tableSpec c hcut b₁).1 kids[p] htb1
    have hsp2 := (hinv.tableSpec c hcut b₂).1 kids[q] htb2
    have hpLt : kids[p] < (st.nodes ++ tail).length := hltK kids[p] (List.getElem_mem p.isLt)
    have hqLt : kids[q] < (st.nodes ++ tail).length := hltK kids[q] (List.getElem_mem q.isLt)
    rw [mvEvalAt_append hcpi.smoothInv.wf hpLt,
      mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp1.1, hsp1.2.2] at hp
    rw [mvEvalAt_append hcpi.smoothInv.wf hqLt,
      mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp2.1, hsp2.2.2] at hq
    exact hneB (hp.2.symm.trans hq.2)
  exact ⟨chainPrefixInv_append_one hcpi (.orNode kids) hltK (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ h; cases h) (fun ks h k hk => by cases h; rw [(hkidsInfo k hk).2, hvars1])
    (fun ks h => by cases h; exact hdet1) (by intro _ h; cases h) (fun ks h => by cases h; exact hne)
    hsat1 (by intro _ _ h; cases h), hvars1, heval1⟩

private theorem append_andGate_inv {m : Nat} {P : BCT m} {nodes : List (MVNNFNode m)}
    (hcpi : ChainPrefixInv P nodes) {l r : Nat} (hl : l < nodes.length) (hr : r < nodes.length)
    {vL vR : Vtree m} (hsub : (Vtree.node vL vR).Subtree (bctVtree P.tree))
    (hLv : mvVarsAt nodes l ⊆ vL.vars) (hRv : mvVarsAt nodes r ⊆ vR.vars) :
    ChainPrefixInv P (nodes ++ [.andNode [l, r]]) := by
  have hlt : ∀ c ∈ ([l, r] : List Nat), c < nodes.length := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> assumption
  have hdisj := ((hsub.isValid (bctVtree_isFull P.tree).1).2.2).mono hLv hRv
  have hsat : ∃ σ, mvEvalAt (nodes ++ [.andNode [l, r]]) σ nodes.length = true := by
    rcases hcpi.allSat l hl with ⟨σ₁, hσ₁⟩; rcases hcpi.allSat r hr with ⟨σ₂, hσ₂⟩
    have hgl := mvEvalAt_disj_glue nodes hdisj σ₁ σ₂
    refine ⟨fun u => if u ∈ mvVarsAt nodes l then σ₁ u else σ₂ u,
      (mvEvalAt_and2 (by simp) hl hr).2 ⟨?_, ?_⟩⟩
    · rw [mvEvalAt_append hcpi.smoothInv.wf hl, hgl.1]; exact hσ₁
    · rw [mvEvalAt_append hcpi.smoothInv.wf hr, hgl.2]; exact hσ₂
  exact chainPrefixInv_append_one hcpi (.andNode [l, r]) hlt (fun ks h => by cases h; exact ⟨l, r, rfl⟩)
    (by intro _ _ h; cases h) (fun _ _ h => by cases h; exact ⟨vL, vR, hsub, Or.inl ⟨hLv, hRv⟩⟩)
    (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
    hsat (by intro _ _ h; cases h)

private theorem append_lit_inv {m : Nat} {P : BCT m} {nodes : List (MVNNFNode m)}
    (hcpi : ChainPrefixInv P nodes) (w : Fin m) (a : Nat) (ha : a ∈ P.csp.dom w) :
    ChainPrefixInv P (nodes ++ [.lit w a]) :=
  chainPrefixInv_append_one hcpi (.lit w a) (fun _ hc => by simp [MVNNFNode.children] at hc)
    (by intro _ h; cases h) (fun _ _ _ => by rw [(bctVtree_isFull P.tree).2]; exact Finset.mem_univ _)
    (by intro _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
    (by intro _ h; cases h)
    ⟨fun _ => a, by rw [mvEvalAt_lit _ _ (show (nodes ++ [.lit w a])[nodes.length]? = some (.lit w a) by simp)]; simp⟩
    (fun _ _ h => by cases h; exact ha)

private theorem compileAndChain_spec {m : Nat} {P : BCT m} {cutoff : Nat}
    {st : BCTCompileState m} (hinv : CompileInv P cutoff st) {i : Fin m} {a : Nat}
    (nodes : List (MVNNFNode m)) (accIdx : Nat) (accT : Vtree m) (rest : List (Fin m))
    (hext : ∃ tail, nodes = st.nodes ++ tail) (hcpi : ChainPrefixInv P nodes)
    (haccLt : accIdx < nodes.length) (haccVars : mvVarsAt nodes accIdx = accT.vars)
    (hrestCut : ∀ c ∈ rest, cutoff ≤ c.val) (hrestNe : ∀ c ∈ rest, liveKids P st.table i a c ≠ [])
    (hsubFinal : (bctFoldVtreeList accT (rest.map (bctVtreeAt P.tree))).Subtree (bctVtree P.tree)) :
    let res := compileAndChain P st.table i a nodes accIdx rest
    (∃ tail', res.1 = nodes ++ tail') ∧ ChainPrefixInv P res.1 ∧ res.2 < res.1.length ∧
    res.1.length = nodes.length + 2 * rest.length ∧
    (res.1.map MVNNFNode.arity).sum = (nodes.map MVNNFNode.arity).sum + 2 * rest.length +
        (rest.map fun c => (liveKids P st.table i a c).length).sum ∧
    mvVarsAt res.1 res.2 = (bctFoldVtreeList accT (rest.map (bctVtreeAt P.tree))).vars ∧
    (∀ σ, mvEvalAt res.1 σ res.2 = true ↔ mvEvalAt nodes σ accIdx = true ∧
      ∀ c ∈ rest, P.csp.rel i c a (σ c) = true ∧ P.IsSubtreeSol c σ) := by
  induction rest generalizing nodes accIdx accT with
  | nil =>
    exact ⟨⟨[], by simp [compileAndChain]⟩, hcpi, haccLt, by simp [compileAndChain],
      by simp [compileAndChain], by simpa [compileAndChain, bctFoldVtreeList] using haccVars,
      fun _ => by simp [compileAndChain]⟩
  | cons c rest ih =>
    have hor := append_orGate_spec hinv hext hcpi (hrestCut c (List.mem_cons_self ..))
      (hrestNe c (List.mem_cons_self ..))
    set eIdx := nodes.length; set nodes1 := nodes ++ [.orNode (liveKids P st.table i a c)]
    set dIdx := nodes1.length; set nodes2 := nodes1 ++ [.andNode [accIdx, eIdx]]
    have haccLt1 : accIdx < nodes1.length := Nat.lt_of_lt_of_le haccLt (by simp [nodes1, eIdx])
    have heIdxLt1 : eIdx < nodes1.length := by dsimp only [nodes1, eIdx]; simp
    have hsubStep : (Vtree.node accT (bctVtreeAt P.tree c)).Subtree (bctVtree P.tree) :=
      Vtree.Subtree.trans (bctFoldVtreeList_subtree_left _ (rest.map (bctVtreeAt P.tree))) hsubFinal
    have hvarsAcc1 : mvVarsAt nodes1 accIdx = accT.vars := by
      rw [mvVarsAt_append hcpi.smoothInv.wf haccLt, haccVars]
    have hvarsE1 : mvVarsAt nodes1 eIdx = (bctVtreeAt P.tree c).vars := by
      rw [hor.2.1, (bctVtreeAt_valid_and_vars P.tree c).2]
    have hcpi2 := append_andGate_inv hor.1 haccLt1 heIdxLt1 hsubStep (by rw [hvarsAcc1]) (by rw [hvarsE1])
    have hgetD : nodes2[dIdx]? = some (.andNode [accIdx, eIdx]) := by simp [nodes2, dIdx]
    have hvarsD : mvVarsAt nodes2 dIdx = (Vtree.node accT (bctVtreeAt P.tree c)).vars := by
      rw [mvVarsAt_and2 hgetD haccLt1 heIdxLt1,
        mvVarsAt_append hor.1.smoothInv.wf haccLt1, mvVarsAt_append hor.1.smoothInv.wf heIdxLt1,
        hvarsAcc1, hvarsE1, Vtree.vars]
    have hext2 : ∃ tail2, nodes2 = st.nodes ++ tail2 := by
      rcases hext with ⟨t, rfl⟩
      exact ⟨t ++ [.orNode (liveKids P st.table i a c), .andNode [accIdx, eIdx]],
        by simp [nodes2, nodes1, List.append_assoc]⟩
    rcases ih nodes2 dIdx (.node accT (bctVtreeAt P.tree c)) hext2 hcpi2
        (by dsimp only [nodes2, dIdx]; simp) hvarsD
        (fun x hx => hrestCut x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrestNe x (List.mem_cons_of_mem _ hx)) hsubFinal with
      ⟨⟨tail', htail'⟩, hcpiR, hltR, hlenR, hedgeR, hvarsR, hevalR⟩
    refine ⟨⟨[.orNode (liveKids P st.table i a c), .andNode [accIdx, eIdx]] ++ tail',
        by simpa [compileAndChain, nodes2, nodes1, dIdx, eIdx, List.append_assoc] using htail'⟩,
      hcpiR, hltR, ?_, ?_, hvarsR, fun σ => ?_⟩
    · have hlen2 : nodes2.length = nodes.length + 2 := by
        simp [nodes2, nodes1]
      change (compileAndChain P st.table i a nodes2 dIdx rest).1.length = _
      rw [hlenR, hlen2]; simp only [List.length_cons]; omega
    · have hedge2 : (nodes2.map MVNNFNode.arity).sum =
          (nodes.map MVNNFNode.arity).sum + (liveKids P st.table i a c).length + 2 := by
        simp [nodes2, nodes1, MVNNFNode.arity]; omega
      change ((compileAndChain P st.table i a nodes2 dIdx rest).1.map MVNNFNode.arity).sum = _
      rw [hedgeR, hedge2]; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    · rw [show compileAndChain P st.table i a nodes accIdx (c :: rest) =
          compileAndChain P st.table i a nodes2 dIdx rest from rfl, hevalR σ]
      have hevD : mvEvalAt nodes2 σ dIdx = true ↔
          mvEvalAt nodes σ accIdx = true ∧ P.csp.rel i c a (σ c) = true ∧ P.IsSubtreeSol c σ := by
        rw [mvEvalAt_and2 hgetD haccLt1 heIdxLt1,
          mvEvalAt_append hor.1.smoothInv.wf haccLt1, mvEvalAt_append hcpi.smoothInv.wf haccLt,
          mvEvalAt_append hor.1.smoothInv.wf heIdxLt1, hor.2.2 σ]
      rw [hevD]; simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem compileNodeVal_spec {m : Nat} {P : BCT m} {cutoff : Nat}
    {st : BCTCompileState m} (hinv : CompileInv P cutoff st)
    {i : Fin m} (hiLt : i.val < cutoff) (hchCut : ∀ c ∈ P.tree.children i, cutoff ≤ c.val)
    (a : Nat) (ha : a ∈ P.csp.dom i) (hnone0 : st.table i a = none) :
    let st' := compileNodeVal P st i a
    CompileInv P cutoff st' ∧ (∃ tail, st'.nodes = st.nodes ++ tail) ∧
    (∀ j b, j ≠ i ∨ b ≠ a → st'.table j b = st.table j b) ∧
    st'.nodes.length ≤ st.nodes.length + (1 + 2 * (P.tree.children i).length) ∧
    (st'.nodes.map MVNNFNode.arity).sum ≤
      (st.nodes.map MVNNFNode.arity).sum + 2 * (P.tree.children i).length +
        ((P.tree.children i).map fun c => (liveKids P st.table i a c).length).sum ∧
    EntrySpec P st'.nodes st'.table i a := by
  have hkeepTab : ∀ (nodes' : List (MVNNFNode m)) (tail : List (MVNNFNode m)) (idx : Nat),
      nodes' = st.nodes ++ tail → ChainPrefixInv P nodes' →
      let tab' : Fin m → Nat → Option Nat := fun j b => if j = i ∧ b = a then some idx else st.table j b
      CompileInv P cutoff ⟨nodes', tab'⟩ ∧ (∀ j b, j ≠ i ∨ b ≠ a → tab' j b = st.table j b) := by
    intro nodes' tail idx hteq hcpi'
    refine ⟨⟨hcpi', fun j hj b => ?_⟩, fun j b hjb => by
      have : ¬(j = i ∧ b = a) := by rcases hjb with h | h <;> tauto
      simp [this]⟩
    have hne : j ≠ i := fun h => by subst h; omega
    have hsp := entrySpec_append (tail := tail) hinv.prefixInv.smoothInv.wf (hinv.tableSpec j hj b)
    simpa [EntrySpec, hteq, hne] using hsp
  unfold compileNodeVal
  cases hcs : P.tree.children i with
  | nil =>
    have hcpi1 := append_lit_inv hinv.prefixInv i a ha
    have hkt := hkeepTab (st.nodes ++ [.lit i a]) [.lit i a] st.nodes.length rfl hcpi1
    have hgetL : (st.nodes ++ [.lit i a])[st.nodes.length]? = some (.lit i a) := by simp
    refine ⟨hkt.1, ⟨[.lit i a], rfl⟩, hkt.2, by simp, by simp [MVNNFNode.arity],
      fun idx htb => ?_, fun h => by simp at h⟩
    simp only [true_and, ↓reduceIte, Option.some.injEq] at htb; subst htb
    refine ⟨by simp, by rw [mvVarsAt_lit _ hgetL, P.tree.subtreeVars_eq, hcs]; simp, fun σ => ?_⟩
    rw [mvEvalAt_lit _ _ hgetL, decide_eq_true_eq, P.isSubtreeSol_iff_children, hcs]
    simp only [List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩
  | cons c0 rest =>
    by_cases hall : (c0 :: rest).all (fun c => !(liveKids P st.table i a c).isEmpty) = true
    · simp only [hall, ↓reduceIte]
      have hneAll : ∀ c ∈ c0 :: rest, liveKids P st.table i a c ≠ [] := fun c hc => by
        have h1 := List.all_eq_true.1 hall c hc; cases hl : liveKids P st.table i a c <;> simp_all
      have hc0Ch : c0 ∈ P.tree.children i := by rw [hcs]; exact List.mem_cons_self ..
      have hor0 := append_orGate_spec hinv ⟨[], by simp⟩ hinv.prefixInv (hchCut c0 hc0Ch)
        (hneAll c0 (List.mem_cons_self ..))
      set e0Idx := st.nodes.length; set nodes1 := st.nodes ++ [.orNode (liveKids P st.table i a c0)]
      have hsubTi := bctVtreeAt_subtree_root P.tree i; have hTiEq := bctVtreeAt_unfold_cons P.tree hcs
      have hsubFold : (bctFoldVtreeList (bctVtreeAt P.tree c0) (rest.map (bctVtreeAt P.tree))).Subtree
          (bctVtree P.tree) :=
        (show (bctFoldVtreeList _ _).Subtree (.node (.leaf i) (bctFoldVtreeList _ _)) from
          Or.inr (Or.inr (Vtree.Subtree.refl _))).trans (hTiEq ▸ hsubTi)
      rcases compileAndChain_spec hinv nodes1 e0Idx (bctVtreeAt P.tree c0) rest ⟨[.orNode _], rfl⟩ hor0.1
          (by dsimp only [nodes1, e0Idx]; simp) (by rw [hor0.2.1, (bctVtreeAt_valid_and_vars P.tree c0).2])
          (fun c hc => hchCut c (by rw [hcs]; exact List.mem_cons_of_mem _ hc))
          (fun c hc => hneAll c (List.mem_cons_of_mem _ hc)) hsubFold with
        ⟨⟨tailC, htailC⟩, hcpi2, hchLt, hlen2, hedge2, hvars2, heval2⟩
      set res := compileAndChain P st.table i a nodes1 e0Idx rest
      set litIdx := res.1.length; set nodes3 := res.1 ++ [.lit i a]
      have hcpi3 := append_lit_inv hcpi2 i a ha
      set dIdx := nodes3.length; set nodes4 := nodes3 ++ [.andNode [litIdx, res.2]]
      have hlitLt3 : litIdx < nodes3.length := by dsimp only [nodes3, litIdx]; simp
      have hchLt3 : res.2 < nodes3.length := Nat.lt_of_lt_of_le hchLt (by simp [nodes3, litIdx])
      have hgetLit3 : nodes3[litIdx]? = some (.lit i a) := by dsimp only [nodes3, litIdx]; simp
      have hvarsLit3 : mvVarsAt nodes3 litIdx = (Vtree.leaf i).vars := by
        rw [mvVarsAt_lit _ hgetLit3, Vtree.vars]
      have hvarsCh3 : mvVarsAt nodes3 res.2 =
          (bctFoldVtreeList (bctVtreeAt P.tree c0) (rest.map (bctVtreeAt P.tree))).vars := by
        rw [mvVarsAt_append hcpi2.smoothInv.wf hchLt, hvars2]
      have hcpi4 := append_andGate_inv hcpi3 hlitLt3 hchLt3 (hTiEq ▸ hsubTi) (by rw [hvarsLit3]) (by rw [hvarsCh3])
      have htailEq : nodes4 = st.nodes ++ ([.orNode (liveKids P st.table i a c0)] ++ tailC ++
          [.lit i a, .andNode [litIdx, res.2]]) := by
        simp [nodes4, nodes3, htailC, nodes1, List.append_assoc]
      have hkt := hkeepTab nodes4 _ dIdx htailEq hcpi4
      refine ⟨hkt.1, ⟨_, htailEq⟩, hkt.2, ?_, ?_, ⟨fun idx htb => ?_, fun h => by simp at h⟩⟩
      · have hlen4 : nodes4.length = res.1.length + 2 := by simp [nodes4, nodes3]
        have hlen1 : nodes1.length = st.nodes.length + 1 := by simp [nodes1]
        dsimp only [litIdx] at hlen2; rw [hlen4]; dsimp only [res]; rw [hlen2, hlen1]
        dsimp only [e0Idx]; simp only [List.length_cons]; omega
      · have hedge4 : (nodes4.map MVNNFNode.arity).sum = (res.1.map MVNNFNode.arity).sum + 2 := by
          simp [nodes4, nodes3, MVNNFNode.arity]
        have hedge1 : (nodes1.map MVNNFNode.arity).sum =
            (st.nodes.map MVNNFNode.arity).sum + (liveKids P st.table i a c0).length := by
          simp [nodes1, MVNNFNode.arity]
        rw [hedge4]; dsimp only [res]; rw [hedge2, hedge1]
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      · simp only [true_and, ↓reduceIte, Option.some.injEq] at htb; subst htb
        have hgetD4 : nodes4[dIdx]? = some (.andNode [litIdx, res.2]) := by dsimp only [nodes4, dIdx]; simp
        refine ⟨by dsimp only [nodes4, dIdx]; simp, ?_, fun σ => ?_⟩
        · rw [mvVarsAt_and2 hgetD4 hlitLt3 hchLt3,
            mvVarsAt_append hcpi3.smoothInv.wf hlitLt3, mvVarsAt_append hcpi3.smoothInv.wf hchLt3,
            hvarsLit3, hvarsCh3]
          change (Vtree.node (.leaf i) _).vars = _; rw [← hTiEq, (bctVtreeAt_valid_and_vars P.tree i).2]
        · have hevR : mvEvalAt res.1 σ res.2 = true ↔
              mvEvalAt nodes1 σ e0Idx = true ∧ ∀ c ∈ rest, P.csp.rel i c a (σ c) = true ∧ P.IsSubtreeSol c σ :=
            heval2 σ
          rw [mvEvalAt_and2 hgetD4 hlitLt3 hchLt3,
            mvEvalAt_append hcpi3.smoothInv.wf hlitLt3, mvEvalAt_lit _ _ hgetLit3,
            decide_eq_true_eq, mvEvalAt_append hcpi3.smoothInv.wf hchLt3,
            mvEvalAt_append hcpi2.smoothInv.wf hchLt, hevR, hor0.2.2 σ,
            P.isSubtreeSol_iff_children i σ, hcs]
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun ⟨hσi, hc0s, hrs⟩ => by rw [hσi]; exact ⟨⟨ha, hc0s, hrs⟩, rfl⟩,
            fun ⟨⟨_, hc0s, hrs⟩, hσi⟩ => by rw [hσi] at hc0s hrs; exact ⟨hσi, hc0s, hrs⟩⟩
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hsomeEmpty : ∃ c ∈ c0 :: rest, liveKids P st.table i a c = [] := by
        by_contra hno; apply hall; rw [List.all_eq_true]; intro c hc
        cases hl : liveKids P st.table i a c with
        | nil => exact False.elim (hno ⟨c, hc, hl⟩) | cons _ _ => simp
      have hunsat : ∀ σ, ¬(P.IsSubtreeSol i σ ∧ σ i = a) := fun σ ⟨hsub, hσi⟩ => by
        rcases hsomeEmpty with ⟨c, hc, hempty⟩; have hcCh : c ∈ P.tree.children i := by rw [hcs]; exact hc
        have hchSol := ((P.isSubtreeSol_iff_children i σ).1 hsub).2 c hcCh
        cases htb : st.table c (σ c) with
        | none => exact (hinv.tableSpec c (hchCut c hcCh) (σ c)).2 htb σ ⟨hchSol.2, rfl⟩
        | some k =>
          have hm : k ∈ liveKids P st.table i a c := List.mem_filterMap.2
            ⟨σ c, (mem_finsetNatToList _ _).2 (hchSol.2.1 c (.refl c)), by simp [← hσi, hchSol.1, htb]⟩
          rw [hempty] at hm; cases hm
      exact ⟨hinv, ⟨[], by simp⟩, by simp, by omega, by omega,
        ⟨(fun _ htb => by rw [hnone0] at htb; cases htb), fun _ => hunsat⟩⟩

private theorem compileNode_fold_spec {m : Nat} (P : BCT m) (cutoff : Nat)
    (i : Fin m) (hiLt : i.val < cutoff) (hchCut : ∀ c ∈ P.tree.children i, cutoff ≤ c.val)
    (vals : List Nat) (hnd : vals.Nodup) (hsubDom : ∀ a ∈ vals, a ∈ P.csp.dom i)
    (st0 : BCTCompileState m) (hinv0 : CompileInv P cutoff st0)
    (hnoneVals : ∀ a ∈ vals, st0.table i a = none) :
    let st' := vals.foldl (fun s a => compileNodeVal P s i a) st0
    CompileInv P cutoff st' ∧ (∃ tail, st'.nodes = st0.nodes ++ tail) ∧
    (∀ j b, j ≠ i ∨ b ∉ vals → st'.table j b = st0.table j b) ∧
    st'.nodes.length ≤ st0.nodes.length + vals.length * (1 + 2 * (P.tree.children i).length) ∧
    (st'.nodes.map MVNNFNode.arity).sum ≤
      (st0.nodes.map MVNNFNode.arity).sum + vals.length * (2 * (P.tree.children i).length) +
        (vals.map fun a => ((P.tree.children i).map fun c => (liveKids P st0.table i a c).length).sum).sum ∧
    (∀ a ∈ vals, EntrySpec P st'.nodes st'.table i a) := by
  induction vals generalizing st0 with
  | nil => exact ⟨hinv0, ⟨[], by simp⟩, fun _ _ _ => rfl, by simp, by simp, fun _ h => by cases h⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases compileNodeVal_spec hinv0 hiLt hchCut a (hsubDom a (List.mem_cons_self ..))
        (hnoneVals a (List.mem_cons_self ..)) with ⟨hinv1, ⟨tail1, htail1⟩, htab1, hlen1, hedge1, hsp1⟩
    have hlkEq : ∀ a', ∀ c ∈ P.tree.children i,
        liveKids P (compileNodeVal P st0 i a).table i a' c = liveKids P st0.table i a' c := fun a' c hc => by
      unfold liveKids; exact List.filterMap_congr fun b _ => by
        rw [htab1 c b (Or.inl fun h => by have := hchCut c hc; subst h; omega)]
    rcases ih hnd.2 (fun x hx => hsubDom x (List.mem_cons_of_mem _ hx)) (compileNodeVal P st0 i a)
        hinv1 (fun x hx => by
          rw [htab1 i x (Or.inr fun h => hnd.1 (h ▸ hx))]; exact hnoneVals x (List.mem_cons_of_mem _ hx)) with
      ⟨hinv2, ⟨tail2, htail2⟩, htab2, hlen2, hedge2, hspec2⟩
    refine ⟨hinv2, ⟨tail1 ++ tail2, by simpa [List.foldl_cons, htail1, List.append_assoc] using htail2⟩,
      fun j b hjb => ?_, ?_, ?_, fun x hx => ?_⟩
    · simp only [List.foldl_cons]
      have h1 : j ≠ i ∨ b ∉ rest := by
        rcases hjb with h | h; exact Or.inl h; exact Or.inr fun hr => h (List.mem_cons_of_mem _ hr)
      have h2 : j ≠ i ∨ b ≠ a := by
        rcases hjb with h | h; exact Or.inl h; exact Or.inr fun he => h (he ▸ List.mem_cons_self ..)
      rw [htab2 j b h1, htab1 j b h2]
    · simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hlen2 ⊢; omega
    · simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hedge2 ⊢
      have hsumEq : (rest.map fun x => ((P.tree.children i).map fun c =>
          (liveKids P (compileNodeVal P st0 i a).table i x c).length).sum).sum =
          (rest.map fun x => ((P.tree.children i).map fun c => (liveKids P st0.table i x c).length).sum).sum := by
        congr 1; exact List.map_congr_left fun x _ =>
          congrArg List.sum (List.map_congr_left fun c hc => by rw [hlkEq x c hc])
      rw [hsumEq] at hedge2; omega
    · simp only [List.foldl_cons]; rcases List.mem_cons.1 hx with rfl | hmem
      · have heq := htab2 i x (Or.inr hnd.1)
        have hsp' := entrySpec_append (tail := tail2) hinv1.prefixInv.smoothInv.wf hsp1
        rw [← htail2] at hsp'; exact ⟨fun idx h => hsp'.1 idx (heq ▸ h), fun h => hsp'.2 (heq ▸ h)⟩
      · exact hspec2 x hmem

private theorem sum_map_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => induction l₂ with | nil => rfl | cons _ _ _ => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]; clear ih
    induction l₂ with | nil => simp | cons _ _ ihb => simp only [List.map_cons, List.sum_cons]; omega

/-- Full inductive specification of `compileLoop P k` (`k ≤ m`) establishing `CompileInv` and
exact node and edge upper bounds. -/
theorem compileLoop_spec {m : Nat} (P : BCT m) (k : Nat) (hk : k ≤ m) :
    let st := compileLoop P k
    CompileInv P (m - k) st ∧
    (∀ j : Fin m, j.val < m - k → ∀ a, st.table j a = none) ∧
    st.nodes.length ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - k ≤ j.val),
        (P.csp.dom j).card * (1 + 2 * (P.tree.children j).length) ∧
    (st.nodes.map MVNNFNode.arity).sum ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - k ≤ j.val),
        ((P.csp.dom j).card * (2 * (P.tree.children j).length) +
          ((P.tree.children j).map fun c => P.csp.edgeRelCard j c).sum) := by
  induction k with
  | zero =>
    exact ⟨⟨⟨smoothPrefixInv_nil _, fun _ _ h => by simp [compileLoop] at h,
      fun _ h => by simp [compileLoop] at h, fun _ _ _ h => by simp [compileLoop] at h⟩,
      fun j hj => by omega⟩, fun _ _ _ => rfl, by simp [compileLoop], by simp [compileLoop]⟩
  | succ k ih =>
    have hkLt : k < m := by omega
    rcases ih (Nat.le_of_succ_le hk) with ⟨hinv0, hnone0, hlen0, hedge0⟩
    set st0 := compileLoop P k; set i : Fin m := ⟨m - 1 - k, by omega⟩
    have hiLt : i.val < m - k := by simp [i]; omega
    have hchCut : ∀ c ∈ P.tree.children i, m - k ≤ c.val := fun c hc => by
      have := P.tree.lt_of_mem_children hc; simp [i] at this; omega
    rcases compileNode_fold_spec P (m - k) i hiLt hchCut (finsetNatToList (P.csp.dom i))
        (nodup_finsetNatToList _) (fun a ha => (mem_finsetNatToList _ _).1 ha) st0 hinv0
        (fun a _ => hnone0 i hiLt a) with ⟨hinv1, _, htab1, hlen1, hedge1, hspec1⟩
    rw [show compileLoop P (k + 1) = compileNode P st0 i by simp [compileLoop, hkLt, st0, i]]
    unfold compileNode
    have hfilt : Finset.univ.filter (fun j : Fin m => m - (k + 1) ≤ j.val) =
        insert i (Finset.univ.filter fun j : Fin m => m - k ≤ j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]; omega
    have hiNotMem : i ∉ Finset.univ.filter (fun j : Fin m => m - k ≤ j.val) := by simp [i]; omega
    refine ⟨⟨hinv1.prefixInv, fun j hj a => ?_⟩, fun j hj a => ?_, ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; by_cases ha : a ∈ P.csp.dom i
        · exact hspec1 a ((mem_finsetNatToList _ _).2 ha)
        · have hna : a ∉ finsetNatToList (P.csp.dom i) := fun hm => ha ((mem_finsetNatToList _ _).1 hm)
          unfold EntrySpec; rw [htab1 i a (Or.inr hna), hnone0 i hiLt a]
          exact ⟨(fun _ h => by cases h), fun _ σ ⟨hsub, hσi⟩ => ha (hσi ▸ hsub.1 i (.refl i))⟩
      · exact hinv1.tableSpec j (by have : j.val ≠ i.val := fun h => hji (Fin.ext h); simp [i] at this; omega) a
    · rw [htab1 j a (Or.inl fun h => by subst h; simp [i] at hj; omega)]; exact hnone0 j (by omega) a
    · rw [hfilt, Finset.sum_insert hiNotMem]; rw [length_finsetNatToList] at hlen1; omega
    · rw [hfilt, Finset.sum_insert hiNotMem]; rw [length_finsetNatToList] at hedge1
      have hswap : ((finsetNatToList (P.csp.dom i)).map fun a =>
          ((P.tree.children i).map fun c => (liveKids P st0.table i a c).length).sum).sum ≤
          ((P.tree.children i).map fun c => P.csp.edgeRelCard i c).sum := by
        rw [sum_map_swap]
        have hle : ∀ l : List (Fin m),
            (l.map fun c => ((finsetNatToList (P.csp.dom i)).map fun a =>
              (liveKids P st0.table i a c).length).sum).sum ≤
            (l.map fun c => P.csp.edgeRelCard i c).sum := fun l => by
          induction l with | nil => simp | cons c cs ihc =>
            simp only [List.map_cons, List.sum_cons]
            have := sum_liveKids_length_le_edgeRelCard P st0.table i c; omega
        exact hle (P.tree.children i)
      omega

/-- **Lemmas 11 & 13 (`Kučera 2023`, plus Section 6 Determinism):** `compileBCT P` is a smooth,
deterministic structured DNNF respecting `bctVtree P.tree` representing `sol(P)`, with all literal
values inside `P.csp.dom`. Whenever `sol(P)` is nonempty, it is constant-free with non-empty
disjunctions, full root support `Finset.univ`, and all-satisfiable vertices. -/
theorem lemmas11_13_compileBCT {m : Nat} (P : BCT m) :
    MVIsSmoothSDNNF (bctVtree P.tree) (compileBCT P) ∧
    MVIsDeterministic (compileBCT P) ∧
    (∀ (idx : Nat) (w : Fin m) (a : Nat), (compileBCT P).nodes[idx]? = some (.lit w a) → a ∈ P.csp.dom w) ∧
    (∀ σ : Fin m → Nat, mvEval (compileBCT P) σ = true ↔ P.csp.IsSolution σ) ∧
    ((∃ σ, P.csp.IsSolution σ) →
      MVNoConst (compileBCT P) ∧ MVNonEmptyOr (compileBCT P) ∧
      mvVarsNNF (compileBCT P) = Finset.univ ∧ MVAllSat (compileBCT P)) := by
  have hloop := compileLoop_spec P m (Nat.le_refl m)
  dsimp only [compileBCT]
  set st := compileLoop P m; set r := P.tree.root
  set rootKids := (finsetNatToList (P.csp.dom r)).filterMap fun a => st.table r a
  have hinv : CompileInv P 0 st := by simpa using hloop.1
  have hrMem : ∀ k ∈ rootKids, ∃ a ∈ P.csp.dom r, st.table r a = some k := fun k hk => by
    rcases List.mem_filterMap.1 hk with ⟨a, ha, hta⟩; exact ⟨a, (mem_finsetNatToList _ _).1 ha, hta⟩
  by_cases hemp : rootKids.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hnoSol : ∀ σ, ¬P.csp.IsSolution σ := fun σ hsol => by
      have hsub := (P.isSubtreeSol_root_iff σ).2 hsol
      cases hta : st.table r (σ r) with
      | none => exact (hinv.tableSpec r (Nat.zero_le _) (σ r)).2 hta σ ⟨hsub, rfl⟩
      | some k =>
        have hk : k ∈ rootKids := List.mem_filterMap.2 ⟨σ r, (mem_finsetNatToList _ _).2 (hsol.1 r), hta⟩
        cases hrl : rootKids with | nil => rw [hrl] at hk; cases hk | cons _ _ => simp [hrl] at hemp
    have hc := constDAG_isSmoothSDNNF (bctVtree_isFull P.tree).1 false
    exact ⟨hc.1, hc.2, fun i _ _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd,
      fun σ => by simp [MVNNF.constDAG, mvEval, mvEvalAt, hnoSol σ], fun ⟨σ, hσ⟩ => False.elim (hnoSol σ hσ)⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hne : rootKids ≠ [] := by cases hrl : rootKids with | nil => simp [hrl] at hemp | cons _ _ => simp
    have hltK : ∀ k ∈ rootKids, k < st.nodes.length := fun k hk => by
      rcases hrMem k hk with ⟨a, _, hta⟩; exact ((hinv.tableSpec r (Nat.zero_le _) a).1 k hta).1
    have hvarsK : ∀ k ∈ rootKids, mvVarsAt st.nodes k = Finset.univ := fun k hk => by
      rcases hrMem k hk with ⟨a, _, hta⟩
      rw [((hinv.tableSpec r (Nat.zero_le _) a).1 k hta).2.1, P.tree.subtreeVars_root]
    have hgetR : (st.nodes ++ [.orNode rootKids])[st.nodes.length]? = some (.orNode rootKids) := by simp
    have hvarsR : mvVarsAt (st.nodes ++ [.orNode rootKids]) st.nodes.length = Finset.univ :=
      mvVarsAt_orNode_const hgetR hne hltK fun k hk => by
        rw [mvVarsAt_append hinv.prefixInv.smoothInv.wf (hltK k hk), hvarsK k hk]
    have hevalR : ∀ σ, mvEvalAt (st.nodes ++ [.orNode rootKids]) σ st.nodes.length = true ↔
        P.csp.IsSolution σ := fun σ => by
      rw [mvEvalAt_orNode hgetR hltK, List.any_eq_true]
      constructor
      · rintro ⟨k, hk, hev⟩; rcases hrMem k hk with ⟨a, _, hta⟩
        have hsp := (hinv.tableSpec r (Nat.zero_le _) a).1 k hta
        rw [mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp.1, hsp.2.2] at hev
        exact (P.isSubtreeSol_root_iff σ).1 hev.1
      · intro hsol; have hsub := (P.isSubtreeSol_root_iff σ).2 hsol
        cases hta : st.table r (σ r) with
        | none => exact False.elim ((hinv.tableSpec r (Nat.zero_le _) (σ r)).2 hta σ ⟨hsub, rfl⟩)
        | some k =>
          have hk : k ∈ rootKids := List.mem_filterMap.2 ⟨σ r, (mem_finsetNatToList _ _).2 (hsol.1 r), hta⟩
          have hsp := (hinv.tableSpec r (Nat.zero_le _) (σ r)).1 k hta
          exact ⟨k, hk, by rw [mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp.1, hsp.2.2]; exact ⟨hsub, rfl⟩⟩
    have hsatR : ∃ σ, mvEvalAt (st.nodes ++ [.orNode rootKids]) σ st.nodes.length = true := by
      rcases List.exists_cons_of_ne_nil hne with ⟨k0, _, hrl⟩
      have hm : k0 ∈ rootKids := by rw [hrl]; exact List.mem_cons_self ..
      rcases hinv.prefixInv.allSat k0 (hltK k0 hm) with ⟨σ, hσ⟩
      exact ⟨σ, by
        rw [mvEvalAt_orNode hgetR hltK, List.any_eq_true]
        exact ⟨k0, hm, by rw [mvEvalAt_append hinv.prefixInv.smoothInv.wf (hltK k0 hm)]; exact hσ⟩⟩
    have hdetR : ∀ p q : Fin rootKids.length, p.val < q.val → ∀ σ,
        ¬(mvEvalAt (st.nodes ++ [.orNode rootKids]) σ rootKids[p] = true ∧
          mvEvalAt (st.nodes ++ [.orNode rootKids]) σ rootKids[q] = true) := fun p q hpq σ ⟨hp, hq⟩ => by
      rcases filterMap_distinct_preimages _ (nodup_finsetNatToList _) _ p q hpq with ⟨a₁, a₂, hneA, hf1, hf2⟩
      have hsp1 := (hinv.tableSpec r (Nat.zero_le _) a₁).1 rootKids[p] hf1
      have hsp2 := (hinv.tableSpec r (Nat.zero_le _) a₂).1 rootKids[q] hf2
      rw [mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp1.1, hsp1.2.2] at hp
      rw [mvEvalAt_append hinv.prefixInv.smoothInv.wf hsp2.1, hsp2.2.2] at hq
      exact hneA (hp.2.symm.trans hq.2)
    have hcpiR := chainPrefixInv_append_one hinv.prefixInv (.orNode rootKids) hltK
      (by intro _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      (fun ks h k hk => by cases h; rw [hvarsK k hk, hvarsR]) (fun ks h => by cases h; exact hdetR)
      (by intro _ h; cases h) (fun ks h => by cases h; exact hne) hsatR (by intro _ _ h; cases h)
    exact ⟨⟨⟨⟨by simp, hcpiR.smoothInv.wf⟩, hcpiR.smoothInv.bin,
      ⟨(bctVtree_isFull P.tree).1, hcpiR.smoothInv.respL, hcpiR.smoothInv.respA⟩⟩, hcpiR.smoothInv.smooth⟩,
      hcpiR.det, hcpiR.litInDom, hevalR,
      fun _ => ⟨hcpiR.smoothInv.noConst, hcpiR.smoothInv.nonEmptyOr, hvarsR, hcpiR.allSat⟩⟩

/-- **Lemma 12 (`Kučera 2023`, exact node & edge bounds):** `compileBCT P` has at most
`(3m - 2)d + 1` nodes and at most `(2m - 1)d + s` edges (`≤ (2m - 1)d + (m - 1)d^2`). -/
theorem lemma12_compileBCT_bounds {m d : Nat} (P : BCT m) (hd : P.csp.DomBounded d) :
    (compileBCT P).size ≤ (3 * m - 2) * d + 1 ∧
    (compileBCT P).numEdges ≤ (2 * m - 1) * d + P.treeRelSize ∧
    (compileBCT P).numEdges ≤ (2 * m - 1) * d + (m - 1) * d ^ 2 := by
  have hm : 1 ≤ m := P.tree.pos; have hloop := compileLoop_spec P m (Nat.le_refl m)
  have hfiltAll : Finset.univ.filter (fun j : Fin m => m - m ≤ j.val) = Finset.univ := by ext j; simp
  have hlenSt : (compileLoop P m).nodes.length ≤ (3 * m - 2) * d := by
    have h1 := hloop.2.2.1; rw [hfiltAll] at h1
    have h2 := finset_sum_le (s := Finset.univ) fun j _ =>
      Nat.mul_le_mul_right (1 + 2 * (P.tree.children j).length) (hd j)
    have h3 : ∑ j : Fin m, d * (1 + 2 * (P.tree.children j).length) = (3 * m - 2) * d := by
      rw [← finset_mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul, mul_one, ← finset_mul_sum, P.tree.sum_children_length,
        show m + 2 * (m - 1) = 3 * m - 2 by omega, Nat.mul_comm]
    omega
  have hedgeSt : ((compileLoop P m).nodes.map MVNNFNode.arity).sum ≤ 2 * (m - 1) * d + P.treeRelSize := by
    have h1 := hloop.2.2.2; rw [hfiltAll, Finset.sum_add_distrib] at h1
    have h2 : ∑ j : Fin m, (P.csp.dom j).card * (2 * (P.tree.children j).length) ≤ 2 * (m - 1) * d := by
      calc ∑ j : Fin m, (P.csp.dom j).card * (2 * (P.tree.children j).length)
          ≤ ∑ j : Fin m, d * (2 * (P.tree.children j).length) :=
            finset_sum_le fun j _ => Nat.mul_le_mul_right _ (hd j)
        _ = d * (2 * ∑ j : Fin m, (P.tree.children j).length) := by rw [← finset_mul_sum, ← finset_mul_sum]
        _ = 2 * (m - 1) * d := by rw [P.tree.sum_children_length, Nat.mul_comm]
    exact le_trans h1 (Nat.add_le_add_right h2 _)
  have hrelLe := P.treeRelSize_le hd; dsimp only [compileBCT]
  set rootKids := (finsetNatToList (P.csp.dom P.tree.root)).filterMap fun a => (compileLoop P m).table P.tree.root a
  have hrootLen : rootKids.length ≤ d := by
    have hfm := filterMap_length_le (finsetNatToList (P.csp.dom P.tree.root)) fun a =>
      (compileLoop P m).table P.tree.root a
    rw [length_finsetNatToList] at hfm; exact le_trans hfm (hd P.tree.root)
  by_cases hemp : rootKids.isEmpty = true
  · simp only [hemp, ↓reduceIte, MVNNF.constDAG, MVNNF.size, MVNNF.numEdges, List.length_singleton,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, MVNNFNode.arity]
    exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, MVNNF.size, MVNNF.numEdges, List.length_append,
      List.length_singleton, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, MVNNFNode.arity]
    have h2m : 2 * (m - 1) * d + d = (2 * m - 1) * d := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, by omega, by omega⟩


/-! ## Section 2: Hidden-Variable Forgetting and `Theorem 9` (`Section 3`) -/

/-- Bottom-up hidden-variable forgetting pass (`1`-propagation over `orig`). -/
def forgetLoop {n m : Nat} (D : MVNNF m) (orig : Fin n ↪ Fin m) :
    Nat → List (MVNNFNode n) × List (Option Nat)
  | 0 => ([], [])
  | k + 1 =>
    let (acc, mp) := forgetLoop D orig k
    match D.nodes[k]? with
    | none => (acc, mp ++ [none])
    | some (.const b) => (acc ++ [.const b], mp ++ [some acc.length])
    | some (.lit v a) => match origInv orig v with
      | some j => (acc ++ [.lit j a], mp ++ [some acc.length]) | none => (acc, mp ++ [none])
    | some (.andNode [l, r]) => match mp.getD l none, mp.getD r none with
      | none, none => (acc, mp ++ [none]) | some l', none => (acc, mp ++ [some l'])
      | none, some r' => (acc, mp ++ [some r'])
      | some l', some r' => (acc ++ [.andNode [l', r']], mp ++ [some acc.length])
    | some (.andNode _) => (acc, mp ++ [none])
    | some (.orNode kids) =>
      let kids' := kids.filterMap fun c => mp.getD c none
      if kids'.isEmpty then (acc, mp ++ [none]) else (acc ++ [.orNode kids'], mp ++ [some acc.length])

/-- Forgets hidden variables `z \ x` from `D : MVNNF m` keeping original variables `orig`. -/
def forgetVarsMVNNF {n m : Nat} (D : MVNNF m) (orig : Fin n ↪ Fin m) : MVNNF n :=
  let (acc, mp) := forgetLoop D orig D.nodes.length
  match mp.getD D.root none with | some r' => ⟨acc, r'⟩ | none => MVNNF.constDAG n true

/-- Loop invariant for `forgetLoop D orig k`. -/
structure ForgetInv {n m : Nat} (D : MVNNF m) (orig : Fin n ↪ Fin m) (T' : Vtree n)
    (k : Nat) (acc : List (MVNNFNode n)) (mp : List (Option Nat)) : Prop where
  -- Mapping table length matches processed prefix `k`.
  mpLen : mp.length = k
  -- Output node count never exceeds `k`.
  accLen : acc.length ≤ k
  -- Output edge count never exceeds input prefix edge count.
  arityLe : (acc.map MVNNFNode.arity).sum ≤ ((D.nodes.take k).map MVNNFNode.arity).sum
  -- Output prefix satisfies `SmoothPrefixInv T'`.
  inv : SmoothPrefixInv T' acc
  -- Every emitted literal comes from a matching literal in `D`.
  litFrom : ∀ (idx : Nat) (j : Fin n) (a : Nat), acc[idx]? = some (.lit j a) →
    ∃ u : Nat, D.nodes[u]? = some (.lit (orig j) a)
  -- Exact projection specification for every processed vertex `i < k`.
  spec : ∀ i : Nat, i < k →
    let S := Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes i
    (mp.getD i none = none ↔ S = ∅) ∧
    (∀ idx', mp.getD i none = some idx' → idx' < acc.length ∧ mvVarsAt acc idx' = S ∧
      (∀ τ : Fin n → Nat, mvEvalAt acc τ idx' = true ↔
        ∃ σ : Fin m → Nat, mvEvalAt D.nodes σ i = true ∧ ∀ j ∈ S, σ (orig j) = τ j))

/-- Inductive specification of `forgetLoop` on a constant-free, non-empty-or, all-satisfiable smooth
structured `MVNNF` respecting a full valid v-tree `T`. -/
theorem forgetLoop_spec {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    {T : Vtree m} (hTfull : T.IsFull) {D : MVNNF m}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D) (hsat : MVAllSat D)
    (k : Nat) (hk : k ≤ D.nodes.length) :
    let res := forgetLoop D orig k
    ForgetInv D orig (restrictVtreeToOrig hn orig T) k res.1 res.2 := by
  rcases restrictVtreeToOrig_spec hn orig hTfull with ⟨hT'full, T0, hT0eq, _, _, hT'eq⟩
  set T' := restrictVtreeToOrig hn orig T
  induction k with
  | zero =>
    exact ⟨rfl, Nat.le_refl _, by simp [forgetLoop], smoothPrefixInv_nil T',
      fun _ _ _ h => by simp [forgetLoop] at h, fun _ h => by omega⟩
  | succ k ih =>
    have hkLt : k < D.nodes.length := hk
    have htake : D.nodes.take (k + 1) = D.nodes.take k ++ [D.nodes[k]'hkLt] :=
      List.take_succ_eq_append_getElem hkLt
    have hgetK : D.nodes[k]? = some (D.nodes[k]'hkLt) := List.getElem?_eq_getElem hkLt
    dsimp only [forgetLoop]; rw [hgetK]
    set acc := (forgetLoop D orig k).1; set mp := (forgetLoop D orig k).2
    have hA : ForgetInv D orig T' k acc mp := ih (Nat.le_of_succ_le hk)
    have hmpOld : ∀ (x : Option Nat) (i : Nat), i < k → (mp ++ [x]).getD i none = mp.getD i none :=
      fun x i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hA.mpLen ▸ hi)]
    have hmpNew : ∀ x : Option Nat, (mp ++ [x]).getD k none = x :=
      fun x => by simp [List.getD_eq_getElem?_getD, hA.mpLen]
    have hkeep : ∀ (x : Option Nat),
        let Sk := Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k
        (x = none ↔ Sk = ∅) →
        (∀ idx', x = some idx' → idx' < acc.length ∧ mvVarsAt acc idx' = Sk ∧
          (∀ τ, mvEvalAt acc τ idx' = true ↔
            ∃ σ, mvEvalAt D.nodes σ k = true ∧ ∀ j ∈ Sk, σ (orig j) = τ j)) →
        ForgetInv D orig T' (k + 1) acc (mp ++ [x]) := fun x hxn hxs =>
      ⟨by simp [hA.mpLen], by have := hA.accLen; omega,
       by have := hA.arityLe; rw [htake, List.map_append, List.sum_append]; omega, hA.inv, hA.litFrom,
       fun i hi => by
        by_cases hik : i < k
        · rw [hmpOld x i hik]; exact hA.spec i hik
        · have : i = k := by omega
          subst this; rw [hmpNew x]; exact ⟨hxn, hxs⟩⟩
    have hpush : ∀ (nd : MVNNFNode n),
        let Sk := Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k
        Sk ≠ ∅ → nd.arity ≤ (D.nodes[k]'hkLt).arity → SmoothPrefixInv T' (acc ++ [nd]) →
        (∀ (j : Fin n) (a : Nat), nd = .lit j a → ∃ u : Nat, D.nodes[u]? = some (.lit (orig j) a)) →
        mvVarsAt (acc ++ [nd]) acc.length = Sk →
        (∀ τ, mvEvalAt (acc ++ [nd]) τ acc.length = true ↔
          ∃ σ, mvEvalAt D.nodes σ k = true ∧ ∀ j ∈ Sk, σ (orig j) = τ j) →
        ForgetInv D orig T' (k + 1) (acc ++ [nd]) (mp ++ [some acc.length]) :=
      fun nd hSne har hinv1 hlit1 hv1 he1 =>
      ⟨by simp [hA.mpLen], by have := hA.accLen; simp; omega,
       by have := hA.arityLe; rw [htake, List.map_append, List.sum_append, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega, hinv1,
       fun idx j a h => by
         rcases getElem?_append_one_cases h with ⟨_, h0⟩ | ⟨_, h0⟩
         · exact hA.litFrom idx j a h0
         · exact hlit1 j a h0.symm,
       fun i hi => by
         by_cases hik : i < k
         · rw [hmpOld _ i hik]; rcases hA.spec i hik with ⟨hn0, hs0⟩
           refine ⟨hn0, fun idx' hm => ?_⟩; rcases hs0 idx' hm with ⟨hlt', hv', he'⟩
           exact ⟨Nat.lt_of_lt_of_le hlt' (by simp),
             by rw [mvVarsAt_append hA.inv.wf hlt']; exact hv',
             fun τ => by rw [mvEvalAt_append hA.inv.wf hlt']; exact he' τ⟩
         · have : i = k := by omega
           subst this; rw [hmpNew]; exact ⟨by simp [hSne], fun _ h => by cases h; exact ⟨by simp, hv1, he1⟩⟩⟩
    cases hnd : D.nodes[k]'hkLt with
    | const b => exact False.elim (hnc k b (by rw [hgetK, hnd]))
    | lit v a =>
      have hndK : D.nodes[k]? = some (.lit v a) := by rw [hgetK, hnd]
      cases hinvV : origInv orig v with
      | none =>
        have hS0 : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, mvVarsAt_lit _ hndK, Finset.mem_singleton]
          intro hj; exact (origInv_eq_none_iff orig v).1 hinvV
            (hj ▸ Finset.mem_image_of_mem orig (Finset.mem_univ j))
        simpa [hinvV] using hkeep none (by simp [hS0]) (fun _ h => by cases h)
      | some j₀ =>
        have hj₀ : orig j₀ = v := (origInv_eq_some_iff orig v j₀).1 hinvV
        have hS : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            mvVarsAt_lit _ hndK, ← hj₀, orig.injective.eq_iff]
        have hinv1 := hA.inv.append_one (.lit j₀ a) (fun _ hc => by simp [MVNNFNode.children] at hc)
          (by intro _ h; cases h) (fun _ _ _ => by rw [hT'full.2]; exact Finset.mem_univ _)
          (by intro _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
        have hget1 : (acc ++ [.lit j₀ a])[acc.length]? = some (.lit j₀ a) := by simp
        simpa [hinvV] using hpush (.lit j₀ a) (by rw [hS]; simp) (by rw [hnd]; rfl) hinv1
          (fun _ _ h => by cases h; exact ⟨k, hj₀ ▸ hndK⟩) (by rw [mvVarsAt_lit _ hget1, hS]) fun τ => by
            rw [mvEvalAt_lit _ _ hget1, decide_eq_true_eq, hS]
            exact ⟨fun hτ => ⟨fun _ => a, by rw [mvEvalAt_lit _ _ hndK]; simp,
                fun j hj => by rw [Finset.mem_singleton.1 hj]; exact hτ.symm⟩,
              fun ⟨σ, hσ, hag⟩ => by
                rw [mvEvalAt_lit _ _ hndK, decide_eq_true_eq] at hσ
                rw [← hag j₀ (Finset.mem_singleton_self _), hj₀, hσ]⟩
    | andNode kids =>
      have hndK : D.nodes[k]? = some (.andNode kids) := by rw [hgetK, hnd]
      rcases hsm.1.2.1 k kids hndK with ⟨l, r, rfl⟩
      have hltK := hsm.1.1.2 k _ hndK
      have hlLt : l < k := hltK l (List.mem_cons_self ..)
      have hrLt : r < k := hltK r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hvarsK : mvVarsAt D.nodes k = mvVarsAt D.nodes l ∪ mvVarsAt D.nodes r :=
        mvVarsAt_and2 hndK hlLt hrLt
      have hSk : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) =
          (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes l) ∪
          (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes r) := by ext j; simp [hvarsK]
      have hdisjLR := mvIsDecomposable_of_respectsVtree hsm.1.2.1 hsm.1.2.2 k [l, r] hndK
        ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
      rcases hA.spec l hlLt with ⟨hln, hls⟩; rcases hA.spec r hrLt with ⟨hrn, hrs⟩
      have hevAnd := fun σ => mvEvalAt_and2 (τ := σ) hndK hlLt hrLt
      change ForgetInv D orig T' (k + 1)
        (match mp.getD l none, mp.getD r none with
          | none, none => (acc, mp ++ [none]) | some l', none => (acc, mp ++ [some l'])
          | none, some r' => (acc, mp ++ [some r'])
          | some l', some r' => (acc ++ [MVNNFNode.andNode [l', r']], mp ++ [some acc.length])).1
        (match mp.getD l none, mp.getD r none with
          | none, none => (acc, mp ++ [none]) | some l', none => (acc, mp ++ [some l'])
          | none, some r' => (acc, mp ++ [some r'])
          | some l', some r' => (acc ++ [MVNNFNode.andNode [l', r']], mp ++ [some acc.length])).2
      cases hml : mp.getD l none with
      | none =>
        have hSl0 := hln.1 hml; cases hmr : mp.getD r none with
        | none => exact hkeep none (by rw [hSk, hSl0, hrn.1 hmr]; simp) (fun _ h => by cases h)
        | some r' =>
          rcases hrs r' hmr with ⟨hr'Lt, hr'V, hr'E⟩
          have hSrNe : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes r) ≠ ∅ :=
            fun he => by have := hrn.2 he; rw [hmr] at this; cases this
          have hSkEq : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) =
              Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes r := by
            rw [hSk, hSl0, Finset.empty_union]
          refine hkeep (some r') (by rw [hSkEq]; simp [hSrNe]) fun _ h => ?_
          cases h; rw [hSkEq]; refine ⟨hr'Lt, hr'V, fun τ => ?_⟩; rw [hr'E τ]
          exact ⟨fun ⟨σ₂, hσ₂, hag₂⟩ => by
              rcases hsat l (Nat.lt_trans hlLt hkLt) with ⟨σ₁, hσ₁⟩
              have hgl := mvEvalAt_disj_glue D.nodes hdisjLR σ₁ σ₂
              refine ⟨fun u => if u ∈ mvVarsAt D.nodes l then σ₁ u else σ₂ u,
                (hevAnd _).2 ⟨hgl.1.trans hσ₁, hgl.2.trans hσ₂⟩, fun j hj => ?_⟩
              have hnot : orig j ∉ mvVarsAt D.nodes l := fun h1 => by
                have : j ∈ (∅ : Finset (Fin n)) := hSl0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h1⟩
                cases this
              simp [hnot, hag₂ j hj],
            fun ⟨σ, hσ, hag⟩ => ⟨σ, (hevAnd σ).1 hσ |>.2, hag⟩⟩
      | some l' =>
        rcases hls l' hml with ⟨hl'Lt, hl'V, hl'E⟩
        have hSlNe : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes l) ≠ ∅ :=
          fun he => by have := hln.2 he; rw [hml] at this; cases this
        cases hmr : mp.getD r none with
        | none =>
          have hSr0 := hrn.1 hmr
          have hSkEq : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) =
              Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes l := by
            rw [hSk, hSr0, Finset.union_empty]
          refine hkeep (some l') (by rw [hSkEq]; simp [hSlNe]) fun _ h => ?_
          cases h; rw [hSkEq]; refine ⟨hl'Lt, hl'V, fun τ => ?_⟩; rw [hl'E τ]
          exact ⟨fun ⟨σ₁, hσ₁, hag₁⟩ => by
              rcases hsat r (Nat.lt_trans hrLt hkLt) with ⟨σ₂, hσ₂⟩
              have hgl := mvEvalAt_disj_glue D.nodes hdisjLR σ₁ σ₂
              exact ⟨fun u => if u ∈ mvVarsAt D.nodes l then σ₁ u else σ₂ u,
                (hevAnd _).2 ⟨hgl.1.trans hσ₁, hgl.2.trans hσ₂⟩,
                fun j hj => by simp [(Finset.mem_filter.1 hj).2, hag₁ j hj]⟩,
            fun ⟨σ, hσ, hag⟩ => ⟨σ, (hevAnd σ).1 hσ |>.1, hag⟩⟩
        | some r' =>
          rcases hrs r' hmr with ⟨hr'Lt, hr'V, hr'E⟩
          have hSrNe : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes r) ≠ ∅ :=
            fun he => by have := hrn.2 he; rw [hmr] at this; cases this
          have hlt2 : ∀ c ∈ ([l', r'] : List Nat), c < acc.length := fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> assumption
          have hrespNew : ∃ vL vR, (Vtree.node vL vR).Subtree T' ∧
              ((mvVarsAt acc l' ⊆ vL.vars ∧ mvVarsAt acc r' ⊆ vR.vars) ∨
               (mvVarsAt acc l' ⊆ vR.vars ∧ mvVarsAt acc r' ⊆ vL.vars)) := by
            rcases hsm.1.2.2.2.2 k l r hndK with ⟨uL, uR, hsubU, hdir⟩; have hvalU := hsubU.isValid hTfull.1
            have hSsub : ∀ {u : Vtree m} {idx : Nat},
                (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes idx).Nonempty →
                mvVarsAt D.nodes idx ⊆ u.vars → ∃ u', restrictVtree (Finset.univ.image orig) u = some u' :=
              fun {u idx} hneU hsub => by
                cases hrU : restrictVtree (Finset.univ.image orig) u with
                | some u' => exact ⟨u', rfl⟩
                | none =>
                  rcases hneU with ⟨j, hj⟩
                  exact False.elim (Finset.disjoint_left.1 ((restrictVtree_eq_none_iff _ _).1 hrU)
                    (Finset.mem_image_of_mem orig (Finset.mem_univ j)) (hsub (Finset.mem_filter.1 hj).2))
            have hstep : ∀ {a' b' a b : Nat},
                mvVarsAt acc a' = Finset.univ.filter (fun j : Fin n => orig j ∈ mvVarsAt D.nodes a) →
                mvVarsAt acc b' = Finset.univ.filter (fun j : Fin n => orig j ∈ mvVarsAt D.nodes b) →
                (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes a).Nonempty →
                (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes b).Nonempty →
                mvVarsAt D.nodes a ⊆ uL.vars → mvVarsAt D.nodes b ⊆ uR.vars →
                ∃ vA vB, (Vtree.node vA vB).Subtree T' ∧ mvVarsAt acc a' ⊆ vA.vars ∧ mvVarsAt acc b' ⊆ vB.vars := by
              intro a' b' a b haV hbV haNe hbNe haSub hbSub
              rcases hSsub haNe haSub with ⟨uA', huA'⟩; rcases hSsub hbNe hbSub with ⟨uB', huB'⟩
              have hresAB : restrictVtree (Finset.univ.image orig) (.node uL uR) = some (.node uA' uB') := by
                simp [restrictVtree, huA', huB']
              have hvA := restrictVtree_isValid_and_vars _ uL hvalU.1 huA'
              have hvB := restrictVtree_isValid_and_vars _ uR hvalU.2.1 huB'
              have hrvA := reindexVtree_valid_and_vars hn orig uA' hvA.1 (by rw [hvA.2]; exact Finset.inter_subset_left)
              have hrvB := reindexVtree_valid_and_vars hn orig uB' hvB.1 (by rw [hvB.2]; exact Finset.inter_subset_left)
              refine ⟨reindexVtree hn orig uA', reindexVtree hn orig uB',
                by rw [hT'eq]; exact reindexVtree_subtree hn orig (restrictVtree_subtree _ hsubU hresAB hT0eq), ?_, ?_⟩
              · rw [haV, hrvA.2, hvA.2]; intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hj ⊢
                exact ⟨Finset.mem_image_of_mem orig (Finset.mem_univ j), haSub hj⟩
              · rw [hbV, hrvB.2, hvB.2]; intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hj ⊢
                exact ⟨Finset.mem_image_of_mem orig (Finset.mem_univ j), hbSub hj⟩
            rcases hdir with ⟨hLA, hRB⟩ | ⟨hLB, hRA⟩
            · rcases hstep hl'V hr'V (Finset.nonempty_iff_ne_empty.2 hSlNe)
                (Finset.nonempty_iff_ne_empty.2 hSrNe) hLA hRB with ⟨vL, vR, hs, h1, h2⟩
              exact ⟨vL, vR, hs, Or.inl ⟨h1, h2⟩⟩
            · rcases hstep hr'V hl'V (Finset.nonempty_iff_ne_empty.2 hSrNe)
                (Finset.nonempty_iff_ne_empty.2 hSlNe) hRA hLB with ⟨vL, vR, hs, h1, h2⟩
              exact ⟨vL, vR, hs, Or.inr ⟨h2, h1⟩⟩
          have hinv1 := hA.inv.append_one (.andNode [l', r']) hlt2 (fun ks h => by cases h; exact ⟨l', r', rfl⟩)
            (by intro _ _ h; cases h) (fun _ _ h => by cases h; exact hrespNew)
            (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
          have hgetA : (acc ++ [.andNode [l', r']])[acc.length]? = some (.andNode [l', r']) := by simp
          refine hpush (.andNode [l', r']) (by rw [hSk]; intro he; exact hSlNe (Finset.union_eq_empty.1 he).1)
            (by rw [hnd]; rfl) hinv1 (by intro _ _ h; cases h)
            (by rw [mvVarsAt_and2 hgetA hl'Lt hr'Lt, mvVarsAt_append hA.inv.wf hl'Lt,
              mvVarsAt_append hA.inv.wf hr'Lt, hl'V, hr'V, hSk])
            fun τ => by
              rw [mvEvalAt_and2 hgetA hl'Lt hr'Lt, mvEvalAt_append hA.inv.wf hl'Lt,
                mvEvalAt_append hA.inv.wf hr'Lt, hl'E τ, hr'E τ]
              constructor
              · rintro ⟨⟨σ₁, hσ₁, hag₁⟩, ⟨σ₂, hσ₂, hag₂⟩⟩
                have hgl := mvEvalAt_disj_glue D.nodes hdisjLR σ₁ σ₂
                refine ⟨fun u => if u ∈ mvVarsAt D.nodes l then σ₁ u else σ₂ u,
                  (hevAnd _).2 ⟨hgl.1.trans hσ₁, hgl.2.trans hσ₂⟩, fun j hj => ?_⟩
                rw [hSk, Finset.mem_union] at hj; rcases hj with hjl | hjr
                · simp [(Finset.mem_filter.1 hjl).2, hag₁ j hjl]
                · have hnot : orig j ∉ mvVarsAt D.nodes l :=
                    fun h1 => Finset.disjoint_left.1 hdisjLR h1 (Finset.mem_filter.1 hjr).2
                  simp [hnot, hag₂ j hjr]
              · rintro ⟨σ, hσ, hag⟩
                exact ⟨⟨σ, (hevAnd σ).1 hσ |>.1, fun j hj => hag j (hSk ▸ Finset.mem_union_left _ hj)⟩,
                  ⟨σ, (hevAnd σ).1 hσ |>.2, fun j hj => hag j (hSk ▸ Finset.mem_union_right _ hj)⟩⟩
    | orNode kids =>
      have hndK : D.nodes[k]? = some (.orNode kids) := by rw [hgetK, hnd]
      have hltK := hsm.1.1.2 k _ hndK
      have hsmK : ∀ c ∈ kids, mvVarsAt D.nodes c = mvVarsAt D.nodes k := fun c hc => hsm.2 k kids hndK c hc
      set kids' := kids.filterMap fun c => mp.getD c none
      change ForgetInv D orig T' (k + 1)
        (if kids'.isEmpty then (acc, mp ++ [none]) else (acc ++ [.orNode kids'], mp ++ [some acc.length])).1
        (if kids'.isEmpty then (acc, mp ++ [none]) else (acc ++ [.orNode kids'], mp ++ [some acc.length])).2
      by_cases hemp : kids'.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hS0 : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) = ∅ := by
          cases hkl : kids with
          | nil => exact absurd hkl (hneo k kids hndK)
          | cons c0 _ =>
            have hc0 : c0 ∈ kids := by rw [hkl]; exact List.mem_cons_self ..
            rw [← hsmK c0 hc0]; cases hmc : mp.getD c0 none with
            | none => exact (hA.spec c0 (hltK c0 hc0)).1.1 hmc
            | some c0' =>
              have hm : c0' ∈ kids' := List.mem_filterMap.2 ⟨c0, hc0, hmc⟩
              cases hkl' : kids' with | nil => rw [hkl'] at hm; cases hm | cons _ _ => simp [hkl'] at hemp
        exact hkeep none (by simp [hS0]) (fun _ h => by cases h)
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hne' : kids' ≠ [] := by cases hkl' : kids' with | nil => simp [hkl'] at hemp | cons _ _ => simp
        have hSNe : (Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k) ≠ ∅ := by
          cases hkl' : kids' with
          | nil => exact absurd hkl' hne'
          | cons c0' _ =>
            rcases List.mem_filterMap.1 (show c0' ∈ kids' by rw [hkl']; exact List.mem_cons_self ..) with ⟨c, hc, hmc⟩
            rw [← hsmK c hc]; intro he; have := (hA.spec c (hltK c hc)).1.2 he; rw [hmc] at this; cases this
        have hinfo' : ∀ c' ∈ kids', c' < acc.length ∧
            mvVarsAt acc c' = Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k := fun c' hc' => by
          rcases List.mem_filterMap.1 hc' with ⟨c, hc, hmc⟩
          rcases (hA.spec c (hltK c hc)).2 c' hmc with ⟨hlt', hv', _⟩; exact ⟨hlt', by rw [hv', hsmK c hc]⟩
        have hlt' : ∀ c' ∈ kids', c' < acc.length := fun c' hc' => (hinfo' c' hc').1
        have hget1 : (acc ++ [.orNode kids'])[acc.length]? = some (.orNode kids') := by simp
        have hvars1 : mvVarsAt (acc ++ [.orNode kids']) acc.length =
            Finset.univ.filter fun j : Fin n => orig j ∈ mvVarsAt D.nodes k :=
          mvVarsAt_orNode_const hget1 hne' hlt' fun c' hc' => by
            rw [mvVarsAt_append hA.inv.wf (hlt' c' hc'), (hinfo' c' hc').2]
        have hinv1 := hA.inv.append_one (.orNode kids') hlt' (by intro _ h; cases h) (by intro _ _ h; cases h)
          (by intro _ _ h; cases h) (fun ks h c hc => by cases h; rw [(hinfo' c hc).2, hvars1])
          (by intro _ h; cases h) (fun ks h => by cases h; exact hne')
        refine hpush (.orNode kids') hSNe (by rw [hnd]; exact filterMap_length_le kids _)
          hinv1 (by intro _ _ h; cases h) hvars1 fun τ => by
            rw [mvEvalAt_orNode hget1 hlt', List.any_eq_true]
            constructor
            · rintro ⟨c', hc', hev⟩; rcases List.mem_filterMap.1 hc' with ⟨c, hc, hmc⟩
              rcases (hA.spec c (hltK c hc)).2 c' hmc with ⟨hltc', _, hec'⟩
              rw [mvEvalAt_append hA.inv.wf hltc', hec' τ] at hev; rcases hev with ⟨σ, hσ, hag⟩
              exact ⟨σ, by rw [mvEvalAt_orNode hndK hltK, List.any_eq_true]; exact ⟨c, hc, hσ⟩,
                fun j hj => hag j (by simpa [hsmK c hc] using hj)⟩
            · rintro ⟨σ, hσ, hag⟩; rw [mvEvalAt_orNode hndK hltK, List.any_eq_true] at hσ
              rcases hσ with ⟨c, hc, hσc⟩
              cases hmc : mp.getD c none with
              | none => have := (hA.spec c (hltK c hc)).1.1 hmc; rw [hsmK c hc] at this; exact False.elim (hSNe this)
              | some c' =>
                have hc' : c' ∈ kids' := List.mem_filterMap.2 ⟨c, hc, hmc⟩
                rcases (hA.spec c (hltK c hc)).2 c' hmc with ⟨hltc', _, hec'⟩
                exact ⟨c', hc', by
                  rw [mvEvalAt_append hA.inv.wf hltc', hec' τ]
                  exact ⟨σ, hσc, fun j hj => hag j (by simpa [hsmK c hc] using hj)⟩⟩

/-- **Theorem 9 (`Kučera 2023`, full finite-domain statement):** Every BCT constraint `(x, P)` on
`m` variables with domains of size at most `d` and `n > 0` original variables (`orig : Fin n ↪ Fin m`)
is represented by a smooth structured DNNF `D` respecting a full valid v-tree `T'` with at most
`(3m - 2)d + 1` nodes and at most `(2m - 1)d + s` edges (`≤ (2m - 1)d + (m - 1)d^2`). Whenever
`sol(P)` is nonempty, `D` is constant-free with non-empty disjunctions and root support `Finset.univ`. -/
theorem theorem9_bctConstraint_to_sdnnf {n m d : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    (P : BCT m) (hd : P.csp.DomBounded d) :
    let T' := restrictVtreeToOrig hn orig (bctVtree P.tree)
    let D := forgetVarsMVNNF (compileBCT P) orig
    T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
    (∀ (idx : Nat) (j : Fin n) (a : Nat), D.nodes[idx]? = some (.lit j a) → a ∈ P.csp.dom (orig j)) ∧
    (∀ τ : Fin n → Nat, mvEval D τ = true ↔
      ∃ σ : Fin m → Nat, P.csp.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
    D.size ≤ (3 * m - 2) * d + 1 ∧
    D.numEdges ≤ (2 * m - 1) * d + P.treeRelSize ∧
    D.numEdges ≤ (2 * m - 1) * d + (m - 1) * d ^ 2 ∧
    ((∃ σ, P.csp.IsSolution σ) → MVNoConst D ∧ MVNonEmptyOr D ∧ mvVarsNNF D = Finset.univ) := by
  have hTfull := bctVtree_isFull P.tree
  have hT'full := (restrictVtreeToOrig_spec hn orig hTfull).1
  rcases lemmas11_13_compileBCT P with ⟨hsmP, _, hlitP, hevalP, hneP⟩
  rcases lemma12_compileBCT_bounds P hd with ⟨hszP, hedgeP1, hedgeP2⟩
  by_cases hsol : ∃ σ, P.csp.IsSolution σ
  · rcases hneP hsol with ⟨hncP, hneoP, hvarsP, hsatP⟩
    have hF := forgetLoop_spec hn orig hTfull hsmP hncP hneoP hsatP (compileBCT P).nodes.length (Nat.le_refl _)
    have hrSpec := hF.spec (compileBCT P).root hsmP.1.1.1
    have hSroot : (Finset.univ.filter fun j : Fin n =>
        orig j ∈ mvVarsAt (compileBCT P).nodes (compileBCT P).root) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change orig j ∈ mvVarsNNF (compileBCT P); rw [hvarsP]; exact Finset.mem_univ _
    have hneRoot : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    cases hmR : (forgetLoop (compileBCT P) orig (compileBCT P).nodes.length).2.getD (compileBCT P).root none with
    | none => exact False.elim (hneRoot (hSroot ▸ hrSpec.1.1 hmR))
    | some r' =>
      rcases hrSpec.2 r' hmR with ⟨hr'Lt, hr'V, hr'E⟩
      have hDeq : forgetVarsMVNNF (compileBCT P) orig =
          ⟨(forgetLoop (compileBCT P) orig (compileBCT P).nodes.length).1, r'⟩ := by
        dsimp only [forgetVarsMVNNF]; rw [hmR]
      have harLe := hF.arityLe; rw [List.take_length] at harLe
      rw [hDeq]
      refine ⟨hT'full,
        ⟨⟨⟨hr'Lt, hF.inv.wf⟩, hF.inv.bin, ⟨hT'full.1, hF.inv.respL, hF.inv.respA⟩⟩, hF.inv.smooth⟩,
        fun idx j a hnd => by rcases hF.litFrom idx j a hnd with ⟨u, hu⟩; exact hlitP u (orig j) a hu,
        fun τ => by
          rw [mvEval, hr'E τ]; simp only [hSroot, Finset.mem_univ, forall_true_left]
          exact exists_congr fun σ => and_congr_left fun _ => hevalP σ,
        le_trans hF.accLen hszP, le_trans harLe hedgeP1, le_trans harLe hedgeP2,
        fun _ => ⟨hF.inv.noConst, hF.inv.nonEmptyOr, by rw [mvVarsNNF, hr'V, hSroot]⟩⟩
  · have hDPconst : compileBCT P = MVNNF.constDAG m false := by
      dsimp only [compileBCT]
      split
      · rfl
      · rename_i hemp; exfalso
        have hinv : CompileInv P 0 (compileLoop P m) := by simpa using (compileLoop_spec P m (Nat.le_refl m)).1
        generalize hrl : (finsetNatToList (P.csp.dom P.tree.root)).filterMap
            (fun a => (compileLoop P m).table P.tree.root a) = rk at hemp
        cases rk with
        | nil => exact hemp rfl
        | cons k0 _ =>
          have hk0 : k0 ∈ (finsetNatToList (P.csp.dom P.tree.root)).filterMap
              (fun a => (compileLoop P m).table P.tree.root a) := by rw [hrl]; exact List.mem_cons_self ..
          rcases List.mem_filterMap.1 hk0 with ⟨a, _, hta⟩
          have hsp := (hinv.tableSpec P.tree.root (Nat.zero_le _) a).1 k0 hta
          rcases hinv.prefixInv.allSat k0 hsp.1 with ⟨σ, hσ⟩
          exact hsol ⟨σ, (P.isSubtreeSol_root_iff σ).1 (hsp.2.2 σ |>.1 hσ).1⟩
    have hDconst : forgetVarsMVNNF (compileBCT P) orig = MVNNF.constDAG n false := by
      rw [hDPconst]; simp [forgetVarsMVNNF, forgetLoop, MVNNF.constDAG]
    rw [hDconst]
    exact ⟨hT'full, (constDAG_isSmoothSDNNF hT'full.1 false).1,
      fun i _ _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd,
      fun τ => ⟨fun h => by simp [MVNNF.constDAG, mvEval, mvEvalAt] at h,
        fun ⟨σ, hσ, _⟩ => False.elim (hsol ⟨σ, hσ⟩)⟩,
      by simp [MVNNF.constDAG, MVNNF.size], by simp [MVNNF.constDAG, MVNNF.numEdges, MVNNFNode.arity],
      by simp [MVNNF.constDAG, MVNNF.numEdges, MVNNFNode.arity], fun h => False.elim (hsol h)⟩


end PNP.Kucera23BCTToSDNNFTheorem
