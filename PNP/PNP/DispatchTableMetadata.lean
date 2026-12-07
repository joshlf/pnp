import PNP.DispatchTableFacts

/-!
Construction-time metadata and execution-transport lemmas for the concrete
dispatcher table `SelectedDispatchCandidate.programWithExits`.

This module checks that every block patch targets an in-range local row, that
every cross-block reference points to an existing block and valid local offset,
that the eight exit blocks land at their expected relocated rows, and that all
library-call blocks listed in `libraryNames` have empty patched source rows
(`EmptyPorts`), permitting direct execution transport via `executes_named`.
-/
namespace PNP.DispatchTableMetadata
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly PNP.DispatchTableFacts
open PNP.BinarySubroutineComposition
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Every patch entry `c` in every block `b ∈ blocks exits` targets a local row
index `c.1` strictly below `b.body.length`. -/
theorem patch_indices_valid (exits : Fin 8 → Row) :
    ∀ b∈blocks exits, ∀ c∈b.patches, c.1<b.body.length := by
  have h : (blocks exits).all (fun b => b.patches.all (fun c => decide (c.1<b.body.length)))=true := by
    simp [blocks,cleanupPath,List.range_succ,call,block,cross,crossTwo,toSymbol,
      copyAcross,PNP.PromotionSelectorCandidate.headPromotion,PNP.PromotionSelectorCandidate.unpairBlock,
      PNP.BinaryUnaryClear.First.programWithExit,PNP.BinaryUnaryClear.Second.programWithExit,
      List.ofFn_succ]
  intro b hb c hc
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h b hb) c hc)

/-- Every symbolic target reference `r` inside a patch of `blocks exits` names
an existing target block in `blocks exits` with an in-range local row `r.2.1`. -/
theorem references_valid (exits : Fin 8 → Row) :
    ∀ b∈blocks exits, ∀ c∈b.patches, ∀ r∈c.2,
      ∃ target∈blocks exits, target.name=r.1 ∧ r.2.1<target.body.length := by
  have h : (blocks exits).all (fun b => b.patches.all (fun c => c.2.all (fun r =>
      layout.any (fun t => t.1==r.1 && decide (r.2.1<t.2)))))=true := by
    change (blocks (fun _ => [])).all (fun b => b.patches.all (fun c => c.2.all (fun r =>
      layout.any (fun t => t.1==r.1 && decide (r.2.1<t.2)))))=true
    decide
  intro b hb c hc r hr
  have ha := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) c hc) r hr
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp ha
  rw [←layout_eq exits] at ht
  obtain ⟨target,hm,heq⟩ := List.mem_map.mp ht
  subst t
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  exact ⟨target,hm,he⟩

/-- Each of the eight public exit blocks `exitName i.val` appears in `blocks exits`. -/
theorem exit_mem (exits : Fin 8 → Row) (i : Fin 8) :
    block (exitName i.val) [exits i]∈blocks exits := by
  unfold blocks
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- At the address of exit `i`, `programWithExits exits` contains `exits i`
with its instruction target labels relocated by that exit's address. -/
theorem exit_row (exits : Fin 8 → Row) (i : Fin 8) :
    (programWithExits exits)[address (blocks exits) (exitName i.val)]?=
      some ((exits i).map (relocateInstruction (address (blocks exits) (exitName i.val)))) := by
  have hb : block (exitName i.val) [exits i]∈blocks exits := by
    unfold blocks
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨pre,post,hbs,hfresh⟩ := mem_decomposition _ _ hb (names_nodup exits)
  have hoff : (pre.flatMap (render (blocks exits))).length=address (blocks exits) (exitName i.val) := by
    rw [rendered_length,hbs]
    exact (address_at pre _ post hfresh).symm
  change ((blocks exits).flatMap (render (blocks exits)))[_]?=_
  rw [table_split _ pre _ post hbs]
  unfold embedded
  rw [←hoff,List.getElem?_append_right (by omega),Nat.sub_self]
  rw [List.getElem?_append_left (by simp [block])]
  rw [hoff]
  rfl

/-- In the standalone dispatcher `program` (empty exit rows), every exit address
stores the empty row `[]`. -/
@[simp] theorem standalone_exit_row (i : Fin 8) :
    program[address (blocks (fun _=>[])) (exitName i.val)]?=some [] := by
  simpa [program] using exit_row (fun _=>[]) i

/-- In the standalone dispatcher `program`, instruction lookup at any exit
address and any tape symbol returns `none` (stopping execution). -/
@[simp] theorem standalone_exit_lookup (i : Fin 8) (a : Symbol) :
    lookup program (address (blocks (fun _=>[])) (exitName i.val)) a=none := by
  simp [lookup]

/-- Names of all library-call blocks in the dispatcher assembly, excluding the
small bridge blocks whose steps are verified directly. -/
def libraryNames : List String :=
  ["copyInitial","outer","inner","splitInstruction","classify","clearFail","clearHalt"] ++
  (List.range 3).map (fun a => "reset"++toString a) ++
  (List.range 7).flatMap (fun k => ["promoteRaw"++toString k,"promoteIndex"++toString k]) ++
  (List.range 5).flatMap (fun i =>
    ["copySuccessor"++toString (i+1),"successor"++toString (i+1),"clearResult"++toString (i+1)])


/-- Every block in `blocks exits` whose name belongs to `libraryNames` has
`EmptyPorts`, meaning all of its patched source rows are empty `[]`. -/
theorem library_ports_empty (exits : Fin 8 → Row) :
    ∀ b∈blocks exits, b.name∈libraryNames → EmptyPorts b := by
  have h : (blocks exits).all (fun b =>
      !libraryNames.contains b.name || b.patches.all (fun c => b.body[c.1]? == some []))=true := by
    change (blocks (fun _=>[])).all (fun b =>
      !libraryNames.contains b.name || b.patches.all (fun c => b.body[c.1]? == some []))=true
    decide
  intro b hb hn c hc
  have ha := List.all_eq_true.mp h b hb
  have hn' : libraryNames.contains b.name=true := by simpa using hn
  rw [hn'] at ha
  simp only [Bool.not_true,Bool.false_or] at ha
  exact beq_iff_eq.mp (List.all_eq_true.mp ha c hc)

/-- Transport an exact `t`-step execution of a library block `b` into
`programWithExits exits` by shifting state labels by `address (blocks exits) b.name`.
Direct bridge blocks are intentionally excluded from `libraryNames`. -/
theorem executes_named (exits : Fin 8 → Row) (b : Block) (hb : b∈blocks exits)
    (hn : b.name∈libraryNames) {c d : Config} {t : Nat}
    (h : PNP.ClockedSearch.Executes (step b.body) c t d) :
    PNP.ClockedSearch.Executes (step (programWithExits exits))
      (shiftConfig (address (blocks exits) b.name) c) t
      (shiftConfig (address (blocks exits) b.name) d) :=
  executes_mem_table _ b hb (names_nodup exits) (library_ports_empty exits b hb hn) h

end PNP.DispatchTableMetadata
