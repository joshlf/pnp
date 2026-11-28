import PNP.BinaryExternalParserLoop

/-!
# Initializer Input-Parser Prefix Phase (`PNP.BinaryExternalParserPrefix`)

This module verifies the prefix phase (`prepare_prefix`) of the parser in
`ExternalInitializerCandidate.program`: starting from the raw input layout
`0 1^e 0 1^n 0 w` followed by two blanks (`raw e n w L R`), it converts the
leading `0` and both unary-field terminators into blank delimiters, inserts a
separating blank before `w` via `insert_blank`, returns across `1^n`, and
enters `BinaryExternalParserLoop.loop` at `(j = 0, k = n, x = [])` in exact
cost `e + 2n + 5 * w.length + 14`.
-/
namespace PNP.BinaryExternalParserPrefix
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers PNP.BinaryMovingPacketFuelCore
open PNP.BinaryExternalParserLoop PNP.BinaryExternalCrossCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Starting configuration at `"enter"` for a raw codec prefix
`false :: 1^e ++ [false] ++ 1^n ++ [false] ++ w` followed by two explicit
trailing blanks and exterior frames `L, R`. -/
 def raw (e n : Nat) (w : Word) (L R : List Symbol) : Config :=
  (addr "enter",L,some false,List.replicate e (some true)++some false::
    (List.replicate n (some true)++some false::(w.map some++none::none::R)))

/-- Parses the two unary prefix fields `e` and `n`, converts their `false`
delimiters into blanks, inserts a blank before `w`, and enters the length-
checking loop `loop 0 n []` in `e + 2n + 5 * w.length + 14` steps. -/
 theorem prepare_prefix (e n : Nat) (w : Word) (L R : List Symbol) :
    Executes (step program) (raw e n w L R) (e+2*n+5*w.length+14)
      (loop 0 n [] (w.map some++none::R) (List.replicate e (some true)++none::L)) := by
  have henter := mem_at 0 (row "enter" reject (ref "prefixR" 3) reject) rfl
  have hp := mem_at 1 (go "prefixR" "readE" 2) rfl
  have he := mem_at 2 (row "readE" reject (ref "endE" 3) (ref "readE" 2)) rfl
  have he' := mem_at 3 (go "endE" "readN" 2) rfl
  have hn := mem_at 4 (row "readN" reject (ref "endN" 3) (ref "readN" 2)) rfl
  have hn' := mem_at 5 (go "endN" "splitSpace" 3) rfl
  have hlen := mem_at 18 (go "length" "length.scan" 2) rfl
  let rest := w.map some++none::none::R
  let body := List.replicate e (some true)++some false::(List.replicate n (some true)++some false::rest)
  have h₁ : step program (raw e n w L R)=some (addr "prefixR",L,none,body) :=
    node_step_auto _ _ _ _ henter rfl rfl
  have h₂ : step program (addr "prefixR",L,none,body)=
      some (cursor (addr "readE") (none::L) body) := go_step_auto _ _ _ hp rfl
  have se := scan_right program (addr "readE") (List.replicate e (some true)) (none::L)
    (some false::(List.replicate n (some true)++some false::rest)) (node_range _ _ he) (by
      intro a ha; have ht := (List.mem_replicate.mp ha).2; subst a
      exact node_ref_lookup _ _ _ _ he _ rfl)
  have h₃ : step program (addr "readE",List.replicate e (some true)++none::L,some false,
      List.replicate n (some true)++some false::rest)=
      some (addr "endE",List.replicate e (some true)++none::L,none,
        List.replicate n (some true)++some false::rest) := node_step_auto _ _ _ _ he rfl rfl
  have h₄ : step program (addr "endE",List.replicate e (some true)++none::L,none,
      List.replicate n (some true)++some false::rest)=
      some (cursor (addr "readN") (none::(List.replicate e (some true)++none::L))
        (List.replicate n (some true)++some false::rest)) := go_step_auto _ _ _ he' rfl
  have sn := scan_right program (addr "readN") (List.replicate n (some true))
    (none::(List.replicate e (some true)++none::L)) (some false::rest) (node_range _ _ hn) (by
      intro a ha; have ht := (List.mem_replicate.mp ha).2; subst a
      exact node_ref_lookup _ _ _ _ hn _ rfl)
  have h₅ : step program (addr "readN",List.replicate n (some true)++none::
      (List.replicate e (some true)++none::L),some false,rest)=
      some (addr "endN",List.replicate n (some true)++none::
        (List.replicate e (some true)++none::L),none,rest) := node_step_auto _ _ _ _ hn rfl rfl
  have h₆ : step program (addr "endN",List.replicate n (some true)++none::
      (List.replicate e (some true)++none::L),none,rest)=
      some (addr "splitSpace",List.replicate n (some true)++none::
        (List.replicate e (some true)++none::L),none,rest) := go_step_auto _ _ _ hn' rfl
  have hi := insert_blank "splitSpace" "toLength" w
    (List.replicate n (some true)++none::(List.replicate e (some true)++none::L)) R (by
      intro b hb
      apply parser_mem
      simp only [parserBlocks,List.mem_append,hb,or_true,true_or])
  have hc := cross_left "toLength" "length" [List.replicate n true]
    (List.replicate e (some true)++none::L) (none::(w.map some++none::R)) (by simp) (by
      intro b hb
      simp only [List.length_cons,List.length_nil] at hb
      apply parser_mem
      simp only [parserBlocks,List.mem_append,hb,or_true,true_or])
  have h₇ : step program (addr "length",List.replicate e (some true)++none::L,none,
      List.replicate n (some true)++none::none::(w.map some++none::R))=
      some (loop 0 n [] (w.map some++none::R) (List.replicate e (some true)++none::L)) := by
    apply go_step_auto _ _ _ hlen
    simp only [marked,List.replicate_zero,List.nil_append,List.map_replicate,List.map_nil]
    rfl
  simp only [List.reverse_replicate,List.length_replicate] at se sn
  simp only [fieldChain,passed,total,List.flatMap_cons,List.flatMap_nil,List.map_replicate,
    List.reverse_replicate,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.length_replicate,
    List.append_nil,List.singleton_append,Nat.add_zero,List.append_assoc] at hc
  have h := Executes.next h₁ (Executes.next h₂ (executes_trans se (Executes.next h₃
    (Executes.next h₄ (executes_trans sn (Executes.next h₅ (Executes.next h₆
      (executes_trans hi (executes_trans hc (Executes.next h₇ (Executes.refl _)))))))))))
  convert h using 1
  omega

end PNP.BinaryExternalParserPrefix
