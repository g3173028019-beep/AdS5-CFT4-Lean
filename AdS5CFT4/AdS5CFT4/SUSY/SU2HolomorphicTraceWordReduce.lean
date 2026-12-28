import AdS5CFT4.SUSY.SU2HolomorphicTraceNormalTable
import Mathlib.Algebra.Module.BigOperators

/-! Actual arbitrary-length trace-word sorting, using
the original 2×2 polynomial matrix product on every
step, not merely a counting rule for abstract letters.
The resulting monomials have the correct length. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix MvPolynomial Finset
open scoped BigOperators Matrix

structure MatMonomial where
  coefficient:ℂ
  grams:List (Fin 6)
  output:Fin 8

def gramProd(l:List (Fin 6)):Three:=(l.map gramSix).prod
def evalMatMon(t:MatMonomial):ColorMat:=
  (C t.coefficient*gramProd t.grams) • canonMat t.output
def weightMatMon(t:MatMonomial):ℕ:=2*t.grams.length+canonDegree t.output

def stepMon(t:MatMonomial)(s:Step):MatMonomial:=
  ⟨t.coefficient*s.coefficient,t.grams++s.gram.toList,s.output⟩

lemma stepMon_read(t:MatMonomial)(s:Step):
    evalMatMon (stepMon t s)=(C t.coefficient*gramProd t.grams) • evalStep s:=by
  unfold evalMatMon stepMon evalStep gramProd gramOpt
  rw [smul_smul,map_mul,List.map_append,List.prod_append]
  cases s.gram <;> simp <;> ring_nf

lemma stepMon_degree(t:MatMonomial)(i:Fin 3)(s:Step)(H:s∈table i t.output):
    weightMatMon (stepMon t s)=weightMatMon t+1:=by
  have J:=table_degree i t.output s H
  unfold weightMatMon stepMon
  simp only [List.length_append]
  cases G:s.gram <;>simp [G] at J ⊢ <;>omega

def leftMonomials(i:Fin 3)(t:MatMonomial):List MatMonomial:=
  (table i t.output).map (stepMon t)

lemma actual_left_mon(i:Fin 3)(t:MatMonomial):
    actualLetter i*evalMatMon t=((leftMonomials i t).map evalMatMon).sum:=by
  calc
    _=(C t.coefficient*gramProd t.grams) • (actualLetter i*canonMat t.output):=by
      unfold evalMatMon
      rw [Matrix.mul_smul]
    _=((table i t.output).map (fun s=>evalMatMon (stepMon t s))).sum:=by
      rw [actual_left_table,List.smul_sum,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      exact (stepMon_read t s).symm
    _=_:=by simp [leftMonomials,List.map_map,Function.comp_def]

def evalMatList(l:List MatMonomial):ColorMat:=(l.map evalMatMon).sum

lemma actual_left_list(i:Fin 3)(l:List MatMonomial):
    actualLetter i*evalMatList l=evalMatList (l.flatMap (leftMonomials i)):=by
  induction l with
  |nil=>simp [evalMatList]
  |cons t l ih=>
    simp only [evalMatList,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,mul_add] at ih ⊢
    rw [actual_left_mon,ih]

def actualWord(w:List (Fin 3)):ColorMat:=(w.map actualLetter).prod

def normalWord:List (Fin 3)→List MatMonomial
  | [] => [⟨1,[],0⟩]
  | i::w => (normalWord w).flatMap (leftMonomials i)

theorem actual_normal_word(w:List (Fin 3)):
    actualWord w=evalMatList (normalWord w):=by
  induction w with
  |nil=>simp [actualWord,evalMatList,normalWord,evalMatMon,gramProd,canonMat]
  |cons i w ih=>
    change actualLetter i*actualWord w=_
    rw [ih,actual_left_list]
    rfl

theorem normal_word_grade(w:List (Fin 3))(t:MatMonomial)(H:t∈normalWord w):
    weightMatMon t=w.length:=by
  induction w generalizing t with
  |nil=>
    simp [normalWord] at H
    subst t
    rfl
  |cons i w ih=>
    rw [normalWord,List.mem_flatMap] at H
    obtain ⟨u,U,V⟩:=H
    rw [leftMonomials,List.mem_map] at V
    obtain ⟨s,S,rfl⟩:=V
    rw [stepMon_degree u i s S,ih u U]
    rfl

#print axioms actual_normal_word
#print axioms normal_word_grade
end AdS5CFT4.SUSY.SU2Holomorphic
