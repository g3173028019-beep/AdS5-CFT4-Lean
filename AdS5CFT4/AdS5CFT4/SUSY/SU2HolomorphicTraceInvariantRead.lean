import AdS5CFT4.SUSY.SU2HolomorphicTraceWordReduce
import AdS5CFT4.SUSY.SU2HolomorphicCanonTrace

/-! Taking the literal trace of the normal form leaves just
six quadratic Gram generators and the orientation
determinant, with each monomial carrying exactly the
original number of fields. This is an actual finite-rank
trace reduction, not an unrestricted word-counting ansatz. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

structure InvMonomial where
  coefficient:ℂ
  grams:List (Fin 6)
  orientation:Bool

def orientFactor(b:Bool):Three:=if b then determinantState else 1

def evalInvMon(t:InvMonomial):Three:=C t.coefficient*gramProd t.grams*orientFactor t.orientation

def weightInvMon(t:InvMonomial):ℕ:=2*t.grams.length+(if t.orientation then 3 else 0)

def evalInvList(l:List InvMonomial):Three:=(l.map evalInvMon).sum

def traceMon(t:MatMonomial):List InvMonomial:=
  ![[⟨2*t.coefficient,t.grams,false⟩],[],[],[],
    [⟨2*t.coefficient,t.grams++[1],false⟩],[⟨2*t.coefficient,t.grams++[2],false⟩],
    [⟨2*t.coefficient,t.grams++[4],false⟩],[⟨(2*Complex.I)*t.coefficient,t.grams,true⟩]] t.output

lemma trace_normal_polynomial(t:MatMonomial):
    evalInvList (traceMon t)=C t.coefficient*gramProd t.grams*traceCanon t.output:=by
  rcases t with ⟨a,g,b⟩
  fin_cases b <;>
    simp [traceMon,evalInvList,evalInvMon,orientFactor,gramProd,traceCanon,
      map_mul,map_ofNat] <;> ring

lemma actual_trace_mon(t:MatMonomial):
    (evalMatMon t).trace=evalInvList (traceMon t):=by
  rw [evalMatMon,Matrix.trace_smul,smul_eq_mul,actual_trace_canon,trace_normal_polynomial]

lemma trace_mon_grade(t:MatMonomial)(u:InvMonomial)(U:u∈traceMon t):
    weightInvMon u=weightMatMon t:=by
  rcases t with ⟨a,g,b⟩
  fin_cases b <;>simp [traceMon] at U
  all_goals
    subst u
    simp [weightInvMon,weightMatMon,canonDegree]
    <;>omega

def traceNormal(w:List (Fin 3)):List InvMonomial:=(normalWord w).flatMap traceMon

theorem actual_trace_normal(w:List (Fin 3)):(actualWord w).trace=evalInvList (traceNormal w):=by
  rw [actual_normal_word]
  unfold traceNormal
  generalize normalWord w=l
  induction l with
  |nil=>simp [evalMatList,evalInvList]
  |cons x l ih=>
    simp only [evalMatList,evalInvList,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,Matrix.trace_add] at ih ⊢
    rw [←ih,actual_trace_mon]
    rfl

theorem trace_normal_grade(w:List (Fin 3))(u:InvMonomial)(U:u∈traceNormal w):
    weightInvMon u=w.length:=by
  rw [traceNormal,List.mem_flatMap] at U
  obtain ⟨t,T,V⟩:=U
  rw [trace_mon_grade t u V,normal_word_grade w t T]

#print axioms actual_trace_normal
#print axioms trace_normal_grade
end AdS5CFT4.SUSY.SU2Holomorphic
