import AdS5CFT4.Protected.IIBMassiveScalarLaurent
noncomputable section
namespace AdS5CFT4.Protected.IIBMassiveCharacter
open Finset
def cv(a b:Fin 3)(r s:ℤ):ℤ:=∑ i:Fin 5,∑ j:Fin 5,arr a ((i:ℤ)-2) ((j:ℤ)-2)*arr b (r-((i:ℤ)-2)) (s-((j:ℤ)-2))
def sing(a b:Fin 3):ℤ:=cv a b 0 0-cv a b 0 1-cv a b 3 0+cv a b 3 1-cv a b 1 (-1)+cv a b 1 2+cv a b 2 (-1)-cv a b 2 2
theorem actual_sing(a b:Fin 3):sing a b=!![1,0,1;0,1,0;1,0,3] a b:=by
 fin_cases a <;>fin_cases b <;>decide
def slot(i:Fin 5):Fin 3:=![0,1,2,1,0] i
def graded(t:ℤ):ℤ:=∑ i:Fin 5,∑ j:Fin 5,sing (slot i) (slot j)*t^((i:ℕ)+(j:ℕ))
theorem actual_graded_singlet(t:ℤ):graded t=1+3*t^2+7*t^4+3*t^6+t^8:=by
 unfold graded;simp_rw [actual_sing]
 norm_num [slot,Fin.sum_univ_succ] <;>ring
#print axioms actual_sing
#print axioms actual_graded_singlet
end AdS5CFT4.Protected.IIBMassiveCharacter
