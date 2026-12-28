import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3WorldvolumeSugra
open Matrix Finset
open scoped BigOperators
abbrev V:=Fin 3→ℝ
abbrev M:=Matrix (Fin 4) (Fin 4) ℝ
abbrev I:=Fin 4 ⊕ Fin 6
abbrev Field:=Fin 6→M

def sig(i:Fin 4):ℝ:=if i=0 then -1 else 1
def eta(i j:Fin 4):ℝ:=if i=j then sig i else 0
def F(E B:V):M:= !![0,E 0,E 1,E 2;-E 0,0,B 2,-B 1;-E 1,-B 2,0,B 0;-E 2,B 1,-B 0,0]
def star(E B:V):M:=F B (-E)
def bil(A B:M):ℝ:=∑ i:Fin 4,∑ j:Fin 4,sig i*sig j*A i j*B i j
def stress(A:M)(i j:Fin 4):ℝ:=∑ k:Fin 4,sig k*A i k*A j k
def maxwell(A:M)(i j:Fin 4):ℝ:=stress A i j-eta i j*bil A A/4

theorem actual_dual_gram(E B U W:V):bil (star E B) (star U W)= -bil (F E B) (F U W):=by simp [bil,star,F,sig,Fin.sum_univ_succ];ring
theorem actual_dual_wedge_sym(E B U W:V):bil (star E B) (F U W)=bil (star U W) (F E B):=by simp [bil,star,F,sig,Fin.sum_univ_succ];ring
theorem actual_dual_stress(E B:V)(i j:Fin 4):
    stress (star E B) i j=stress (F E B) i j-eta i j*bil (F E B) (F E B)/2:=by
  fin_cases i <;> fin_cases j <;> simp [stress,star,F,sig,eta,bil,Fin.sum_univ_succ] <;> ring


#print axioms actual_dual_gram
#print axioms actual_dual_wedge_sym
#print axioms actual_dual_stress
end AdS5CFT4.Moduli.D3WorldvolumeSugra
