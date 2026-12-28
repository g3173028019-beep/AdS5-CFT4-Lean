import AdS5CFT4.Protected.TwoLoopBPSLiteralWardAdjoint
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {K N:ℕ}
def totalGauss(u v:Fin N)(F:Poly 2 N):Poly 2 N:=literalColorL 0 u v F+literalColorL 1 u v F
lemma literal_diff_same(a:Fin K)(u v i j:Fin N)(F:Poly K N):
 pderiv (a,(i,j)) (literalColorL a u v F)=literalColorL a u v (pderiv (a,(i,j)) F)+(if i=v then pderiv (a,(u,j)) F else 0)-(if j=u then pderiv (a,(i,v)) F else 0):=by
 unfold literalColorL;rw [map_sub,left_color_diff,right_color_diff];ring
lemma literal_diff_off(a b:Fin K)(h:a≠b)(u v i j:Fin N)(F:Poly K N):
 pderiv (b,(i,j)) (literalColorL a u v F)=literalColorL a u v (pderiv (b,(i,j)) F):=by
 have A(r:Fin N):pderiv (b,(i,j)) (X (a,v,r):Poly K N)=0:=pderiv_X_of_ne (fun E=>h (congrArg Prod.fst E))
 have B(r:Fin N):pderiv (b,(i,j)) (X (a,r,u):Poly K N)=0:=pderiv_X_of_ne (fun E=>h (congrArg Prod.fst E))
 unfold literalColorL
 simp only [map_sub,map_sum,pderiv_mul,A,B,zero_mul,zero_add,pderiv_comm (b,(i,j)) _ F]
lemma totalGauss_add(u v:Fin N)(F G:Poly 2 N):totalGauss u v (F+G)=totalGauss u v F+totalGauss u v G:=by
 unfold totalGauss literalColorL;simp only [map_add,mul_add,sum_add_distrib];ring
lemma totalGauss_sub(u v:Fin N)(F G:Poly 2 N):totalGauss u v (F-G)=totalGauss u v F-totalGauss u v G:=by
 unfold totalGauss literalColorL;simp only [map_sub,mul_sub,sum_sub_distrib];ring
lemma totalGauss_zero(u v:Fin N):totalGauss u v (0:Poly 2 N)=0:=by simp [totalGauss,literalColorL]
lemma totalGauss_sum{ι:Type*}(s:Finset ι)(u v:Fin N)(A:ι→Poly 2 N):totalGauss u v (∑i∈s,A i)=∑i∈s,totalGauss u v (A i):=by
 induction s using Finset.induction_on with
 |empty=>simp [totalGauss_zero]
 |insert i s hi ih=>rw [sum_insert hi,totalGauss_add,ih,sum_insert hi]
theorem actual_totalGauss_diff(b:Fin 2)(u v i j:Fin N)(F:Poly 2 N):
 totalGauss u v (pderiv (b,(i,j)) F)=pderiv (b,(i,j)) (totalGauss u v F)+(if j=u then pderiv (b,(i,v)) F else 0)-(if i=v then pderiv (b,(u,j)) F else 0):=by
 have C:b=0∨b=1:=by omega
 rcases C with rfl|rfl
 · unfold totalGauss
   rw [map_add,literal_diff_same,literal_diff_off (1:Fin 2) 0 (by decide)];ring
 · unfold totalGauss
   rw [map_add,literal_diff_off (0:Fin 2) 1 (by decide),literal_diff_same];ring
#print axioms actual_totalGauss_diff
end AdS5CFT4.Protected.TwoLoopBPS
