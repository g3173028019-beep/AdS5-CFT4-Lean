import AdS5CFT4.SUSY.SL2FiniteHamiltonTrace4
import AdS5CFT4.SUSY.SL2FiniteHamiltonDouble
/-! Total physical derivative level two: the actual harmonic
matrix from the light-ray integral yields only these six
input pair rows. The spin cut leaves an arbitrary actual
output matrix word; no trace labels are counted as independent
at finite rank. K=3 retains all and only necessary modes. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
variable {A:Type*}[AddCommGroup A][Module ℂ A]
lemma ss00(f:Fin 3→Fin 3→A):spinSum 0 0 f=0:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
lemma ss01(f:Fin 3→Fin 3→A):spinSum 0 1 f=f 0 1-f 1 0:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
 abel
lemma ss10(f:Fin 3→Fin 3→A):spinSum 1 0 f=f 1 0-f 0 1:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
 abel
lemma ss02(f:Fin 3→Fin 3→A):spinSum 0 2 f=(3/2:ℂ) • f 0 2-f 1 1-(1/2:ℂ) • f 2 0:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
 module
lemma ss20(f:Fin 3→Fin 3→A):spinSum 2 0 f=(3/2:ℂ) • f 2 0-f 1 1-(1/2:ℂ) • f 0 2:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
 module
lemma ss11(f:Fin 3→Fin 3→A):spinSum 1 1 f=(2:ℂ) • f 1 1-f 0 2-f 2 0:=by
 norm_num [spinSum,VH,Fin.sum_univ_three,AdS5CFT4.Perturbative.SL2.h,harmonic]
 module
set_option backward.isDefEq.respectTransparency false in
lemma split_adj{N:ℕ}(hN:0<N)(a b k l:Fin 3):
 splitRead (N:=N) a b 1 (S k*S l)= -(T22 N a b k l)-(N:ℂ) • T4 N a b k l:=by
 unfold splitRead T22 T2 T4
 simp only [Matrix.mul_one,S_trace hN,zero_mul,zero_add,zero_sub,Matrix.trace_one]
 have E:trace (S (N:=N) k*S l*S a*S b)=trace (S a*S b*S k*S l):=(cycle4 _ _ _ _).trans (cycle4 _ _ _ _)
 rw [Matrix.trace_mul_comm (S b) (S a),E]
 simp only [Fintype.card_fin,MvPolynomial.smul_eq_C_mul,map_natCast]
set_option backward.isDefEq.respectTransparency false in
lemma split_sep{N:ℕ}(hN:0<N)(a b j l:Fin 3):
 splitRead (N:=N) a b (S j) (S l)=T22 N a j b l+T22 N b j a l:=by
 unfold splitRead T22 T2
 rw [S_trace hN,S_trace hN,mul_zero,zero_mul,sub_zero,sub_zero]
set_option backward.isDefEq.respectTransparency false in
lemma join_4{N:ℕ}(a b i j:Fin 3):
 joinRead (N:=N) a b (S i) (S j)=
 T4 N a i b j-T4 N a i j b-T4 N i a b j+T4 N i a j b:=by
 unfold joinRead br T4
 simp only [mul_sub,sub_mul,Matrix.trace_sub,←mul_assoc]
 abel
#print axioms ss02
#print axioms split_adj
#print axioms split_sep
#print axioms join_4
end AdS5CFT4.SUSY.SL2Finite
