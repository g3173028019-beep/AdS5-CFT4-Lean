import AdS5CFT4.Protected.L5BKSCenteredEigen
import AdS5CFT4.Protected.BKSActualTwoLoopKernel
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 U2 U3 Q4_read d3 D4_sub U2_sub)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma bks_U2_C(a b:Fin K)(c:ℂ)(F:Poly K N):U2 a b (C c*F)=C c*U2 a b F:=by
 unfold U2
 simp only [pderiv_C_mul,Finset.mul_sum]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;ring
lemma bks_U3_C(a b d:Fin K)(c:ℂ)(F:Poly K N):U3 a b d (C c*F)=C c*U3 a b d F:=by
 unfold U3 d3
 simp only [pderiv_C_mul,Finset.mul_sum]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;apply sum_congr rfl;intro r _;ring
lemma bks_D4_C(c:ℂ)(F:Poly 2 N):D4 (C c*F)=C c*D4 F:=by
 simp only [D4,Q4_read,D2,bks_U2_C,bks_U3_C];ring
lemma bks_D2_C(a b:Fin K)(c:ℂ)(F:Poly K N):D2 a b (C c*F)=C c*D2 a b F:=by rw [D2,D2,bks_U2_C];ring
lemma bks_D2_sub(a b:Fin K)(F G:Poly K N):D2 a b (F-G)=D2 a b F-D2 a b G:=by simp only [D2,U2_sub];ring
def length5Protected(N:ℕ):Poly 2 N:=C (N:ℂ)*length5Source N-C (-3:ℂ)*length5Long N
theorem actual_l5_protected_D2(hN:0<N):D2 0 1 (length5Protected N)=0:=by
 rw [length5Protected,bks_D2_sub,bks_D2_C,bks_D2_C,actual_l5_source_D2,actual_l5_D2_eigen hN]
 simp only [map_natCast,map_neg,map_ofNat];ring
theorem actual_l5_protected_D4(hN:0<N):D4 (length5Protected N)=0:=actual_BKS_D2_kernel_D4 _ (actual_l5_protected_D2 hN)
theorem actual_l5_D4_eigen(hN:0<N):D4 (length5Long N)= -24*(N:Poly 2 N)^2*length5Long N:=by
 have E:=actual_l5_protected_D4 hN
 rw [length5Protected,D4_sub,bks_D4_C,bks_D4_C,actual_l5_source_D4 hN] at E
 simp only [map_natCast,map_neg,map_ofNat] at E
 apply mul_left_cancel₀ (show (3:Poly 2 N)≠0 by norm_num)
 linear_combination E
#print axioms actual_l5_protected_D2
#print axioms actual_l5_protected_D4
#print axioms actual_l5_D4_eigen
end AdS5CFT4.Protected.TwoLoopBPS
