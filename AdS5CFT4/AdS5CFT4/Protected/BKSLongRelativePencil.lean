import AdS5CFT4.Protected.BKSLongAllRankAbsoluteGram
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset
open AdS5CFT4.SUSY.SL2Finite
open scoped BigOperators ComplexConjugate
def ncRelV(n:ℂ):Mat 3 ℂ:=!![-5*n,5*(-n^2+n+1),5*(n^2+n-1);4*(2-3*n^2),2*(2-3*n^2),2*(2-3*n^2);5*(9*n^2-8),5*n*(3*n+1),5*n*(3*n-1)]
def ncRelW(n:ℂ):Mat 3 ℂ:=!![0,-20*(n-2)*(3*n^2-2),20*(n+2)*(3*n^2-2);-20*n*(3*n^2-2),-20*(n-1)*(3*n^2-2),-20*(n+1)*(3*n^2-2);80*n*(3*n^2-2),40*n*(3*n^2-2),40*n*(3*n^2-2)]
def ncRelRate(n:ℂ):Fin 3→ℂ:=![-2*n,-4*(n-1),-4*(n+1)]
def ncRelWeight(n:ℂ):Fin 3→ℂ:=![200*n*(n-2)^2*(n+2)^2*(3*n^2-2)^2,400*n^2*(n-3)*(n-2)^2*(3*n^2-2)^2,400*n^2*(n+2)^2*(n+3)*(3*n^2-2)^2]
lemma ncRelV_det(n:ℂ):(ncRelV n).det=100*(n^2-4)*(3*n^2-2)^2:=by norm_num [ncRelV,Matrix.det_fin_three] <;>ring
lemma ncRelV_real(n:ℕ)(i j:Fin 3):conj (ncRelV (n:ℂ) i j)=ncRelV (n:ℂ) i j:=by fin_cases i <;>fin_cases j <;>norm_num [ncRelV,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
theorem ncRel_M2(N:ℕ):ncLongM2 N*ncRelV (N:ℂ)=ncRelW (N:ℂ):=by
 apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>norm_num [ncLongM2,ncRelV,ncRelW,Matrix.mul_apply,Fin.sum_univ_three] <;>ring
theorem ncRel_M4(N:ℕ):ncLongM4 N*ncRelV (N:ℂ)=ncRelW (N:ℂ)*diagonal (ncRelRate (N:ℂ)):=by
 apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>norm_num [ncLongM4,ncRelV,ncRelW,ncRelRate,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_three] <;>ring
theorem ncRel_QGram(n:ℂ):(ncRelV n).transpose*(ncScaledMetric n*ncRelW n)=diagonal (ncRelWeight n):=by
 apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>norm_num [ncRelV,ncScaledMetric,ncRelW,ncRelWeight,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Fin.sum_univ_three] <;>ring
theorem ncRelPencil_det(N:ℕ)(t:ℂ):(ncLongM2 N+t•ncLongM4 N).det=320*(N:ℂ)*(3*(N:ℂ)^2-2)*(1-2*(N:ℂ)*t)*(1-4*((N:ℂ)-1)*t)*(1-4*((N:ℂ)+1)*t):=by
 norm_num [Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,ncLongM2,ncLongM4] <;>ring
#print axioms ncRelV_det
#print axioms ncRel_M2
#print axioms ncRel_M4
#print axioms ncRel_QGram
#print axioms ncRelPencil_det
end AdS5CFT4.Protected.TwoLoopBPS
