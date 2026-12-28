import AdS5CFT4.SUSY.GluonFinitePrimary
/-! Actual four-primary nonplanar gluon block; retain the
computed color mixing rather than a label-space planar
Casimir inference. The primary basis (3A−2B,B−C,3D−2E,E−F)
has the true general weighted-lowering constraint. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
set_option backward.isDefEq.respectTransparency false
lemma Hg_add{N:ℕ}(P Q:Poly 3 N):Hg (P+Q)=Hg P+Hg Q:=by
 simp only [Hg,V,map_add,mul_add,Finset.sum_add_distrib,smul_add]
lemma Hg_sub{N:ℕ}(P Q:Poly 3 N):Hg (P-Q)=Hg P-Hg Q:=by
 simp only [Hg,V,map_sub,mul_sub,Finset.sum_sub_distrib,smul_sub]
lemma V_scale{N:ℕ}(a b c d:Fin 3)(r:ℂ)(P:Poly 3 N):V a b c d (r • P)=r • V a b c d P:=by
 simp only [V,pd_smul,mul_smul_comm,←Finset.smul_sum]
lemma Hg_scale{N:ℕ}(r:ℂ)(P:Poly 3 N):Hg (r • P)=r • Hg P:=by
 unfold Hg
 have H(a b c d:Fin 3):density a b c d • V a b c d (r • P)=r • (density a b c d • V a b c d P):=by
   rw [V_scale,smul_comm (density a b c d) r]
 simp only [H,←Finset.smul_sum]
 exact smul_comm _ _ _
theorem Hg_Q1{N:ℕ}(hN:0<N):
 Hg (Q1 N)=(41/3:ℂ) • Q1 N-(4/3:ℂ) • Q2 N+
   (2/(3*(N:ℂ))) • Q3 N-(2/(N:ℂ)) • Q4 N:=by
 rw [Q1,Hg_sub,Hg_scale,Hg_scale,Hg_SA hN,Hg_SB hN]
 try simp only [Q1,Q2,Q3,Q4]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_Q2{N:ℕ}(hN:0<N):
 Hg (Q2 N)=-(1/3:ℂ) • Q1 N+(14:ℂ) • Q2 N-
   (1/(N:ℂ)) • Q3 N-(4/(3*(N:ℂ))) • Q4 N:=by
 rw [Q2,Hg_sub,Hg_SB hN,Hg_SC hN]
 try simp only [Q1,Q2,Q3,Q4]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_Q3{N:ℕ}(hN:0<N):
 Hg (Q3 N)=-(28/(3*(N:ℂ))) • Q2 N+(43/3:ℂ) • Q3 N:=by
 rw [Q3,Hg_sub,Hg_scale,Hg_scale,Hg_DA hN,Hg_DB hN]
 try simp only [Q2,Q3]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_Q4{N:ℕ}(hN:0<N):
 Hg (Q4 N)=(8/(3*(N:ℂ))) • Q2 N-(2/3:ℂ) • Q3 N+(12:ℂ) • Q4 N:=by
 rw [Q4,Hg_sub,Hg_DB hN,Hg_DC hN]
 try simp only [Q2,Q3,Q4]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
def matrixH(N:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![41/3,-1/3,0,0;-4/3,14,-28/(3*N),8/(3*N);2/(3*N),-1/N,43/3,-2/3;-2/N,-4/(3*N),0,12]
theorem char_factor(N x:ℂ)(hN:N≠0):
 Matrix.det (x • (1:Matrix (Fin 4) (Fin 4) ℂ)-matrixH N)=
 (x-12)*(27*N^2*x^3-1134*N^2*x^2+15861*N^2*x-73874*N^2-156*x+2028)/(27*N^2):=by
 rw [Matrix.det_succ_row_zero]
 simp only [Fin.sum_univ_four]
 simp [matrixH,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.det_fin_three,smul_eq_mul,
   Matrix.submatrix_apply,Fin.succAbove]
 field_simp [hN]<;>ring
#print axioms Hg_Q1
#print axioms Hg_Q2
#print axioms Hg_Q3
#print axioms Hg_Q4
#print axioms char_factor
end AdS5CFT4.SUSY.GluonCollinear
