import AdS5CFT4.Gauge.MarginalFGAngular
import AdS5CFT4.Protected.PBHSchouten
/-! Finite Weyl rescaling on arbitrary curved Euclidean metric,
not just linear or conformally flat. Reuse the actual PBH
coordinate connection and complete Ricci polynomial; evaluate
its still-unreduced quadratic term in the normal orthonormal
chart. The nonzero original Ricci is retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG.Weyl
open Real Matrix Finset
open AdS5CFT4.Protected.PBH
open scoped BigOperators
abbrev Vec:=B→ℝ
def cd(u:Vec)(k i j:B):ℝ:=delta k j*u i+delta k i*u j-delta i j*u k
def dot(u v:Vec):ℝ:=∑i:B,u i*v i
def tr(H:M):ℝ:=∑i:B,H i i
theorem cd_trace(u:Vec)(j:B):(∑k:B,cd u k k j)=4*u j:=by
  fin_cases j <;>norm_num [cd,delta,Fin.sum_univ_four] <;>ring
theorem cd_quad1(u:Vec)(i j:B):
    (∑k:B,∑l:B,cd u k k l*cd u l i j)=4*(2*u i*u j-delta i j*dot u u):=by
  rw [sum_comm]
  simp_rw [←sum_mul,cd_trace]
  fin_cases i <;>fin_cases j <;>norm_num [cd,delta,dot,Fin.sum_univ_four] <;>ring
theorem cd_quad2(u:Vec)(i j:B):
    (∑k:B,∑l:B,cd u k j l*cd u l i k)=6*u i*u j-2*delta i j*dot u u:=by
  fin_cases i <;>fin_cases j <;>norm_num [cd,delta,dot,Fin.sum_univ_four] <;>ring
theorem identity_inv(D:LocalFG)(x:X)(N:g₀ D x=1):inv₀ D x=1:=by
  have E:=D.inverse 0 x
  change g₀ D x*inv₀ D x=1 at E
  rw [N,one_mul] at E
  exact E
theorem grad_identity(D:LocalFG)(x:X)(N:g₀ D x=1)(i:B):
    grad D 0 x i=Dx D.sigma x i:=by
  unfold grad
  change (∑j:B,inv₀ D x i j*Dx D.sigma x j)=_
  simp [identity_inv D x N,Matrix.one_apply]
theorem actual_delta_identity(D:LocalFG)(x:X)(N:g₀ D x=1)(k i j:B):
    connectionDelta D x k i j=cd (Dx D.sigma x) k i j:=by
  unfold connectionDelta cd
  rw [N,grad_identity D x N k]
  simp [delta,Matrix.one_apply]
theorem actual_quad_Ricci(D:LocalFG)(x:X)(N:g₀ D x=1)(i j:B):
    ricciQuad D x i j=2*(Dx D.sigma x i*Dx D.sigma x j-
      delta i j*dot (Dx D.sigma x) (Dx D.sigma x)):=by
  unfold ricciQuad
  simp_rw [actual_delta_identity D x N,sum_sub_distrib]
  rw [cd_quad1,cd_quad2]
  ring
theorem trace_hess_identity(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x)(N:g₀ D x=1):
    divGrad D A x=tr (S.hess x):=by
  unfold tr
  rw [←trace_hess_normal D A S x hn,identity_inv D x N]
  simp [Matrix.one_apply]
def shiftedRic(Ric Hess:M)(u:Vec):M:=fun i j=>
  Ric i j-2*Hess i j-delta i j*tr Hess+2*(u i*u j-delta i j*dot u u)
theorem actual_finite_Ricci(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(K:GammaRegular D)
    (x:X)(hn:Normal D x)(N:g₀ D x=1)(i j:B):
    ricci (wGamma D 1) x i j=shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x) i j:=by
  rw [actual_normal_Ricci_polynomial D A S K 1 x hn,normal_Ricci_coefficient D A S x hn,
    actual_quad_Ricci D x N,trace_hess_identity D A S x hn N,N]
  unfold shiftedRic
  simp [delta,Matrix.one_apply]
  ring
theorem actual_shifted_trace(Ric Hess:M)(u:Vec):tr (shiftedRic Ric Hess u)=tr Ric-6*tr Hess-6*dot u u:=by
  unfold tr shiftedRic dot
  simp [delta,tr,dot,Fin.sum_univ_four]
  ring
def Ctensor(Ric:M):M:=fun i j=>Ric i j-tr Ric/3*delta i j
theorem actual_shifted_C(Ric Hess:M)(u:Vec)(i j:B):
    Ctensor (shiftedRic Ric Hess u) i j=
    Ctensor Ric i j-2*Hess i j+delta i j*tr Hess+2*u i*u j:=by
  unfold Ctensor
  rw [actual_shifted_trace]
  unfold shiftedRic
  ring
#print axioms actual_quad_Ricci
#print axioms actual_finite_Ricci
#print axioms actual_shifted_C
end AdS5CFT4.Gauge.MarginalFG.Weyl
