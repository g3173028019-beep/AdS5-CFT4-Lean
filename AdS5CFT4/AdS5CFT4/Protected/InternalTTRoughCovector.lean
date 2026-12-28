import AdS5CFT4.Protected.InternalTTKillingCovariant
/-! Exact rough Laplace operator on the actual selected complex
Killing one-form, using both Christoffel terms of the covariant
Hessian and the original metric inverse. Its eigenvalue −4/L²
is independently computed before any tensor product ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

lemma y_cross(i:Idx)(y:Chart):
 (∑j:Idx,zc j y*crossed i j y)= -(denominator y-1)*rot i y:=by
 unfold crossed
 calc
   _=zc i y*(∑j:Idx,zc j y*rot j y)-(∑j:Idx,zc j y^2)*rot i y:=by
     rw [mul_sum,sum_mul,←sum_sub_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [rot_tangent,coord_sq,mul_zero,zero_sub];ring

lemma y_dOmega(i:Idx)(y:Chart):
 (∑j:Idx,zc j y*dOmega j i y)=4*invPower 2 y*rot i y-
   8*invPower 3 y*(denominator y-1)*rot i y:=by
 unfold dOmega
 calc
   _=4*invPower 2 y*(∑j:Idx,zc j y*skew i j)+
     8*invPower 3 y*(∑j:Idx,zc j y*crossed i j y):=by
     rw [mul_sum,mul_sum,←sum_add_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [skew_coord,y_cross];ring

lemma partial_trace_inner(i:Idx)(y:Chart):
 (∑j:Idx,(delta i j*rot j y+zc i y*skew j j-delta j j*rot i y-zc j y*skew i j))= -5*rot i y:=by
 rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib]
 simp_rw [skew_diag,mul_zero,delta_self,one_mul]
 rw [sum_delta,skew_coord]
 norm_num [Fintype.card_fin,nsmul_eq_mul]

lemma partial_trace(i:Idx)(y:Chart):
 (∑j:Idx,partDeriv (dOmega j i) y j)=
 -56*invPower 3 y*rot i y+48*invPower 4 y*(denominator y-1)*rot i y:=by
 simp_rw [dOmega_pd]
 calc
   _= -16*invPower 3 y*(∑j:Idx,zc j y*skew i j)-
     48*invPower 4 y*(∑j:Idx,zc j y*crossed i j y)+
     8*invPower 3 y*(∑j:Idx,(delta i j*rot j y+zc i y*skew j j-delta j j*rot i y-zc j y*skew i j)):=by
     rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [skew_coord,y_cross,partial_trace_inner];ring

lemma connection_trace_left(i:Idx)(y:Chart):
 (∑j:Idx,∑a:Idx,conn j j a y*dOmega a i y)=
 6*invPower 1 y*(∑j:Idx,zc j y*dOmega j i y):=by
 rw [sum_comm]
 simp_rw [←sum_mul,gamma_trace,mul_sum]
 apply sum_congr rfl;intro j _
 ring

lemma connection_trace_right_row(i j:Idx)(y:Chart):
 (∑a:Idx,conn j i a y*dOmega j a y)=
 -2*invPower 1 y*(zc j y*dOmega j i y-
     delta j i*(∑a:Idx,zc a y*dOmega j a y)):=by
 have E(a:Idx):conn j i a y*dOmega j a y=
  (-2*invPower 1 y)*(zc j y*(delta i a*dOmega j a y)+
  zc i y*(delta j a*dOmega j a y)-delta j i*(zc a y*dOmega j a y)):=by unfold conn;ring
 simp_rw [E,←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_delta,dOmega_diag,mul_zero,add_zero]

lemma connection_trace_right(i:Idx)(y:Chart):
 (∑j:Idx,∑a:Idx,conn j i a y*dOmega j a y)=
 -4*invPower 1 y*(∑j:Idx,zc j y*dOmega j i y):=by
 simp_rw [connection_trace_right_row,←mul_sum,sum_sub_distrib,delta_symm _ i,sum_delta]
 have E:(∑a:Idx,zc a y*dOmega i a y)= -(∑a:Idx,zc a y*dOmega a i y):=by
   rw [←sum_neg_distrib]
   apply sum_congr rfl;intro a _
   rw [dOmega_skew]
   ring
 rw [E]
 ring

def cov2Omega(L:ℝ)(j k i:Idx)(y:Chart):ℂ:=
 partDeriv (covOmega L k i) y j-
 (∑a:Idx,gamma L j k a y*covOmega L a i y)-
 (∑a:Idx,gamma L j i a y*covOmega L k a y)
def roughOmega(L:ℝ)(i:Idx)(y:Chart):ℂ:=
 ∑j:Idx,∑k:Idx,inverse L j k y*cov2Omega L j k i y

theorem actual_rough_omega{L:ℝ}(hL:0<L)(i:Idx)(y:Chart):
 roughOmega L i y= -(4/(L:ℂ)^2)*omega i y:=by
 unfold roughOmega
 have T(j:Idx):(∑k:Idx,inverse L j k y*cov2Omega L j k i y)=
 (denominator y^2/(4*(L:ℂ)^2))*cov2Omega L j j i y:=by
   rw [sum_eq_single j]
   · simp [inverse]
   · intro k _ h;simp [inverse,delta,Ne.symm h]
   · simp
 simp_rw [T,←mul_sum]
 unfold cov2Omega
 have Eq(j:Idx):covOmega L j i=dOmega j i:=by funext x;exact actual_covOmega hL j i x
 simp_rw [Eq,actual_covOmega hL,actual_gamma hL,sum_sub_distrib]
 rw [partial_trace,connection_trace_left,connection_trace_right,y_dOmega]
 unfold omega invPower
 have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [Z,den_ne y]
 ring

#print axioms actual_rough_omega
end AdS5CFT4.Protected.KK.InternalTT
