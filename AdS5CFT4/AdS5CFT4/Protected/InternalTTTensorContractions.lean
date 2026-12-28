import AdS5CFT4.Protected.InternalTTKillingCovariant
/-! The genuinely null Killing one-form has nontrivial covariant
derivative square: contraction of its true first derivatives
is −omega⊗omega/L², not zero. This term is essential to the
internal TT rough Laplace value 10 rather than 8. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

lemma skew_cross(i k:Idx)(y:Chart):
 (∑j:Idx,skew i j*crossed k j y)= -rot i y*rot k y:=by
 unfold crossed
 calc
   _=zc k y*(∑j:Idx,skew i j*rot j y)-
     (∑j:Idx,zc j y*skew i j)*rot k y:=by
     rw [mul_sum,sum_mul,←sum_sub_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [skew_rot,skew_coord,mul_zero,zero_sub,neg_mul]

lemma cross_cross(i k:Idx)(y:Chart):
 (∑j:Idx,crossed i j y*crossed k j y)=(denominator y-1)*rot i y*rot k y:=by
 unfold crossed
 calc
   _=zc i y*zc k y*(∑j:Idx,rot j y*rot j y)-
    (zc i y*rot k y+rot i y*zc k y)*(∑j:Idx,zc j y*rot j y)+
     (∑j:Idx,zc j y^2)*rot i y*rot k y:=by
     rw [mul_sum,mul_sum,sum_mul,sum_mul,←sum_sub_distrib,←sum_add_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [rot_null,rot_tangent,coord_sq];ring

lemma cross_rot(i:Idx)(y:Chart):(∑j:Idx,crossed i j y*rot j y)=0:=by
 unfold crossed
 calc
   _=zc i y*(∑j:Idx,rot j y*rot j y)-rot i y*(∑j:Idx,zc j y*rot j y):=by
     rw [mul_sum,mul_sum,←sum_sub_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [rot_null,rot_tangent];ring

lemma dOmega_omega(i:Idx)(y:Chart):(∑j:Idx,dOmega j i y*omega j y)=0:=by
 unfold dOmega omega
 calc
   _=16*(invPower 2 y)^2*(∑j:Idx,skew i j*rot j y)+
   32*invPower 2 y*invPower 3 y*(∑j:Idx,crossed i j y*rot j y):=by
     rw [mul_sum,mul_sum,←sum_add_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by rw [skew_rot,cross_rot];ring

lemma omega_null(y:Chart):(∑j:Idx,omega j y*omega j y)=0:=by
 unfold omega
 calc
   _=16*invPower 2 y^2*(∑j:Idx,rot j y*rot j y):=by
     rw [mul_sum];apply sum_congr rfl;intro j _;ring
   _=_:=by rw [rot_null,mul_zero]

lemma dOmega_square(i k:Idx)(y:Chart):
 (∑j:Idx,dOmega j i y*dOmega j k y)= -64*invPower 6 y*rot i y*rot k y:=by
 unfold dOmega
 calc
   _=16*invPower 2 y^2*(∑j:Idx,skew i j*skew k j)+
  32*invPower 2 y*invPower 3 y*(∑j:Idx,skew i j*crossed k j y)+
  32*invPower 2 y*invPower 3 y*(∑j:Idx,skew k j*crossed i j y)+
  64*invPower 3 y^2*(∑j:Idx,crossed i j y*crossed k j y):=by
     rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
     apply sum_congr rfl;intro j _;ring
   _=_:=by
     rw [skew_skew,skew_cross,skew_cross,cross_cross]
     unfold invPower
     field_simp [den_ne y]
     ring

def crossDerivative(L:ℝ)(i k:Idx)(y:Chart):ℂ:=
 ∑j:Idx,∑a:Idx,inverse L j a y*covOmega L j i y*covOmega L a k y

theorem actual_cross_derivative{L:ℝ}(hL:0<L)(i k:Idx)(y:Chart):
 crossDerivative L i k y= -(1/(L:ℂ)^2)*tensor i k y:=by
 unfold crossDerivative
 simp_rw [actual_covOmega hL]
 have T(j:Idx):(∑a:Idx,inverse L j a y*dOmega j i y*dOmega a k y)=
   (denominator y^2/(4*(L:ℂ)^2))*(dOmega j i y*dOmega j k y):=by
   rw [sum_eq_single j]
   · simp [inverse,mul_assoc]
   · intro a _ h;simp [inverse,delta,Ne.symm h]
   · simp
 simp_rw [T,←mul_sum]
 rw [dOmega_square]
 unfold tensor omega invPower
 have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [Z,den_ne y]
 ring

#print axioms dOmega_square
#print axioms actual_cross_derivative
end AdS5CFT4.Protected.KK.InternalTT
