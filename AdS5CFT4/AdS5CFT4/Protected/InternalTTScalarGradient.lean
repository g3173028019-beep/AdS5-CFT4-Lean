import AdS5CFT4.Protected.InternalTTActualHarmonic
/-! The actual null-power scalar multiplying the internal TT seed.
Its gradient annihilates the Killing form and differentiates that
form covariantly by −kY omega/L². These are full round-chart
gradient contractions, not abstract harmonic labels. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

lemma inverse_contract(L:ℝ)(y:Chart)(f g:Idx→ℂ):
 (∑i:Idx,∑j:Idx,inverse L i j y*f i*g j)=
 denominator y^2/(4*(L:ℂ)^2)*(∑i:Idx,f i*g i):=by
 have E(i:Idx):(∑j:Idx,inverse L i j y*f i*g j)=
  denominator y^2/(4*(L:ℂ)^2)*(f i*g i):=by
   rw [sum_eq_single i]
   · simp [inverse];ring
   · intro j _ H;simp [inverse,delta,Ne.symm H]
   · simp
 simp_rw [E,←Finset.mul_sum]

lemma pol_rot(y:Chart):(∑j:Idx,pol j*rot j y)=0:=by
 norm_num [rot,pol,a,b,Fin.sum_univ_five]
 ring_nf;simp [I_sq]

lemma pol_skew(i:Idx):(∑j:Idx,pol j*skew i j)=0:=by
 fin_cases i <;>norm_num [skew,pol,a,b,Fin.sum_univ_five,I_sq]

lemma pol_cross(i:Idx)(y:Chart):(∑j:Idx,pol j*crossed i j y)= -numerator y*rot i y:=by
 unfold crossed
 calc
  _=zc i y*(∑j:Idx,pol j*rot j y)-(∑j:Idx,pol j*zc j y)*rot i y:=by
    rw [mul_sum,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro j _;ring
  _=_:=by rw [pol_rot,pol_mix,mul_zero,zero_sub,neg_mul]
lemma coord_cross(i:Idx)(y:Chart):(∑j:Idx,zc j y*crossed i j y)= -(denominator y-1)*rot i y:=by
 unfold crossed
 calc
  _=zc i y*(∑j:Idx,zc j y*rot j y)-(∑j:Idx,zc j y^2)*rot i y:=by
    rw [mul_sum,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro j _;ring
  _=_:=by rw [rot_tangent,coord_sq,mul_zero,zero_sub,neg_mul]
lemma pol_dOmega(i:Idx)(y:Chart):(∑j:Idx,pol j*dOmega j i y)=
 -8*invPower 3 y*numerator y*rot i y:=by
 unfold dOmega
 calc
  _=4*invPower 2 y*(∑j:Idx,pol j*skew i j)+
    8*invPower 3 y*(∑j:Idx,pol j*crossed i j y):=by
    rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
  _=_:=by rw [pol_skew,pol_cross];ring
lemma coord_dOmega(i:Idx)(y:Chart):(∑j:Idx,zc j y*dOmega j i y)=
 (4*invPower 2 y-8*invPower 3 y*(denominator y-1))*rot i y:=by
 unfold dOmega
 calc
  _=4*invPower 2 y*(∑j:Idx,zc j y*skew i j)+
    8*invPower 3 y*(∑j:Idx,zc j y*crossed i j y):=by
    rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
  _=_:=by rw [skew_coord,coord_cross];ring

lemma selected_gradient(n:ℕ)(j:Idx)(y:Chart):
 partDeriv (selectedY (n+1)) y j=
 ((n:ℂ)+1)*pol j*term n (n+1) y-2*((n:ℂ)+1)*zc j y*term (n+1) (n+2) y:=by
 unfold selectedY
 rw [actual_term_derivative]
 simp [Nat.cast_add,show n+1+1=n+2 by omega]
lemma selected_gradient_smooth(n:ℕ)(j:Idx)(y:Chart):
 DifferentiableAt ℝ (fun z=>partDeriv (selectedY (n+1)) z j) y:=by
 simp_rw [selected_gradient]
 exact ((smooth_term n (n+1) y).const_mul _).sub
   (((smooth_zc j y).const_mul _).mul (smooth_term (n+1) (n+2) y))

theorem scalar_omega_orthogonal(L:ℝ)(n:ℕ)(y:Chart):
 (∑i:Idx,∑j:Idx,inverse L i j y*partDeriv (selectedY (n+1)) y i*omega j y)=0:=by
 rw [inverse_contract]
 simp_rw [selected_gradient,omega]
 have E:(∑i:Idx,(((n:ℂ)+1)*pol i*term n (n+1) y-2*((n:ℂ)+1)*zc i y*term (n+1) (n+2) y)*
   (4*invPower 2 y*rot i y))=
  4*((n:ℂ)+1)*term n (n+1) y*invPower 2 y*(∑i:Idx,pol i*rot i y)-
  8*((n:ℂ)+1)*term (n+1) (n+2) y*invPower 2 y*(∑i:Idx,zc i y*rot i y):=by
   rw [mul_sum,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
 rw [E,pol_rot,rot_tangent];ring

lemma term_mul_invPower(r s t:ℕ)(y:Chart):term r s y*invPower t y=term r (s+t) y:=by
 unfold term invPower;rw [pow_add];ring
lemma raw_gradient_covOmega(n:ℕ)(i:Idx)(y:Chart):
 (∑j:Idx,partDeriv (selectedY (n+1)) y j*dOmega j i y)=
 -16*((n:ℂ)+1)*term (n+1) (n+5) y*rot i y:=by
 simp_rw [selected_gradient]
 calc
  _= ((n:ℂ)+1)*term n (n+1) y*(∑j:Idx,pol j*dOmega j i y)-
       2*((n:ℂ)+1)*term (n+1) (n+2) y*(∑j:Idx,zc j y*dOmega j i y):=by
    rw [mul_sum,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
  _=_:=by
    rw [pol_dOmega,coord_dOmega]
    have H1:=term_mul_invPower n (n+1) 3 y
    have H2:=term_mul_invPower (n+1) (n+2) 2 y
    have H3:=term_mul_invPower (n+1) (n+2) 3 y
    have H4:=term_num n (n+4) y
    have H5:=term_den (n+1) (n+4) y
    rw [show n+1+3=n+4 by omega] at H1
    rw [show n+2+2=n+4 by omega] at H2
    rw [show n+2+3=n+5 by omega] at H3
    rw [show n+4+1=n+5 by omega] at H5
    linear_combination
       -8*((n:ℂ)+1)*numerator y*rot i y*H1-
       8*((n:ℂ)+1)*rot i y*H4-
       8*((n:ℂ)+1)*rot i y*H2+
       16*((n:ℂ)+1)*(denominator y-1)*rot i y*H3+
       16*((n:ℂ)+1)*rot i y*H5

theorem actual_scalar_covOmega{L:ℝ}(hL:0<L)(n:ℕ)(i:Idx)(y:Chart):
 (∑j:Idx,∑a:Idx,inverse L j a y*partDeriv (selectedY (n+1)) y j*covOmega L a i y)=
 -((n:ℂ)+1)/(L:ℂ)^2*selectedY (n+1) y*omega i y:=by
 rw [inverse_contract]
 simp_rw [actual_covOmega hL]
 rw [raw_gradient_covOmega]
 unfold selectedY omega term invPower
 rw [show n+5=(n+1)+4 by omega,pow_add _ (n+1) 4]
 have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [den_ne y,Z]
 ring

#print axioms scalar_omega_orthogonal
#print axioms actual_scalar_covOmega
end AdS5CFT4.Protected.KK.InternalTT
