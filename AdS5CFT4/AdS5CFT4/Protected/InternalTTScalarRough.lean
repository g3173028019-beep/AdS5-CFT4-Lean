import AdS5CFT4.Protected.InternalTTScalarGradient
/-! Actual scalar covariant Hessian of the null-power multiplier,
using the same round stereographic Christoffel as the tensor.
This binds the already known angular harmonic branch to the literal
second jet needed for the TT product Hessian. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def scalarHess(L:ℝ)(f:Chart→ℂ)(a b:Idx)(y:Chart):ℂ:=
 partDeriv (fun z=>partDeriv f z b) y a-
 ∑j:Idx,gamma L a b j y*partDeriv f y j
def scalarRough(L:ℝ)(f:Chart→ℂ)(y:Chart):ℂ:=
 ∑i:Idx,∑j:Idx,inverse L i j y*scalarHess L f i j y

lemma inverse_trace(L:ℝ)(y:Chart)(f:Idx→Idx→ℂ):
 (∑i:Idx,∑j:Idx,inverse L i j y*f i j)=
 denominator y^2/(4*(L:ℂ)^2)*(∑i:Idx,f i i):=by
 have E(i:Idx):(∑j:Idx,inverse L i j y*f i j)=
   denominator y^2/(4*(L:ℂ)^2)*f i i:=by
   rw [sum_eq_single i]
   · simp [inverse]
   · intro j _ H;simp [inverse,delta,Ne.symm H]
   · simp
 simp_rw [E,←Finset.mul_sum]

lemma selected_second_pd(n:ℕ)(i j:Idx)(y:Chart):
 partDeriv (fun z=>partDeriv (selectedY (n+1)) z i) y j=
 ((n:ℂ)+1)*(n:ℂ)*pol i*pol j*term (n-1) (n+1) y-
 2*((n:ℂ)+1)^2*(pol i*zc j y+zc i y*pol j)*term n (n+2) y-
 2*((n:ℂ)+1)*delta i j*term (n+1) (n+2) y+
 4*((n:ℂ)+1)*((n:ℂ)+2)*zc i y*zc j y*term (n+1) (n+3) y:=by
 simp_rw [selected_gradient]
 have A:DifferentiableAt ℝ (fun z=>((n:ℂ)+1)*pol i*term n (n+1) z) y:=(smooth_term n (n+1) y).const_mul _
 have B:DifferentiableAt ℝ (fun z=>2*((n:ℂ)+1)*zc i z*term (n+1) (n+2) z) y:=
   ((smooth_zc i y).const_mul _).mul (smooth_term _ _ y)
 rw [pd_sub _ _ _ _ A B,pd_const _ _ _ _ (smooth_term n (n+1) y),
     pd_mul _ _ _ _ ((smooth_zc i y).const_mul _) (smooth_term (n+1) (n+2) y),
     pd_const _ _ _ _ (smooth_zc i y),pd_zc,actual_term_derivative,actual_term_derivative]
 simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_one_sub_one,show n+1+1=n+2 by omega,
   show n+2+1=n+3 by omega,delta]
 ring

lemma selected_diag_partial_sum(n:ℕ)(y:Chart):
 (∑i:Idx,partDeriv (fun z=>partDeriv (selectedY (n+1)) z i) y i)=
 -2*((n:ℂ)+1)*(2*((n:ℂ)+1)+5)*term (n+1) (n+2) y+
 4*((n:ℂ)+1)*((n:ℂ)+2)*(denominator y-1)*term (n+1) (n+3) y:=by
 simp_rw [selected_second_pd]
 have E(i:Idx):((n:ℂ)+1)*(n:ℂ)*pol i*pol i*term (n-1) (n+1) y-
 2*((n:ℂ)+1)^2*(pol i*zc i y+zc i y*pol i)*term n (n+2) y-
 2*((n:ℂ)+1)*delta i i*term (n+1) (n+2) y+
 4*((n:ℂ)+1)*((n:ℂ)+2)*zc i y*zc i y*term (n+1) (n+3) y=
 ((n:ℂ)+1)*(n:ℂ)*term (n-1) (n+1) y*pol i^2-
 4*((n:ℂ)+1)^2*term n (n+2) y*(pol i*zc i y)-
 2*((n:ℂ)+1)*term (n+1) (n+2) y+
 4*((n:ℂ)+1)*((n:ℂ)+2)*term (n+1) (n+3) y*zc i y^2:=by rw [delta_self];ring
 simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,pol_sq,pol_mix,coord_sq]
 norm_num [Finset.sum_const,nsmul_eq_mul]
 have H:=term_num n (n+2) y
 linear_combination -4*((n:ℂ)+1)^2*H

lemma coord_selected_gradient(n:ℕ)(y:Chart):
 (∑j:Idx,zc j y*partDeriv (selectedY (n+1)) y j)=
 ((n:ℂ)+1)*term (n+1) (n+1) y-
 2*((n:ℂ)+1)*(denominator y-1)*term (n+1) (n+2) y:=by
 simp_rw [selected_gradient]
 calc
  _=((n:ℂ)+1)*term n (n+1) y*(∑j:Idx,pol j*zc j y)-
   2*((n:ℂ)+1)*term (n+1) (n+2) y*(∑j:Idx,zc j y^2):=by
    rw [mul_sum,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
  _=_:=by rw [pol_mix,coord_sq];have H:=term_num n (n+1) y;linear_combination ((n:ℂ)+1)*H

theorem actual_scalar_hessian_trace{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 (∑i:Idx,scalarHess L (selectedY (n+1)) i i y)=
 -4*((n:ℂ)+1)*((n:ℂ)+5)*term (n+1) (n+3) y:=by
 unfold scalarHess
 simp only [Finset.sum_sub_distrib]
 rw [selected_diag_partial_sum,Finset.sum_comm (s:=univ) (t:=univ)]
 have C:(∑j:Idx,∑i:Idx,gamma L i i j y*partDeriv (selectedY (n+1)) y j)=
 6*invPower 1 y*(∑j:Idx,zc j y*partDeriv (selectedY (n+1)) y j):=by
   simp_rw [actual_gamma hL,←Finset.sum_mul,gamma_trace]
   rw [mul_sum];apply sum_congr rfl;intro j _;ring
 rw [C,coord_selected_gradient]
 have H1:=term_mul_invPower (n+1) (n+1) 1 y
 have H2:=term_mul_invPower (n+1) (n+2) 1 y
 have H3:=term_den (n+1) (n+2) y
 rw [show n+1+1=n+2 by omega] at H1
 rw [show n+2+1=n+3 by omega] at H2 H3
 linear_combination
  -6*((n:ℂ)+1)*H1+
   12*((n:ℂ)+1)*(denominator y-1)*H2+
   4*((n:ℂ)+1)*((n:ℂ)+5)*H3

theorem actual_scalar_rough{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 scalarRough L (selectedY (n+1)) y=
 -((n:ℂ)+1)*((n:ℂ)+5)/(L:ℂ)^2*selectedY (n+1) y:=by
 rw [scalarRough,inverse_trace,actual_scalar_hessian_trace hL]
 unfold selectedY term invPower
 rw [show n+3=(n+1)+2 by omega,pow_add _ (n+1) 2]
 have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [Z,den_ne y]

#print axioms actual_scalar_hessian_trace
#print axioms actual_scalar_rough
end AdS5CFT4.Protected.KK.InternalTT
