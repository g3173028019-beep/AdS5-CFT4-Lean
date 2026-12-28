import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
import AdS5CFT4.Protected.IIBThreeFormMass
/-! Complete actual stereographic sphere divergence for a nonzero
selected null-power harmonic at every integer k. This connects the
independent S⁵ harmonic eigenvalue k(k+4)/L² directly to the
ten-dimensional complex 3-form differential equation, with no
abstract angular-eigenvalue assumption needed on this branch. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
lemma scale_den(L:ℝ)(x:Chart):(sScale L x:ℂ)=2*(L:ℂ)*(denominator x)⁻¹:=by
 unfold sScale
 rw [den_real]
 push_cast;ring
lemma term_num(n s:ℕ)(x:Chart):numerator x*term n s x=term (n+1) s x:=by
 unfold term;rw [pow_succ];ring
lemma term_den(r s:ℕ)(x:Chart):denominator x*term r (s+1) x=term r s x:=by
 unfold term invPower;rw [pow_succ];field_simp [den_ne x]
lemma pol_sq:(∑i:Idx,pol i^2)=0:=by norm_num [Fin.sum_univ_succ,pol,Complex.I_sq]
lemma pol_mix(x:Chart):(∑i:Idx,pol i*zc i x)=numerator x:=by norm_num [Fin.sum_univ_succ,pol,numerator]
lemma coord_sq(x:Chart):(∑i:Idx,zc i x^2)=denominator x-1:=by unfold denominator;ring
lemma weight_grad(L:ℝ)(n:ℕ)(x:Chart)(i:Idx):
 (((sScale L x)^3:ℝ):ℂ)*partDeriv (selectedY (n+1)) x i=
 (2*(L:ℂ))^3*(((n:ℂ)+1)*pol i*term n (n+4) x-
  2*((n:ℂ)+1)*zc i x*term (n+1) (n+5) x):=by
 unfold selectedY
 rw [actual_term_derivative]
 push_cast
 rw [scale_den]
 unfold term invPower
 rw [show n+4=(n+1)+3 by omega,show n+5=(n+1+1)+3 by omega,pow_add _ (n+1) 3,pow_add _ (n+1+1) 3]
 push_cast;ring
lemma smooth_weight(L:ℝ)(n:ℕ)(x:Chart)(i:Idx):
 DifferentiableAt ℝ (fun y=>(((sScale L y)^3:ℝ):ℂ)*partDeriv (selectedY (n+1)) y i) x:=by
 simp_rw [weight_grad]
 have H1:DifferentiableAt ℝ (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y) x:=(smooth_term n (n+4) x).const_mul _
 have H2:DifferentiableAt ℝ (fun y=>2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x:=(((smooth_zc i x).const_mul _).mul (smooth_term (n+1) (n+5) x))
 have H:DifferentiableAt ℝ (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y-2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x:=H1.sub H2
 exact H.const_mul ((2*(L:ℂ))^3)
lemma weight_second(L:ℝ)(n:ℕ)(x:Chart)(i:Idx):
 partDeriv (fun y=>(((sScale L y)^3:ℝ):ℂ)*partDeriv (selectedY (n+1)) y i) x i=
 (2*(L:ℂ))^3*
 ((((n:ℂ)+1)*(n:ℂ)*term (n-1) (n+4) x)*pol i^2-
 (2*((n:ℂ)+1)*(2*(n:ℂ)+5)*term n (n+5) x)*(pol i*zc i x)-
 (2*((n:ℂ)+1)*term (n+1) (n+5) x)+
 (4*((n:ℂ)+1)*((n:ℂ)+5)*term (n+1) (n+6) x)*zc i x^2):=by
 simp_rw [weight_grad]
 have H1:DifferentiableAt ℝ (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y) x:=(smooth_term n (n+4) x).const_mul _
 have H2:DifferentiableAt ℝ (fun y=>2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x:=by
   exact (((smooth_zc i x).const_mul _).mul (smooth_term (n+1) (n+5) x))
 have H:DifferentiableAt ℝ (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y-2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x:=H1.sub H2
 rw [pd_const ((2*(L:ℂ))^3) (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y-2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x i H,
   pd_sub (fun y=>((n:ℂ)+1)*pol i*term n (n+4) y) (fun y=>2*((n:ℂ)+1)*zc i y*term (n+1) (n+5) y) x i H1 H2,
   pd_const (((n:ℂ)+1)*pol i) (term n (n+4)) x i (smooth_term _ _ _)]
 rw [pd_mul _ _ _ _ ((smooth_zc _ _).const_mul _) (smooth_term _ _ _),pd_const _ _ _ _ (smooth_zc _ _),pd_zc,if_pos rfl,
   actual_term_derivative,actual_term_derivative]
 simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_one_sub_one]
 rw [show n+4+1=n+5 by omega,show n+5+1=n+6 by omega]
 ring
theorem selected_divergence(L:ℝ)(n:ℕ)(x:Chart):
 divDensity L (selectedY (n+1)) x=
 -(2*(L:ℂ))^3*4*((n:ℂ)+1)*((n:ℂ)+5)*term (n+1) (n+6) x:=by
 unfold divDensity
 simp_rw [weight_second,←mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,←mul_sum]
 rw [pol_sq,pol_mix,coord_sq]
 norm_num [Finset.sum_const,nsmul_eq_mul]
 have A:=term_num n (n+5) x
 have B:=term_den (n+1) (n+5) x
 linear_combination
   -(2*(L:ℂ))^3*2*((n:ℂ)+1)*(2*(n:ℂ)+5)*A+
   (2*(L:ℂ))^3*4*((n:ℂ)+1)*((n:ℂ)+5)*B
theorem original_angular_mode{L:ℝ}(hL:0<L)(n:ℕ)(x:Chart):
 d5 (starFieldS L 1 (d5 (yField (selectedY (n+1))))) x univ=
 -(eigenvalue (n+1) L:ℂ)*starFieldS L 0 (yField (selectedY (n+1))) x univ:=by
 rw [true_sphere_lap hL _ _ (fun i=>smooth_weight L n x i),selected_divergence,top_star]
 unfold eigenvalue selectedY term invPower
 push_cast
 rw [scale_den,show n+6=(n+1)+5 by omega,pow_add _ (n+1) 5]
 have h:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [h]
 ring
def basepoint:Chart:=basis 0
theorem selected_nonzero(k:ℕ):selectedY k basepoint≠0:=by
 unfold selectedY term invPower
 exact mul_ne_zero (pow_ne_zero _ (by norm_num [numerator,zc,basepoint,basis]))
   (pow_ne_zero _ (inv_ne_zero (den_ne _)))
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.original_angular_mode
#print axioms AdS5CFT4.Protected.KK.ThreeForm.selected_nonzero
