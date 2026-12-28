import AdS5CFT4.Gauge.STULongPhysicalBackground
/-! Actual EF pullback of the physical longitudinal perturbation.
A Schwarzschild radial gauge need not be regular at the horizon:
the finite EF components must be inspected. The branch below
is sufficient and necessary for finite transformed components
within the selected static radial-gauge representation, not a
claim that every physical ingoing solution is represented in it. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Matrix Finset
open scoped BigOperators
def tToV(c f:ℝ):Matrix N N ℝ:=!![1,-c/f,0;0,1,0;0,0,1]
def static3(R c f:ℝ):Matrix N N ℝ:=!![-R^4*f,0,0;0,R^4*c^2/f,0;0,0,R^6]
theorem true_EF_pullback(R c f:ℝ)(H:f≠0):
    (tToV c f).transpose*static3 R c f*tToV c f=efBase R c f:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,tToV,static3,efBase] <;>
    field_simp [H] <;>ring
def cTToV(c f:ℝ):Matrix N N ℂ:=!![1,-(c:ℂ)/(f:ℂ),0;0,1,0;0,0,1]
def staticPert(R f:ℝ)(u v w:ℂ):Matrix N N ℂ:=
  !![-(R:ℂ)^4*f*u,0,v;0,0,0;v,0,(R:ℂ)^6*w]
def efPert(R c f:ℝ)(u v w:ℂ):Matrix N N ℂ:=
  !![-(R:ℂ)^4*f*u,(R:ℂ)^4*c*u,v;
       (R:ℂ)^4*c*u,-(R:ℂ)^4*(c:ℂ)^2/(f:ℂ)*u,-(c:ℂ)/(f:ℂ)*v;
       v,-(c:ℂ)/(f:ℂ)*v,(R:ℂ)^6*w]
theorem actual_EF_perturbation(R c f:ℝ)(H:f≠0)(u v w:ℂ):
    (cTToV c f).transpose*staticPert R f u v w*cTToV c f=efPert R c f u v w:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,cTToV,staticPert,efPert] <;>
    field_simp [ofReal_ne_zero.mpr H] <;>ring
def regularPert(R c f:ℝ)(u v w:ℂ):Matrix N N ℂ:=
  !![-(R:ℂ)^4*(f:ℂ)^2*u,(R:ℂ)^4*c*f*u,f*v;
      (R:ℂ)^4*c*f*u,-(R:ℂ)^4*(c:ℂ)^2*u,-(c:ℂ)*v;
      f*v,-(c:ℂ)*v,(R:ℂ)^6*w]
theorem regular_EF_branch(R c f:ℝ)(H:f≠0)(u v w:ℂ):
    efPert R c f (f*u) (f*v) w=regularPert R c f u v w:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [efPert,regularPert] <;>
    field_simp [ofReal_ne_zero.mpr H] <;>ring
theorem actual_horizon_finite(R c:ℝ)(u v w:ℂ):
    regularPert R c 0 u v w=!![0,0,0;0,-(R:ℂ)^4*(c:ℂ)^2*u,-(c:ℂ)*v;0,-(c:ℂ)*v,(R:ℂ)^6*w]:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [regularPert]
theorem ingoing_wave(s k:ℂ)(v l χ:ℝ)(p:ℂ):
    phase s k (v-χ) l*(Complex.exp (s*(χ:ℂ))*p)=phase s k v l*p:=by
  unfold phase
  rw [←mul_assoc,←Complex.exp_add]
  congr 1;push_cast;ring
theorem regular_profile_continuous{H:ℝ}{R c f:ℝ→ℝ}{u v w:ℝ→ℂ}
    (JR:ContinuousAt R H)(JC:ContinuousAt c H)(JF:ContinuousAt f H)
    (JU:ContinuousAt u H)(JV:ContinuousAt v H)(JW:ContinuousAt w H)(a b:N):
    ContinuousAt (fun r=>regularPert (R r) (c r) (f r) (u r) (v r) (w r) a b) H:=by
  fin_cases a <;>fin_cases b <;>norm_num [regularPert]
  all_goals fun_prop
#print axioms true_EF_pullback
#print axioms actual_EF_perturbation
#print axioms actual_horizon_finite
#print axioms ingoing_wave
#print axioms regular_profile_continuous
end AdS5CFT4.Gauge.STULongDual
