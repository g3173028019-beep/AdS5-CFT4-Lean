import AdS5CFT4.Perturbative.OctagonFermiReflection
import AdS5CFT4.Perturbative.CuspSunsetCatalan
/-! Symmetric positive UD ladder parameter from the source
one-dimensional triangle ladder representation. The normalized
mass ratio t=e^{-h}/(1+e^{-h})² lies in (0,1/4) for h>0.
The actual measured integral and its exponential Jacobian,
rather than its literature polylogarithmic asymptotic, connect
to the independently verified logistic reflection identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.CuspSunset (expCut expCut_image expCut_jet expCut_inj)
open scoped Topology

def massRatio(h:ℝ):ℝ:=exp (-h)/(1+exp (-h))^2
def discriminantInv(h:ℝ):ℝ:=(1+exp (-h))/(1-exp (-h))
def duDensity(k:ℕ)(t x:ℝ):ℝ:=(-log x)^k/(t*x^2+(1-2*t)*x+t)
def duIntegral(k:ℕ)(t:ℝ):ℝ:=∫x in Ioo 0 1,duDensity k t x

theorem ratio_bounds(h:ℝ)(H:0<h):0 < massRatio h ∧ massRatio h < 1/4:=by
  unfold massRatio
  constructor
  · positivity
  · have A:exp (-h)<1:=exp_lt_one_iff.mpr (by linarith)
    apply (div_lt_iff₀ (by positivity)).mpr
    have Q:0<(1-exp (-h))^2:=sq_pos_of_pos (sub_pos.mpr A)
    nlinarith

theorem rat_partial(a x:ℝ)(A:0<a)(B:a<1)(X:0<x):
    x/((a/(1+a)^2)*x^2+(1-2*(a/(1+a)^2))*x+(a/(1+a)^2))=
      (1+a)/(1-a)*(x/(x+a)-(a*x)/(a*x+1)):=by
  have E:(a/(1+a)^2)*x^2+(1-2*(a/(1+a)^2))*x+(a/(1+a)^2)=
      (x+a)*(a*x+1)/(1+a)^2:=by field_simp <;>ring
  rw [E]
  field_simp [show 1-a≠0 by linarith,show x+a≠0 by positivity,show a*x+1≠0 by positivity]
  ring

theorem logistic_shift_ratio(h v:ℝ):
    logistic (v-h)=exp (-v)/(exp (-v)+exp (-h)):=by
  unfold logistic
  rw [sub_eq_add_neg,exp_add]
  have E:=exp_neg v
  rw [E]
  field_simp [show exp v≠0 from (exp_pos _).ne']

theorem logistic_reflect_ratio(h v:ℝ):
    logistic (v+h)=exp (-h)*exp (-v)/(exp (-h)*exp (-v)+1):=by
  unfold logistic
  rw [exp_add,exp_neg,exp_neg]
  field_simp [show exp v≠0 from (exp_pos _).ne',show exp h≠0 from (exp_pos _).ne']

theorem duJacobian(k:ℕ)(h v:ℝ)(H:0<h):
    abs (-exp (-v)) • duDensity k (massRatio h) (expCut v)=
      discriminantInv h*(shiftedMom k h v-shiftedMom k (-h) v):=by
  have E:=rat_partial (exp (-h)) (exp (-v)) (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) (exp_pos _)
  simp only [abs_neg,abs_of_pos (exp_pos _),smul_eq_mul,duDensity,expCut,log_exp,neg_neg,
    shiftedMom,sub_neg_eq_add,logistic_shift_ratio,logistic_reflect_ratio]
  unfold massRatio discriminantInv
  rw [show exp (-v)*(v^k/(exp (-h)/(1+exp (-h))^2 * exp (-v)^2 +
    (1-2*(exp (-h)/(1+exp (-h))^2))*exp (-v)+exp (-h)/(1+exp (-h))^2))=
    v^k*(exp (-v)/(exp (-h)/(1+exp (-h))^2 * exp (-v)^2 +
    (1-2*(exp (-h)/(1+exp (-h))^2))*exp (-v)+exp (-h)/(1+exp (-h))^2)) by ring,E]
  ring

theorem duDensity_L1(k:ℕ)(h:ℝ)(H:0<h):IntegrableOn (duDensity k (massRatio h)) (Ioo 0 1):=by
  have A:=integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=expCut) measurableSet_Ioi
    (fun v _=>(expCut_jet v).hasDerivWithinAt) expCut_inj (duDensity k (massRatio h))
  rw [expCut_image] at A
  apply A.mpr
  apply (((shiftedMom_L1 k h).sub (shiftedMom_L1 k (-h))).const_mul (discriminantInv h)).congr
  filter_upwards with v
  exact (duJacobian k h v H).symm

theorem duIntegral_reflection(k:ℕ)(h:ℝ)(H:0<h):
    duIntegral k (massRatio h)=discriminantInv h*(shiftedInt k h-shiftedInt k (-h)):=by
  have A:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=expCut) measurableSet_Ioi
    (fun v _=>(expCut_jet v).hasDerivWithinAt) expCut_inj (duDensity k (massRatio h))
  rw [expCut_image] at A
  unfold duIntegral shiftedInt
  rw [A,setIntegral_congr_fun measurableSet_Ioi (fun v _=>duJacobian k h v H),integral_const_mul,
    integral_sub (shiftedMom_L1 k h) (shiftedMom_L1 k (-h))]

#print axioms duDensity_L1
#print axioms duIntegral_reflection
end AdS5CFT4.Perturbative.Octagon
