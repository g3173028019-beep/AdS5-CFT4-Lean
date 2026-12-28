import AdS5CFT4.Perturbative.GKPScalarFiniteGWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Actual subtraction reference periods. Differentiate the genuine
damped half-line integrals using a common integrable exponential
bound, evaluate the complex Laplace transform, and fix constants
at zero. This is not a formal integration of a UV singular kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def uvRefCos(u t:ℝ):ℝ:=Real.exp (-t)*((1-Real.cos (u*t))/t)
def uvRefSin(u t:ℝ):ℝ:=Real.exp (-t)*(Real.sin (u*t)/t)

theorem uvExp_L1:IntegrableOn (fun t:ℝ=>Real.exp (-t)) (Ioi 0):=by
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) 0

theorem uvRefCos_L1(u:ℝ):IntegrableOn (uvRefCos u) (Ioi 0):=by
  apply (uvExp_L1.const_mul |u|).mono' (by unfold uvRefCos;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [Real.norm_eq_abs,uvRefCos,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (cos_rapidity_bound u T) (Real.exp_pos _).le).trans_eq (by ring)

theorem uvRefSin_L1(u:ℝ):IntegrableOn (uvRefSin u) (Ioi 0):=by
  apply (uvExp_L1.const_mul |u|).mono' (by unfold uvRefSin;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [Real.norm_eq_abs,uvRefSin,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (sin_rapidity_bound u T) (Real.exp_pos _).le).trans_eq (by ring)

theorem uvLaplace(u:ℝ):
    (∫t in Ioi (0:ℝ),Real.exp (-t)*Real.cos (u*t))=1/(1+u^2) ∧
    (∫t in Ioi (0:ℝ),Real.exp (-t)*Real.sin (u*t))=u/(1+u^2):=by
  let z:ℂ:= -1+Complex.I*u
  have R:z.re<0:=by simp [z,Complex.mul_re]
  have G:=integrableOn_exp_mul_complex_Ioi R 0
  have X(t:ℝ):(Complex.exp (z*t)).re=Real.exp (-t)*Real.cos (u*t):=by
    rw [Complex.exp_re];simp [z,Complex.mul_re,Complex.mul_im]
  have Y(t:ℝ):(Complex.exp (z*t)).im=Real.exp (-t)*Real.sin (u*t):=by
    rw [Complex.exp_im];simp [z,Complex.mul_re,Complex.mul_im]
  constructor
  · simp_rw [←X]
    change (∫t:ℝ in Ioi 0,RCLike.re (Complex.exp (z*(t:ℂ))))=_
    rw [integral_re G,integral_exp_mul_complex_Ioi R]
    simp [z,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]
  · simp_rw [←Y]
    change (∫t:ℝ in Ioi 0,RCLike.im (Complex.exp (z*(t:ℂ))))=_
    rw [integral_im G,integral_exp_mul_complex_Ioi R]
    simp [z,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]

theorem uvRefCos_jet(u:ℝ):
    HasDerivAt (fun a=>∫t in Ioi (0:ℝ),uvRefCos a t) (u/(1+u^2)) u:=by
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=uvRefCos) (F':=fun a t=>Real.exp (-t)*Real.sin (a*t))
    (bound:=fun t:ℝ=>Real.exp (-t)) (univ_mem (f:=𝓝 u))
    (Eventually.of_forall (fun a=>(show Measurable (uvRefCos a) by unfold uvRefCos;fun_prop).aestronglyMeasurable))
    (uvRefCos_L1 u)
    (by fun_prop)
    (by filter_upwards with t
        intro a _
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_sin_le_one _))
    uvExp_L1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
        change 0<t at T
        intro a _
        have D:=((((hasDerivAt_id a).mul_const t).cos.const_sub 1).div_const t).const_mul (Real.exp (-t))
        unfold uvRefCos
        convert D using 1
        · funext x; rfl
        · change Real.exp (-t)*Real.sin (a*t)=Real.exp (-t)*(-(-Real.sin (a*t)*(1*t))/t)
          field_simp [T.ne'] <;> ring)
  rw [←(uvLaplace u).2]
  exact H.2

theorem uvRefSin_jet(u:ℝ):
    HasDerivAt (fun a=>∫t in Ioi (0:ℝ),uvRefSin a t) (1/(1+u^2)) u:=by
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=uvRefSin) (F':=fun a t=>Real.exp (-t)*Real.cos (a*t))
    (bound:=fun t:ℝ=>Real.exp (-t)) (univ_mem (f:=𝓝 u))
    (Eventually.of_forall (fun a=>(show Measurable (uvRefSin a) by unfold uvRefSin;fun_prop).aestronglyMeasurable))
    (uvRefSin_L1 u)
    (by fun_prop)
    (by filter_upwards with t
        intro a _
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_cos_le_one _))
    uvExp_L1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
        change 0<t at T
        intro a _
        have D:=(((hasDerivAt_id a).mul_const t).sin.div_const t).const_mul (Real.exp (-t))
        unfold uvRefSin
        convert D using 1
        · funext x; rfl
        · change Real.exp (-t)*Real.cos (a*t)=Real.exp (-t)*(Real.cos (a*t)*(1*t)/t)
          field_simp [T.ne'] <;> ring)
  rw [←(uvLaplace u).1]
  exact H.2

theorem uv_actual_ref_cos(u:ℝ):(∫t in Ioi (0:ℝ),uvRefCos u t)=Real.log (1+u^2)/2:=by
  let F:ℝ→ℝ:=(fun a=>(∫t in Ioi (0:ℝ),uvRefCos a t))-(fun a=>Real.log (1+a^2)/2)
  have J(a:ℝ):HasDerivAt F 0 a:=by
    have D:=(((hasDerivAt_id a).pow 2).const_add 1).log (by positivity : 1+a^2≠0)
    have E:=D.div_const 2
    have Z:(2*a/(1+a^2))/2=a/(1+a^2):=by ring
    have R:HasDerivAt (fun a:ℝ=>Real.log (1+a^2)/2) (a/(1+a^2)) a:=by simpa [Z] using E
    simpa only [F,sub_self] using (uvRefCos_jet a).sub R
  have E:=is_const_of_deriv_eq_zero (fun a=>(J a).differentiableAt) (fun a=>(J a).deriv)
  have H:=E u 0
  have Z:F 0=0:=by simp [F,uvRefCos]
  rw [Z] at H
  exact sub_eq_zero.mp H

theorem uv_actual_ref_sin(u:ℝ):(∫t in Ioi (0:ℝ),uvRefSin u t)=Real.arctan u:=by
  let F:ℝ→ℝ:=(fun a=>(∫t in Ioi (0:ℝ),uvRefSin a t))-Real.arctan
  have J(a:ℝ):HasDerivAt F 0 a:=by
    simpa only [F,sub_self] using (uvRefSin_jet a).sub (Real.hasDerivAt_arctan a)
  have E:=is_const_of_deriv_eq_zero (fun a=>(J a).differentiableAt) (fun a=>(J a).deriv)
  have H:=E u 0
  have Z:F 0=0:=by simp [F,uvRefSin]
  rw [Z] at H
  exact sub_eq_zero.mp H

#print axioms uv_actual_ref_cos
#print axioms uv_actual_ref_sin
end AdS5CFT4.Perturbative.BES.Cusp
