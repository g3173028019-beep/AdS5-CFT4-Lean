import Mathlib

/-! A direct real integral bridge for the rational S=4 mirror kernel:
actual simple complex-pole terms on a common symmetric real interval
have signed π i limits; a separate higher-pole primitive is needed.
This does not assume individual simple-pole terms are Lebesgue L1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def atom(a b x:ℝ):ℂ:=((x:ℂ)-(a:ℂ)-(b:ℂ)*I)⁻¹

theorem denom_nonzero(a x:ℝ){b:ℝ}(B:b≠0):
    (x:ℂ)-(a:ℂ)-(b:ℂ)*I≠0:=by
  intro E
  have H:=congrArg Complex.im E
  simp at H
  exact B H

theorem atom_cont(a b:ℝ)(B:b≠0):Continuous (atom a b):=by
  unfold atom
  exact (by fun_prop:Continuous (fun x:ℝ=>(x:ℂ)-(a:ℂ)-(b:ℂ)*I)).inv₀
    (fun x=>denom_nonzero a x B)

theorem atom_parts(a b x:ℝ):
    (atom a b x).re=(x-a)/(b^2+(x-a)^2) ∧
    (atom a b x).im=b/(b^2+(x-a)^2):=by
  unfold atom
  rw [Complex.inv_re,Complex.inv_im]
  have R:((x:ℂ)-(a:ℂ)-(b:ℂ)*I).re=x-a:=by simp
  have J:((x:ℂ)-(a:ℂ)-(b:ℂ)*I).im= -b:=by simp
  rw [normSq_apply,R,J,neg_neg,show (x-a)*(x-a)+ -b* -b=b^2+(x-a)^2 by ring]
  exact ⟨rfl,rfl⟩

theorem real_interval(a b l h:ℝ)(B:b≠0):
    (∫x in l..h,atom a b x).re=
      (Real.log (b^2+(h-a)^2)-Real.log (b^2+(l-a)^2))/2:=by
  have E:(∫x in l..h,(atom a b x).re)=(∫x in l..h,atom a b x).re:=
    Complex.reCLM.intervalIntegral_comp_comm ((atom_cont a b B).intervalIntegrable l h)
  rw [←E]
  simp_rw [(atom_parts a b _).1]
  rw [intervalIntegral.integral_comp_sub_right (fun y:ℝ=>y/(b^2+y^2)) a]
  exact integral_id_div_sq_add_sq B

theorem imaginary_interval(a b l h:ℝ)(B:b≠0):
    (∫x in l..h,atom a b x).im=
      Real.arctan ((h-a)/b)-Real.arctan ((l-a)/b):=by
  have E:(∫x in l..h,(atom a b x).im)=(∫x in l..h,atom a b x).im:=
    Complex.imCLM.intervalIntegral_comp_comm ((atom_cont a b B).intervalIntegrable l h)
  rw [←E]
  simp_rw [(atom_parts a b _).2]
  rw [intervalIntegral.integral_comp_sub_right (fun y:ℝ=>b/(b^2+y^2)) a]
  exact integral_div_sq_add_sq

/-- The logarithmic real term vanishes under a common symmetric
cutoff R→∞, even for a pole with nonzero real part a. -/
theorem log_ratio_limit(a b:ℝ)(B:b≠0):
    Tendsto (fun r:ℝ=>(Real.log (b^2+(r-a)^2)-Real.log (b^2+(-r-a)^2))/2)
      atTop (𝓝 0):=by
  have C:ContinuousAt (fun u:ℝ=>(Real.log (b^2*u^2+(1-a*u)^2)-
      Real.log (b^2*u^2+(-1-a*u)^2))/2) 0:=by
    apply ContinuousAt.div_const
    apply ContinuousAt.sub
    · exact (by fun_prop : ContinuousAt (fun u:ℝ=>b^2*u^2+(1-a*u)^2) 0).log
        (by norm_num)
    · exact (by fun_prop : ContinuousAt (fun u:ℝ=>b^2*u^2+(-1-a*u)^2) 0).log
        (by norm_num)
  have H:=C.tendsto.comp tendsto_inv_atTop_zero
  have J:Tendsto (fun r:ℝ=>(Real.log (b^2*r⁻¹^2+(1-a*r⁻¹)^2)-
      Real.log (b^2*r⁻¹^2+(-1-a*r⁻¹)^2))/2) atTop (𝓝 0):=by simpa [Function.comp_def] using H
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r R
  have U:b^2+(r-a)^2=r^2*(b^2*r⁻¹^2+(1-a*r⁻¹)^2):=by field_simp [R.ne'] <;>ring
  have V:b^2+(-r-a)^2=r^2*(b^2*r⁻¹^2+(-1-a*r⁻¹)^2):=by field_simp [R.ne'] <;>ring
  have W:0<b^2*r⁻¹^2+(1-a*r⁻¹)^2:=by positivity
  have Z:0<b^2*r⁻¹^2+(-1-a*r⁻¹)^2:=by positivity
  rw [U,V,Real.log_mul (pow_ne_zero 2 R.ne') W.ne',Real.log_mul (pow_ne_zero 2 R.ne') Z.ne']
  ring

theorem positive_imag_limit(a b:ℝ)(B:0<b):
    Tendsto (fun r:ℝ=>Real.arctan ((r-a)/b)-Real.arctan ((-r-a)/b)) atTop (𝓝 Real.pi):=by
  have T:Tendsto (fun r:ℝ=>(r-a)/b) atTop atTop:=by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_div_const B
  have U:Tendsto (fun r:ℝ=>(-r-a)/b) atTop atBot:=by
    have E:Tendsto (fun r:ℝ=> -r-a) atTop atBot:=by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atTop (-a) tendsto_neg_atTop_atBot
    exact E.atBot_div_const B
  have E:=(tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp T
  have F:=(tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp U
  have W:Real.pi/2- -(Real.pi/2)=Real.pi:=by ring
  simpa only [Function.comp_def,W] using E.sub F

theorem imag_limit(a b:ℝ)(B:b≠0):
    Tendsto (fun r:ℝ=>Real.arctan ((r-a)/b)-Real.arctan ((-r-a)/b)) atTop
      (𝓝 (if 0<b then Real.pi else -Real.pi)):=by
  by_cases H:0<b
  · simpa [H] using positive_imag_limit a b H
  · have K:0< -b:=neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) B)
    have T:=(positive_imag_limit a (-b) K).neg
    simpa [H,div_neg,arctan_neg,neg_sub,sub_eq_add_neg,add_comm] using T

theorem actual_simple_pole_period(a b:ℝ)(B:b≠0):
    Tendsto (fun r:ℝ=>∫x in -r..r,atom a b x) atTop
      (𝓝 ((((if 0<b then Real.pi else -Real.pi):ℝ):ℂ)*I)):=by
  have A:Tendsto (fun r:ℝ=>(∫x in -r..r,atom a b x).re) atTop (𝓝 0):=by
    simpa only [real_interval a b _ _ B] using log_ratio_limit a b B
  have C:Tendsto (fun r:ℝ=>(∫x in -r..r,atom a b x).im) atTop
      (𝓝 (if 0<b then Real.pi else -Real.pi)):=by
    simpa only [imaginary_interval a b _ _ B] using imag_limit a b B
  have D:=(Complex.continuous_ofReal.continuousAt.tendsto.comp A).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp C).mul_const I)
  simpa only [Function.comp_def,Complex.re_add_im,Complex.ofReal_zero,zero_add] using D

#print axioms actual_simple_pole_period

end AdS5CFT4.Perturbative.MirrorPolePeriod
