import AdS5CFT4.Localization.WilsonFiniteLengthEnergy
/-! Actual angular boundary-layer rescaling of the finite
turning-point source (135,140), via a bijective arctangent chart,
with the exact Jacobian and no infinite-cutoff approximation. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength

def angleT(e a:ℝ):ℝ:=(2*a-1)/(1+e*(a-1))
def aChart(e w:ℝ):ℝ:=Real.arctan (Real.sqrt e*w)
def aJac(e w:ℝ):ℝ:=Real.sqrt e/(1+e*w^2)
def angleRow(e a w:ℝ):ℝ:=Real.sqrt (1+e*w^2)/((a+w^2)*Real.sqrt (angleT e a+w^2))

lemma angleT_ge{e a:ℝ}(V:Valid e a):1≤angleT e a:=by
  have D:0<1+e*(a-1):=by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]
  unfold angleT
  apply (le_div_iff₀ D).2
  have H:=mul_nonneg (sub_nonneg.mpr (e_lt V).le) (sub_nonneg.mpr V.1)
  nlinarith [V.1]

lemma angleTD{e a:ℝ}(V:Valid e a):compD e a=e*angleT e a:=by unfold compD angleT;ring

lemma aChart_deriv{e a:ℝ}(V:Valid e a)(w:ℝ):
    HasDerivAt (aChart e) (aJac e w) w:=by
  have H:HasDerivAt (fun u:ℝ=>Real.sqrt e*u) (Real.sqrt e) w:=by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul (Real.sqrt e)
  have J:=H.arctan
  change HasDerivAt (aChart e) (1/(1+(Real.sqrt e*w)^2)*Real.sqrt e) w at J
  have F:1/(1+(Real.sqrt e*w)^2)*Real.sqrt e=aJac e w:=by
    unfold aJac
    rw [mul_pow,Real.sq_sqrt (e_pos V).le]
    ring
  rwa [F] at J

lemma aChart_inj{e a:ℝ}(V:Valid e a):InjOn (aChart e) (Ioi 0):=by
  intro u _ w _ H
  unfold aChart at H
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (e_pos V)).ne' (Real.arctan_injective H)

lemma aChart_image{e a:ℝ}(V:Valid e a):aChart e '' Ioi 0=Ioo 0 (π/2):=by
  ext t
  constructor
  · rintro ⟨w,W,rfl⟩
    unfold aChart
    exact ⟨Real.arctan_pos.2 (mul_pos (Real.sqrt_pos.2 (e_pos V)) W),Real.arctan_lt_pi_div_two _⟩
  · intro T
    have P:0<Real.sqrt e:=Real.sqrt_pos.2 (e_pos V)
    refine ⟨Real.tan t/Real.sqrt e,div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two T.1 T.2) P,?_⟩
    unfold aChart
    rw [show Real.sqrt e*(Real.tan t/Real.sqrt e)=Real.tan t by field_simp [P.ne']]
    exact Real.arctan_tan (by linarith [T.1,Real.pi_pos]) T.2

lemma chart_trig{e a:ℝ}(V:Valid e a)(w:ℝ):
    Real.sin (aChart e w)^2=e*w^2/(1+e*w^2) ∧
    Real.cos (aChart e w)^2=1/(1+e*w^2):=by
  have H:0<1+e*w^2:=by positivity [e_pos V]
  unfold aChart
  rw [Real.sin_arctan,Real.cos_arctan,div_pow,div_pow,mul_pow,Real.sq_sqrt (e_pos V).le,
    Real.sq_sqrt H.le]
  norm_num

lemma chart_rho{e a:ℝ}(V:Valid e a)(w:ℝ):
    rho e a (aChart e w)^2=e*(a+w^2)/(1+e*w^2):=by
  rw [rho_sq V,(chart_trig V w).1]
  unfold S
  field_simp [show 1+e*w^2≠0 by positivity [e_pos V]]
  ring

lemma chart_q{e a:ℝ}(V:Valid e a)(w:ℝ):
    Real.sqrt (q (compD e a) (aChart e w))=Real.sqrt e*Real.sqrt (angleT e a+w^2)/Real.sqrt (1+e*w^2):=by
  have H:0<1+e*w^2:=by positivity [e_pos V]
  have U:0<angleT e a+w^2:=by nlinarith [angleT_ge V,sq_nonneg w]
  have J:q (compD e a) (aChart e w)=e*(angleT e a+w^2)/(1+e*w^2):=by
    unfold q
    rw [(chart_trig V w).1,(chart_trig V w).2,angleTD V]
    ring
  rw [J,Real.sqrt_div (mul_nonneg (e_pos V).le U.le),Real.sqrt_mul (e_pos V).le]

lemma angle_pull{e a:ℝ}(V:Valid e a)(w:ℝ):
    aJac e w*tC e a (aChart e w)=Real.sqrt (a*(a-1))/P e a*angleRow e a w:=by
  have R:0<1+e*w^2:=by positivity [e_pos V]
  have B:0<a+w^2:=by positivity [a_pos V]
  have C:0<angleT e a+w^2:=by nlinarith [angleT_ge V,sq_nonneg w]
  unfold aJac tC angleRow
  rw [chart_rho V,chart_q V]
  field_simp [R.ne',B.ne',(Real.sqrt_pos.2 R).ne',(Real.sqrt_pos.2 C).ne',(Real.sqrt_pos.2 (e_pos V)).ne',
    (e_pos V).ne',(P_pos V).ne'] <;> ring

theorem theta_scale{e a:ℝ}(V:Valid e a):
    tHalf e a=Real.sqrt (a*(a-1))/P e a*∫w in Ioi (0:ℝ),angleRow e a w:=by
  have H(w:ℝ)(W:w∈Ioi (0:ℝ)):= (aChart_deriv V w).hasDerivWithinAt (s:=Ioi (0:ℝ))
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi H (aChart_inj V) (tC e a)
  rw [aChart_image V] at J
  rw [(theta_actual V).2,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2),
    integral_Ioc_eq_integral_Ioo,J,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  have D:0<aJac e w:=by unfold aJac;positivity [e_pos V]
  simp only [smul_eq_mul,abs_of_pos D,angle_pull V w]

#print axioms theta_scale
end AdS5CFT4.Localization.WilsonFiniteLength
