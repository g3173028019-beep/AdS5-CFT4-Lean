import AdS5CFT4.Localization.CuspLadderGroundQuotient
/-! Actual zero-angle discrete negative spectrum, using the original
Pöschl–Teller well parameter v and its two supersymmetric first-order
factors. A Wave stores true derivatives and genuine square
integrability, not merely a formal polynomial solution. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

def well(v x:ℝ):ℝ:=v*(v+1)/(4*cosh (x/2)^2)

lemma well_cont(v:ℝ):Continuous (well v):=by
  unfold well
  apply continuous_const.div (((continuous_cosh.comp (continuous_id.div_const 2)).pow 2).const_mul 4)
  intro x
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (cosh_pos _).ne')

lemma abs_well_bound(v x:ℝ):|well v x| ≤ |v*(v+1)|/4:=by
  unfold well
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 4*cosh (x/2)^2)]
  have H:1 ≤ cosh (x/2)^2:=by nlinarith [one_le_cosh (x/2)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
  linarith

lemma well_minus(v x:ℝ):q v x^2-q1 v x=v^2/4-well v x:=by
  unfold well q q1
  field_simp [(cosh_pos (x/2)).ne']
  linear_combination -4*v^2*(cosh_sq_sub_sinh_sq (x/2))
lemma well_plus(v x:ℝ):q v x^2+q1 v x=v^2/4-well (v-1) x:=by
  unfold well q q1
  field_simp [(cosh_pos (x/2)).ne']
  linear_combination -4*v^2*(cosh_sq_sub_sinh_sq (x/2))

lemma actual_well_parameter(κ x:ℝ)(K:0 ≤ κ):well (nu κ) x=kernel κ 0 (x,0):=by
  rw [zeroAngle_rung,sub_zero]
  unfold well
  rw [nu_equation κ K]
  ring

structure Wave(v E:ℝ) where
  f:ℝ→ℝ
  f1:ℝ→ℝ
  jet:∀ x,HasDerivAt f (f1 x) x
  eqJet:∀ x,HasDerivAt f1 (-(E+well v x)*f x) x
  mass_L1:Integrable (fun x=>f x^2)
  grad_L1:Integrable (fun x=>f1 x^2)

def Wave.Nonzero{v E:ℝ}(F:Wave v E):Prop:=∃ x,F.f x≠0

lemma wave_cont{v E:ℝ}(F:Wave v E):Continuous F.f:=
  continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)
lemma wave_grad_cont{v E:ℝ}(F:Wave v E):Continuous F.f1:=
  continuous_iff_continuousAt.mpr (fun x=>(F.eqJet x).continuousAt)

lemma wave_mass_pos{v E:ℝ}(F:Wave v E)(N:F.Nonzero):0 < ∫x,F.f x^2:=by
  apply (integral_pos_iff_support_of_nonneg (fun x=>sq_nonneg (F.f x)) F.mass_L1).mpr
  have S:Function.support (fun x=>F.f x^2)=Function.support F.f:=by
    ext x; simp [Function.support]
  rw [S]
  apply (isOpen_ne_fun (wave_cont F) continuous_const).measure_pos (μ:=volume)
  exact N

def groundWave(v:ℝ)(V:0 < v):Wave v (-(v^2/4)) where
  f:=ground v
  f1:=ground1 v
  jet:=ground_deriv v
  eqJet:=fun x=>by
    have H:=ground_second_jet v x
    apply H.congr_deriv
    unfold ground2
    rw [well_minus]
    ring
  mass_L1:=ground_integrable v V
  grad_L1:=ground_grad_integrable v V

lemma groundWave_nonzero(v:ℝ)(V:0 < v):(groundWave v V).Nonzero:=
  ⟨0,(ground_positive v 0).ne'⟩

#print axioms actual_well_parameter
#print axioms groundWave
end AdS5CFT4.Localization.LadderSpectrum
