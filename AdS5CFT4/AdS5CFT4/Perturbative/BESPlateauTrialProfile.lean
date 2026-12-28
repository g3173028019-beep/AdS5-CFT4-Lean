import AdS5CFT4.Perturbative.BESPlateauCosinePeriod
import AdS5CFT4.Perturbative.BESCuspStrongLower
/-! Actual even spectral plateau on a compact frequency band. The
test profile is a real difference of cosine deficits, not an assumed
delta distribution or a trial solution of the integral equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open AdS5CFT4.Perturbative.BES (cos_deficit)
def plateau(x:ℝ):ℝ:=(cosineDeficit 4 x-cosineDeficit 2 x)/π

theorem plateau_meas:Measurable plateau:=by unfold plateau cosineDeficit;fun_prop
theorem plateau_L1:Integrable plateau positiveVolume:=
 ((cosineDeficit_period (by norm_num:0≤(4:ℝ))).1.sub
 (cosineDeficit_period (by norm_num:0≤(2:ℝ))).1).div_const _
theorem deficit_bound(a x:ℝ):|cosineDeficit a x|≤a^2/2:=by
  by_cases X:x=0
  · simp [X,cosineDeficit]
    positivity
  have E:=cos_deficit (a*x/2) 0
  rw [cos_zero,mul_one,show 2*(a*x/2)=a*x by ring] at E
  unfold cosineDeficit
  rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_sub_comm]
  apply (div_le_iff₀ (sq_pos_of_ne_zero X)).mpr
  linarith only [E]
theorem plateau_bound(x:ℝ):|plateau x|≤10/π:=by
  unfold plateau;rw [abs_div,abs_of_pos pi_pos]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  exact (abs_sub _ _).trans (by nlinarith [deficit_bound 4 x,deficit_bound 2 x])
theorem plateau_sq_L1:Integrable (fun x=>plateau x^2) positiveVolume:=by
  apply (plateau_L1.norm.const_mul (10/π)).mono' (plateau_meas.pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,←sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (plateau_bound x) (abs_nonneg _)

theorem plateau_cos_identity(c x:ℝ):plateau x*cos (c*x)=
    (cosineDeficit (4+c) x+cosineDeficit (4-c) x-
      cosineDeficit (2+c) x-cosineDeficit (2-c) x)/(2*π):=by
  unfold plateau cosineDeficit
  rw [show (4+c)*x=4*x+c*x by ring,show (4-c)*x=4*x-c*x by ring,
    show (2+c)*x=2*x+c*x by ring,show (2-c)*x=2*x-c*x by ring,
    cos_add,cos_sub,cos_add,cos_sub]
  ring

theorem plateau_cos_band {c:ℝ}(C:|c|≤2):
    (∫x,plateau x*cos (c*x) ∂positiveVolume)=1:=by
  have B:=abs_le.mp C
  have A4:=cosineDeficit_period (show 0≤4+c by linarith)
  have M4:=cosineDeficit_period (show 0≤4-c by linarith)
  have A2:=cosineDeficit_period (show 0≤2+c by linarith)
  have M2:=cosineDeficit_period (show 0≤2-c by linarith)
  simp_rw [plateau_cos_identity]
  have I1:Integrable (fun x=>cosineDeficit (4+c) x+cosineDeficit (4-c) x) positiveVolume:=A4.1.add M4.1
  have I2:Integrable (fun x=>cosineDeficit (4+c) x+cosineDeficit (4-c) x-cosineDeficit (2+c) x) positiveVolume:=I1.sub A2.1
  rw [integral_div,integral_sub I2 M2.1,
    integral_sub I1 A2.1,integral_add A4.1 M4.1,
    A4.2,M4.2,A2.2,M2.2]
  field_simp [pi_ne_zero];ring

theorem plateau_tail_bound {x:ℝ}(X:0 < x):|plateau x|≤2/(π*x^2):=by
  have E:plateau x=(cos (2*x)-cos (4*x))/(π*x^2):=by unfold plateau cosineDeficit;ring
  rw [E,abs_div,abs_of_pos (show 0<π*x^2 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (2*x),abs_cos_le_one (4*x)])
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.plateau_cos_band
#print axioms AdS5CFT4.Perturbative.BES.Cusp.plateau_sq_L1
