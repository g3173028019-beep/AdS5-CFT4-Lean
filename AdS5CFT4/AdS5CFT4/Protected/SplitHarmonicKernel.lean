import AdS5CFT4.Protected.CommonKernelMass
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Actual AdS₅ scalar principal-series split product at a selected
collinear pair of upper-half-space bulk points: X=(exp u,0),
Y=(1,0). Exponents 2±iν, literal boundary complex powers.
Lebesgue norm and coincidence normalization are independent
of a putative harmonic eigenfunction or Plancherel measure. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex MeasureTheory Set
open AdS5CFT4.Protected.Witten (E kernelShape kernelMass kernelShape_integrable mass_four)
abbrev E4:=E 4

def plus(ν:ℝ):ℂ:=2+Complex.I*(ν:ℂ)
def minus(ν:ℝ):ℂ:=2-Complex.I*(ν:ℂ)
def rawKernel(a:ℂ)(z r:ℝ):ℂ:=Complex.exp (a*(Real.log (z/(z^2+r^2)):ℂ))
lemma base_pos(z r:ℝ)(hz:0<z):0<z/(z^2+r^2):=by positivity
lemma actual_principal_power(a:ℂ)(z r:ℝ)(hz:0<z):
    rawKernel a z r=((z/(z^2+r^2):ℝ):ℂ)^a:=by
  have H:=base_pos z r hz
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast H.ne'),rawKernel,
      ←Complex.ofReal_log H.le,mul_comm]
lemma plus_re(ν:ℝ):(plus ν).re=2:=by simp [plus,Complex.mul_re]
lemma minus_re(ν:ℝ):(minus ν).re=2:=by simp [minus,Complex.mul_re]
lemma plus_minus(ν:ℝ):plus ν+minus ν=4:=by unfold plus minus;ring
lemma norm_raw(a:ℂ)(z r:ℝ)(hz:0<z)(ha:a.re=2):
    ‖rawKernel a z r‖=(z/(z^2+r^2))^2:=by
  rw [rawKernel,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,ha,show 2*Real.log (z/(z^2+r^2))=Real.log (z/(z^2+r^2))+Real.log (z/(z^2+r^2)) by ring,
    Real.exp_add,Real.exp_log (base_pos z r hz),pow_two]
  ring
def splitRad(ν z r:ℝ):ℂ:=rawKernel (plus ν) z r*rawKernel (minus ν) 1 r
def splitBoundary(ν z:ℝ):ℂ:=∫x:E4,splitRad ν z ‖x‖
lemma radix_bound(z r:ℝ)(hz:0<z):
    z/(z^2+r^2)≤(z/min 1 (z^2))/(1+r^2):=by
  have A:0<min (1:ℝ) (z^2):=lt_min (by norm_num) (by positivity)
  have D:0<z^2+r^2:=by positivity
  have E:0<1+r^2:=by positivity
  have J:min 1 (z^2)*(1+r^2)≤z^2+r^2:=by
    nlinarith [min_le_left (1:ℝ) (z^2),min_le_right (1:ℝ) (z^2),
      mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (z^2)) (sq_nonneg r)]
  -- direct denominator comparison keeps z positive
  calc z/(z^2+r^2)≤z/(min 1 (z^2)*(1+r^2)):=
      div_le_div_of_nonneg_left hz.le (mul_pos A E) J
       _=_:=by field_simp [A.ne',E.ne'] <;> ring
lemma split_bound(ν z r:ℝ)(hz:0<z):
    ‖splitRad ν z r‖≤(z/min 1 (z^2))^2*(1+r^2)^(-4:ℝ):=by
  rw [splitRad,norm_mul,norm_raw _ _ _ hz (plus_re ν),norm_raw _ _ _ zero_lt_one (minus_re ν)]
  calc _≤((z/min 1 (z^2))/(1+r^2))^2*(1/(1^2+r^2))^2:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (base_pos z r hz).le (radix_bound z r hz) 2) (by positivity)
       _=_:=by rw [Real.rpow_neg (by positivity),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast];norm_num;field_simp [show 0<1+r^2 by positivity,show 0<min 1 (z^2) by positivity] <;> ring
lemma split_L1(ν z:ℝ)(hz:0<z):
    Integrable (fun x:E4=>splitRad ν z ‖x‖):=by
  apply ((kernelShape_integrable 4 (d:=4) (by norm_num)).const_mul ((z/min 1 (z^2))^2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold splitRad rawKernel
    fun_prop
  · exact Filter.Eventually.of_forall fun x=>split_bound ν z ‖x‖ hz
lemma coincidence_rad(ν r:ℝ):splitRad ν 1 r=((1+r^2)^(-4:ℝ):ℝ):=by
  rw [splitRad,rawKernel,rawKernel,←Complex.exp_add,←add_mul,plus_minus]
  have H:Real.exp (4*Real.log (1/(1^2+r^2)))=(1+r^2)^(-4:ℝ):=by
    rw [Real.rpow_def_of_pos (by positivity:0<1+r^2),one_pow,Real.log_div zero_lt_one.ne' (by positivity),Real.log_one]
    congr 1;ring
  exact_mod_cast H
theorem coincidence_mass(ν:ℝ):splitBoundary ν 1=(π:ℂ)^2/6:=by
  unfold splitBoundary
  simp_rw [coincidence_rad]
  rw [integral_complex_ofReal]
  change (kernelMass 4 4:ℂ)=(π:ℂ)^2/6
  rw [mass_four (by norm_num:2<(4:ℝ))]
  norm_num
lemma radial_ball_volume:(volume:Measure E4).real (Metric.ball 0 1)=π^2/2:=by
  rw [Measure.real,EuclideanSpace.volume_ball]
  norm_num [Real.Gamma_nat_eq_factorial,show √π^4=π^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt Real.pi_pos.le]]
  positivity
lemma actual_radial_conv(ν z:ℝ):
    splitBoundary ν z=2*(π:ℂ)^2*(∫r:ℝ in Ioi 0,(r^3:ℝ)*splitRad ν z r):=by
  unfold splitBoundary
  rw [integral_fun_norm_addHaar (volume:Measure E4)]
  simp [E4,E,radial_ball_volume,nsmul_eq_mul,Complex.real_smul]
  ring
#print axioms actual_principal_power
#print axioms split_L1
#print axioms coincidence_mass
#print axioms actual_radial_conv
end AdS5CFT4.Protected.SplitH
