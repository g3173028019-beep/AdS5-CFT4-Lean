import AdS5CFT4.Perturbative.GKPScalarCouplingMomentum
import AdS5CFT4.Perturbative.GKPScalarCouplingEnergy
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Actual finite real rapidity chord responses, even at coincident
rapidities. The fundamental theorem of calculus directly measures
the original sine/cosine difference, so the inverse physical-momentum
branch may be tracked without dividing by a vanishing rapidity gap. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def chordCos(u v t:ℝ):ℝ:=∫r in (0:ℝ)..1,cos ((u+r*(v-u))*t)
def chordSin(u v t:ℝ):ℝ:=∫r in (0:ℝ)..1,sin ((u+r*(v-u))*t)

theorem chordCos_bound(u v t:ℝ):|chordCos u v t|≤1:=by
  unfold chordCos
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=1)
    (f:=fun r:ℝ=>cos ((u+r*(v-u))*t)) (fun r _=>by simpa [Real.norm_eq_abs] using abs_cos_le_one ((u+r*(v-u))*t))
  simpa [Real.norm_eq_abs] using J

theorem chordSin_bound(u v t:ℝ):|chordSin u v t|≤1:=by
  unfold chordSin
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=1)
    (f:=fun r:ℝ=>sin ((u+r*(v-u))*t)) (fun r _=>by simpa [Real.norm_eq_abs] using abs_sin_le_one ((u+r*(v-u))*t))
  simpa [Real.norm_eq_abs] using J

theorem chordCos_cont_v(u t:ℝ):Continuous (fun v=>chordCos u v t):=by
  unfold chordCos
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p:ℝ×ℝ=>cos ((u+p.2*(p.1-u))*t)) by fun_prop) _ _

theorem chordSin_cont_v(u t:ℝ):Continuous (fun v=>chordSin u v t):=by
  unfold chordSin
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p:ℝ×ℝ=>sin ((u+p.2*(p.1-u))*t)) by fun_prop) _ _

theorem chordCos_cont_t(u v:ℝ):Continuous (chordCos u v):=by
  unfold chordCos
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p:ℝ×ℝ=>cos ((u+p.2*(v-u))*p.1)) by fun_prop) _ _

theorem chordSin_cont_t(u v:ℝ):Continuous (chordSin u v):=by
  unfold chordSin
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p:ℝ×ℝ=>sin ((u+p.2*(v-u))*p.1)) by fun_prop) _ _

theorem chordCos_diag(u t:ℝ):chordCos u u t=cos (u*t):=by unfold chordCos;simp
theorem chordSin_diag(u t:ℝ):chordSin u u t=sin (u*t):=by unfold chordSin;simp

theorem actual_sine_chord(u v t:ℝ):sin (v*t)-sin (u*t)=(v-u)*t*chordCos u v t:=by
  have J(r:ℝ):HasDerivAt (fun s=>sin ((u+s*(v-u))*t)) ((v-u)*t*cos ((u+r*(v-u))*t)) r:=by
    have D:=((((hasDerivAt_id' r).mul_const (v-u)).const_add u).mul_const t).sin
    convert D using 1 <;>ring
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun r _=>J r)
    ((show Continuous (fun r:ℝ=>(v-u)*t*cos ((u+r*(v-u))*t)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at T
  simpa [chordCos] using T.symm

theorem actual_cosine_chord(u v t:ℝ):cos (u*t)-cos (v*t)=(v-u)*t*chordSin u v t:=by
  have J(r:ℝ):HasDerivAt (fun s=>cos ((u+s*(v-u))*t)) (-(v-u)*t*sin ((u+r*(v-u))*t)) r:=by
    have D:=((((hasDerivAt_id' r).mul_const (v-u)).const_add u).mul_const t).cos
    convert D using 1 <;>ring
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun r _=>J r)
    ((show Continuous (fun r:ℝ=>-(v-u)*t*sin ((u+r*(v-u))*t)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at T
  simp only [one_mul,zero_mul,add_zero,add_sub_cancel] at T
  unfold chordSin
  linarith only [T]

def pChord(g u v:ℝ):ℝ:=2-8*g^2*(∫t in Ioi (0:ℝ),physicalQuotient g t*holeWeight t*chordCos u v t)
def eChord(g u v:ℝ):ℝ:=8*g^2*(∫t in Ioi (0:ℝ),physicalQuotient g (-t)*holeWeight t*chordSin u v t)

theorem pChord_L1(g u v:ℝ):IntegrableOn (fun t=>physicalQuotient g t*holeWeight t*chordCos u v t) (Ioi 0):=by
  apply (holeWeight_L1.const_mul ‖physicalQuotient g‖).mono'
  · exact (((physicalQuotient g).continuous.measurable.mul (show Measurable holeWeight by unfold holeWeight;fun_prop)).mul
      (chordCos_cont_t u v).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have E:|physicalQuotient g t|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm t
    exact (mul_le_mul (mul_le_mul_of_nonneg_right E (holeWeight_nonneg T)) (chordCos_bound _ _ _)
      (abs_nonneg _) (by positivity [holeWeight_nonneg T])).trans_eq (by ring)

theorem eChord_L1(g u v:ℝ):IntegrableOn (fun t=>physicalQuotient g (-t)*holeWeight t*chordSin u v t) (Ioi 0):=by
  apply (holeWeight_L1.const_mul ‖physicalQuotient g‖).mono'
  · exact ((((physicalQuotient g).continuous.measurable.comp measurable_neg).mul (show Measurable holeWeight by unfold holeWeight;fun_prop)).mul
      (chordSin_cont_t u v).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have E:|physicalQuotient g (-t)|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm (-t)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right E (holeWeight_nonneg T)) (chordSin_bound _ _ _)
      (abs_nonneg _) (by positivity [holeWeight_nonneg T])).trans_eq (by ring)

theorem actual_pChord(g u v:ℝ):holeMomentum g v-holeMomentum g u=(v-u)*pChord g u v:=by
  have E:(∫t in Ioi (0:ℝ),holePcorrection g v t)-(∫t in Ioi (0:ℝ),holePcorrection g u t)=
      (v-u)*(∫t in Ioi (0:ℝ),physicalQuotient g t*holeWeight t*chordCos u v t):=by
    rw [←integral_sub (holeP_L1 g v) (holeP_L1 g u),←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    change 0<t at T
    unfold holePcorrection
    change physicalQuotient g t*holeWeight t*(sin (v*t)/t)-physicalQuotient g t*holeWeight t*(sin (u*t)/t)=
      (v-u)*(physicalQuotient g t*holeWeight t*chordCos u v t)
    rw [show physicalQuotient g t*holeWeight t*(sin (v*t)/t)-physicalQuotient g t*holeWeight t*(sin (u*t)/t)=
      physicalQuotient g t*holeWeight t*((sin (v*t)-sin (u*t))/t) by ring,actual_sine_chord]
    field_simp [T.ne'] <;>ring
  unfold holeMomentum pChord
  linear_combination -8*g^2*E

theorem actual_eChord(g u v:ℝ):scalarHoleEnergy g v-scalarHoleEnergy g u=(v-u)*eChord g u v:=by
  have E:(∫t in Ioi (0:ℝ),holeAbsoluteMode g v t)-(∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)=
      (v-u)*(∫t in Ioi (0:ℝ),physicalQuotient g (-t)*holeWeight t*chordSin u v t):=by
    rw [←integral_sub (actual_absolute_energy_L1 g v) (actual_absolute_energy_L1 g u),←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    change 0<t at T
    unfold holeAbsoluteMode
    change physicalQuotient g (-t)*holeWeight t*((bessel0 (g*t)*exp (-t/2)-cos (v*t))/t)-
      physicalQuotient g (-t)*holeWeight t*((bessel0 (g*t)*exp (-t/2)-cos (u*t))/t)=
      (v-u)*(physicalQuotient g (-t)*holeWeight t*chordSin u v t)
    rw [show physicalQuotient g (-t)*holeWeight t*((bessel0 (g*t)*exp (-t/2)-cos (v*t))/t)-
      physicalQuotient g (-t)*holeWeight t*((bessel0 (g*t)*exp (-t/2)-cos (u*t))/t)=
      physicalQuotient g (-t)*holeWeight t*((cos (u*t)-cos (v*t))/t) by ring,actual_cosine_chord]
    field_simp [T.ne'] <;>ring
  unfold scalarHoleEnergy eChord
  linear_combination 8*g^2*E

#print axioms actual_pChord
#print axioms actual_eChord
end AdS5CFT4.Perturbative.BES.Cusp
