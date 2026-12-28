import AdS5CFT4.SUSY.MarginalSpinCylinder
import AdS5CFT4.SUSY.MarginalSpinComparison
import AdS5CFT4.SUSY.MarginalSphereMatrix
/-! The actual round double-angular cylinder read. Start with
the physical mixed-scalar DO block convention G∼r^Δ U_ℓ,
so its nonnegative OPE weight C2 includes the chosen spin
tensor normalization. The physical radial Hilbert OPE and
rotation-invariant angular chart are inputs; the exact angular
projection and true cylinder prefactor were derived independently. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real MeasureTheory
open AdS5CFT4.SUSY.MarginalSpectral

def rawZonal(d:Packet)(r:ℝ):ℝ:=
 ∫θ,(physicalDO d r θ).re*(Real.sin θ)^2 ∂angularMeasure
def physicalAngularFamily(d:Packet)(r C2:ℝ):ℝ:=
 ∫_x:Sphere4,(4*π)*r^(-d.external)*rawZonal d r*C2 ∂Ω4
def measuredLevel(d:Packet)(C2:ℝ)(n:ℕ):ℝ:=4*π^4*C2*scalarCoeff d n

lemma projectedDO_raw(d:Packet)(r:ℝ):
 projectedDO d r=(2/π)*rawZonal d r:=by
 unfold projectedDO rawZonal physicalAngularDensity
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards with θ
 ring
theorem actual_double_angular_measure(d:Packet)(r C2:ℝ):
 physicalAngularFamily d r C2=4*π^4*C2*cylinderFamily d r:=by
 unfold physicalAngularFamily cylinderFamily
 rw [integral_const,marginal_area,projectedDO_raw]
 simp only [smul_eq_mul]
 field_simp [Real.pi_ne_zero] <;>ring

theorem actual_measured_family_series(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1)(C2:ℝ):
 physicalAngularFamily d r C2=∑'n:ℕ,measuredLevel d C2 n*r^(spinGap d n):=by
 rw [actual_double_angular_measure,actual_cylinder_scalar_series d hr hr1,←tsum_mul_left]
 unfold measuredLevel spinGap
 apply tsum_congr
 intro n
 ring
lemma measuredLevel_nonneg(d:Packet){C2:ℝ}(H:0≤C2)(n:ℕ):0≤measuredLevel d C2 n:=by
 unfold measuredLevel;positivity [scalarCoeff_nonneg d n]
def measuredMoment(d:Packet)(C2:ℝ)(p n:ℕ):ℝ:=measuredLevel d C2 n/|spinGap d n|^p
theorem actual_measuredMoment_summable(d:Packet)(C2:ℝ)(p:ℕ)(H:1<2*d.external+p-4):
 Summable (measuredMoment d C2 p):=by
 have A:measuredMoment d C2 p=(fun n=>4*π^4*C2*spinMoment d p n):=by
   funext n;unfold measuredMoment measuredLevel spinMoment;ring
 rw [A]
 exact (actual_spinMoment_summable d p H).mul_left _
theorem actual_measured_FH_absolute(d:Packet)(C2:ℝ)(HC:0≤C2)(H:2<d.external):
 Summable (fun n=>‖measuredLevel d C2 n/(-spinGap d n)‖):=by
 have S:=actual_measuredMoment_summable d C2 1 (by norm_num;linarith)
 have A:(fun n=>‖measuredLevel d C2 n/(-spinGap d n)‖)=measuredMoment d C2 1:=by
   funext n
   unfold measuredMoment
   rw [norm_div,Real.norm_of_nonneg (measuredLevel_nonneg d HC n),Real.norm_eq_abs,abs_neg,pow_one]
 rw [A];exact S
theorem actual_measured_QGT(d:Packet)(C2:ℝ)(H:3/2<d.external):
 Summable (fun n=>measuredLevel d C2 n/(spinGap d n)^2):=by
 have S:=actual_measuredMoment_summable d C2 2 (by norm_num;linarith)
 have A:(fun n=>measuredLevel d C2 n/(spinGap d n)^2)=measuredMoment d C2 2:=by
   funext n
   unfold measuredMoment
   rw [sq_abs]
 rw [A];exact S
#print axioms actual_double_angular_measure
#print axioms actual_measured_family_series
#print axioms actual_measured_FH_absolute
#print axioms actual_measured_QGT
end AdS5CFT4.SUSY.MarginalSpin
