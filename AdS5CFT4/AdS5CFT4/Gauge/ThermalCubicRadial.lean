import AdS5CFT4.Gauge.ThermalCubicIntegral
import AdS5CFT4.Gauge.ThermalCubicPotential
/-! Measured neutral Euclidean black-D3 cubic contact density in
the actual scaled compact radius. Units L=1. The source amplitude
multiplies z²(−log z), z=1/r, not the normalizable finite part. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Set Filter MeasureTheory Matrix
open scoped Interval Topology
open AdS5CFT4.Gauge.MassThermal
def radius(h x:ℝ):ℝ:=h*x^(-(1/4):ℝ)
def radiusD(h x:ℝ):ℝ:= -(h/4)*x^(-(5/4):ℝ)
def uvZ(h x:ℝ):ℝ:=x^(1/4:ℝ)/h
def lapse(h r:ℝ):ℝ:=r^2-h^4/r^2
def euclideanMetric(h r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![lapse h r,r^2,r^2,r^2,1/lapse h r]
def unitField(h x:ℝ):ℝ:=π/(4*h^2)*profile (1/2) x
def rawContact(h x:ℝ):ℝ:=sqrt (euclideanMetric h (radius h x)).det*(-radiusD h x)*(unitField h x)^3
theorem exterior_radius{h x:ℝ}(hh:0<h)(hx:x∈Ioo (0:ℝ) 1):h<radius h x:=by
  have X:1<x^(-(1/4):ℝ):=by simpa using rpow_lt_rpow_of_exponent_gt hx.1 hx.2 (show (-(1/4):ℝ)<0 by norm_num)
  unfold radius
  nlinarith [mul_lt_mul_of_pos_left X hh]
theorem radius_jet{h x:ℝ}(hx:0<x):HasDerivAt (radius h) (radiusD h x) x:=by
  have D:= (hasDerivAt_rpow_const (p:=(-(1/4):ℝ)) (Or.inl hx.ne')).const_mul h
  change HasDerivAt (radius h) _ x at D
  apply D.congr_deriv
  norm_num [radiusD] <;>ring
theorem true_compact_radius{h x:ℝ}(hh:0<h)(hx:0<x):
    X h (radius h x)=x ∧ uvZ h x=1/radius h x:=by
  have P:x^(-(1/4):ℝ)≠0:=(rpow_pos_of_pos hx _).ne'
  unfold X radius uvZ
  constructor
  · have E:h/(h*x^(-(1/4):ℝ))=(x^(-(1/4):ℝ))⁻¹:=by field_simp [hh.ne',P]
    rw [E]
    rw [←rpow_neg hx.le,neg_neg,←rpow_natCast,←rpow_mul hx.le]
    norm_num
  · rw [rpow_neg hx.le]
    field_simp [hh.ne',show x^(1/4:ℝ)≠0 by positivity]
theorem actual_volume_measure{h r:ℝ}(hh:0<h)(hr:h<r):
    sqrt (euclideanMetric h r).det=r^3:=by
  have rp:0<r:=hh.trans hr
  have H:h^4<r^4:=pow_lt_pow_left₀ hr hh.le (by decide:4≠0)
  have F:lapse h r≠0:=by
    have E:0<lapse h r:=by
      unfold lapse
      apply sub_pos.mpr
      apply (div_lt_iff₀ (sq_pos_of_pos rp)).2
      nlinarith
    exact E.ne'
  unfold euclideanMetric
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have T:lapse h r*(r^2*(r^2*(r^2*(lapse h r)⁻¹)))=(r^3)^2:=by field_simp [F] <;>ring
  rw [T,sqrt_sq (pow_nonneg rp.le _)]
theorem actual_cubic_density{h x:ℝ}(hh:0<h)(hx:x∈Ioo (0:ℝ) 1):
    rawContact h x=π^3/(256*h^2)*contactKernel x:=by
  have R:=exterior_radius hh hx
  unfold rawContact
  rw [actual_volume_measure hh R]
  unfold radius radiusD unitField profile contactKernel g
  have P:(x^(-(1/4):ℝ))^3=x^(-(3/4):ℝ):=by
    rw [←rpow_natCast,←rpow_mul hx.1.le];norm_num
  have Q:(x^(1/2:ℝ))^3=x^(3/2:ℝ):=by
    rw [←rpow_natCast,←rpow_mul hx.1.le];norm_num
  simp only [mul_pow]
  rw [P,Q]
  have E:x^(-(3/4):ℝ)*x^(-(5/4):ℝ)*x^(3/2:ℝ)=x^(-(1/2):ℝ):=by
    rw [←rpow_add hx.1,←rpow_add hx.1]
    norm_num
  calc
    _= (h^3*(h/4)*(π/(4*h^2))^3)*(x^(-(3/4):ℝ)*x^(-(5/4):ℝ)*x^(3/2:ℝ))*gauss (1/2) (1-x)^3:=by ring
    _=_:=by rw [E];field_simp [hh.ne'] <;>ring

theorem physical_contact_integrable {h:ℝ}(hh:0<h):IntervalIntegrable (rawContact h) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
  have I:IntegrableOn (fun x=>π^3/(256*h^2)*contactKernel x) (Ioo (0:ℝ) 1):=
    (contact_integrable.1.mono_set Ioo_subset_Ioc_self).const_mul _
  apply I.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (actual_cubic_density hh hx).symm

theorem actual_contact_integral {h:ℝ}(hh:0<h):
    (∫x in (0:ℝ)..1,rawContact h x)=π^3/(256*h^2)*contactNumber:=by
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (g:=fun x=>π^3/(256*h^2)*contactKernel x) (fun x hx=>actual_cubic_density hh hx),
    intervalIntegral.integral_const_mul]
  rfl
#print axioms true_compact_radius
#print axioms actual_volume_measure
#print axioms actual_cubic_density
#print axioms actual_contact_integral
end AdS5CFT4.Gauge.ThermalCubic
