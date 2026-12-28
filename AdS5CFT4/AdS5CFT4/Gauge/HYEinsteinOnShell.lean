import AdS5CFT4.Gauge.HYChangingShear
import AdS5CFT4.Gauge.HYEinsteinTransport
import AdS5CFT4.Gauge.HYMetricReadout
import AdS5CFT4.Gauge.HotShearGeometry
/-! # Corrected original TT row, not merely integration of a named source
At the background rest point a transverse off-diagonal shear is the
difference of the two physical orthogonal fibre components (+ and −).
The actual five-dimensional fibre Einstein contraction produces the
linear radial operator. Its contribution from the reconstructed quadrature
cancels the independently calculated stationary/changing nonlinear source.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Set Filter Row
open scoped Topology
def lapse1 (r:ℝ):=r^2-1/r^2
def lapse1D (r:ℝ):=2*r+2/r^3
theorem lapse_derivative {r:ℝ} (h:0<r):HasDerivAt lapse1 (lapse1D r) r:=by
  apply ((hasDerivAt_pow 2 r).sub ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero _ h.ne'))).congr_deriv
  unfold lapse1D;field_simp [h.ne'];ring
theorem wd {r:ℝ}:HasDerivAt w (5*r^4-1) r:=by
  unfold w;apply ((hasDerivAt_id r).mul ((hasDerivAt_pow 4 r).sub_const 1)).congr_deriv;simp only [id_eq];ring
theorem metric_dd (i:Row) {r:ℝ} (h:1<r):HasDerivAt (deriv (metric i)) ((-J i r*w r+primitive i r*(5*r^4-1))/(w r)^2) r:=by
  have hr:0<r:=zero_lt_one.trans h
  have nz:w r≠0:=mul_ne_zero hr.ne' (sub_ne_zero.mpr (one_lt_pow₀ h (n:=4) (by decide)).ne')
  have k:=((primitive_d i hr).neg.div wd nz)
  apply (k.congr_deriv (by simp only [Pi.neg_apply];ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t ht
  have nz:w t≠0:=mul_ne_zero (zero_lt_one.trans ht).ne' (sub_ne_zero.mpr (one_lt_pow₀ ht (n:=4) (by decide)).ne')
  change deriv (metric i) t= -primitive i t/w t
  exact (eq_div_iff nz).mpr (by linear_combination -(radial_flux i ht))
def responseJet (i:Row) (r:ℝ):HotShear.Jet:=⟨r,1,lapse1 r,lapse1D r,0,0,deriv (metric i) r,0,deriv (deriv (metric i)) r⟩
def responseRic (i:Row) (r:ℝ):=r^2/2*(HotShear.fibreRic (responseJet i r) 0-HotShear.fibreRic (responseJet i r) 1)
theorem actual_homogeneous (i:Row) {r:ℝ} (h:1<r):responseRic i r=J i r/(2*r):=by
  have hr:0<r:=zero_lt_one.trans h
  have eqD:HasDerivAt (fun x=>w x*deriv (metric i) x) (-J i r) r:=by
    have a:HasDerivAt (fun x=> -w x*deriv (metric i) x) (J i r) r:=radial_equation i h
    convert a.neg using 1 <;>funext x <;>simp only [Pi.neg_apply] <;>ring
  have e:=((wd).mul (metric_dd i h)).unique eqD
  have pd:(5*r^4-1)*deriv (metric i) r+w r*deriv (deriv (metric i)) r= -J i r:=by
    rw [(metric_dd i h).deriv];simpa using e
  calc
    responseRic i r= -((5*r^4-1)*deriv (metric i) r+w r*deriv (deriv (metric i)) r)/(2*r):=by
      unfold responseRic
      rw [HotShear.fibre_anisotropy _ (by norm_num [responseJet]) hr]
      unfold HotShear.wave responseJet lapse1 lapse1D w;dsimp
      field_simp [hr.ne'] <;>ring
    _= _:=by rw [pd];ring
theorem cancels {r:ℝ} (h:1<r) (z:ℝ):
    EJ.ricXY (EJ.atR r (F r) (D r) 0) z+EJ.probe z (responseRic shear2 r) (responseRic mixed r) (responseRic vortex2 r)=0:=by
  have hr:0<r:=zero_lt_one.trans h
  have sour:=EJ.identification hr z
  rw [actual_homogeneous shear2 h,actual_homogeneous mixed h,actual_homogeneous vortex2 h]
  unfold EJ.probe at *;field_simp [hr.ne'];linear_combination -sour
theorem changing_cancels {r:ℝ} (h:1<r):
    EJ.Changing.ric (EJ.atR r (F r) (D r) 0)+2*responseRic changing r=0:=by
  have hr:0<r:=zero_lt_one.trans h
  have e:=EJ.Changing.actual_changing hr (F r) (D r) 0
  rw [actual_homogeneous changing h];field_simp [hr.ne'];unfold J;linear_combination -e
#print axioms actual_homogeneous
#print axioms cancels
#print axioms changing_cancels
end AdS5CFT4.Gauge.FluidGravity

