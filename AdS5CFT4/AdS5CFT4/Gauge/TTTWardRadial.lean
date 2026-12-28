import AdS5CFT4.Gauge.TTTWardFourier
import AdS5CFT4.Protected.BoundaryTTBulk
/-! Independent actual K₂ transverse tensor profiles on the
Euclidean AdS5 FG radial geometry. The real Fourier coefficient
from the original EH+GH self-cubic has exact radial Wronskian
reduction, with no radial derivative of the pure diffeomorphism.
No complete transverse TTT structure assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.ShearSpectral AdS5CFT4.Protected.BoundaryTT
open AdS4CFT3.DistantDiskFLM.DiracBessel
open Real Filter Set MeasureTheory
open scoped Topology Interval

def profile(p z:ℝ):ℝ:=U (p*z)
def slope(p z:ℝ):ℝ:=p*V (p*z)
theorem profile_jet {p z:ℝ}(hp:0<p)(hz:0<z):HasDerivAt (profile p) (slope p z) z:=by
  have J:HasDerivAt (fun z=>p*z) p z:=by simpa using (hasDerivAt_id' z).const_mul p
  exact ((vacuum_wave (mul_pos hp hz)).1.comp z J).congr_deriv (by unfold slope;ring)
theorem slope_jet {p z:ℝ}(hp:0<p)(hz:0<z):
    HasDerivAt (slope p) (p^2*profile p z+3*slope p z/z) z:=by
  have J:HasDerivAt (fun z=>p*z) p z:=by simpa using (hasDerivAt_id' z).const_mul p
  apply (((vacuum_wave (mul_pos hp hz)).2.comp z J).const_mul p).congr_deriv
  unfold profile slope
  field_simp [hp.ne',hz.ne']
  <;>ring
theorem profile_pos {p z:ℝ}(hp:0<p)(hz:0<z):0<profile p z:=by
  unfold profile U
  exact div_pos (mul_pos (sq_pos_of_pos (mul_pos hp hz)) (bessel_positive (mul_pos hp hz) 2)) (by norm_num)

def W(p q z:ℝ):ℝ:=(slope p z*profile q z-profile p z*slope q z)/z^3
theorem actual_Wronskian {p q z:ℝ}(hp:0<p)(hq:0<q)(hz:0<z):
    HasDerivAt (W p q) ((p^2-q^2)*profile p z*profile q z/z^3) z:=by
  have A:=((slope_jet hp hz).fun_mul (profile_jet hq hz)).fun_sub
      ((profile_jet hp hz).fun_mul (slope_jet hq hz))
  apply (A.div (hasDerivAt_pow 3 z) (pow_ne_zero _ hz.ne')).congr_deriv
  field_simp [hz.ne']
  <;>ring

def bulkVertex(L G p q z:ℝ):ℝ:=κ L G*p*q*(p^2-q^2)*profile p z*profile q z/z^3
theorem original_Euclidean_vertex(L G p q z:ℝ)(x:AdS5CFT4.Gauge.RCurrentJJJ.Vec):
    -(κ L G/z^3:ℂ)*phasedCubic p q (profile p z) (profile q z) x=(bulkVertex L G p q z:ℂ):=by
  rw [actual_phased_cubic]
  unfold bulkVertex
  push_cast
  ring

theorem Wronskian_integral {p q ε R:ℝ}(hp:0<p)(hq:0<q)(he:0<ε)(hR:ε≤R)(L G:ℝ):
    (∫z in ε..R,bulkVertex L G p q z)=κ L G*p*q*(W p q R-W p q ε):=by
  have P:∀z∈uIcc ε R,0<z:=by
    intro z hz
    rw [uIcc_of_le hR] at hz
    exact he.trans_le hz.1
  have C (p:ℝ) (hp:0<p):ContinuousOn (profile p) (Ioi (0:ℝ)):=fun z hz=>
    (profile_jet hp hz).continuousAt.continuousWithinAt
  have I:ContinuousOn (fun z=>(p^2-q^2)*profile p z*profile q z/z^3) (Ioi (0:ℝ)):=
    (((C p hp).const_mul (p^2-q^2)).mul (C q hq)).div (continuous_id.pow 3).continuousOn
      (fun z hz=>pow_ne_zero _ (show 0<z from hz).ne')
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz=>actual_Wronskian hp hq (P z hz)) (I.mono (fun z hz=>P z hz)).intervalIntegrable
  have F:(∫z in ε..R,bulkVertex L G p q z)=
      ∫z in ε..R,(κ L G*p*q)*((p^2-q^2)*profile p z*profile q z/z^3):=by
    apply intervalIntegral.integral_congr
    intro z _
    unfold bulkVertex
    ring
  rw [F,intervalIntegral.integral_const_mul,H]

theorem arg_IR {p:ℝ}(hp:0<p):Tendsto (fun z:ℝ=>p*z) atTop atTop:=by
  exact (tendsto_id.const_mul_atTop hp)
theorem profile_IR {p:ℝ}(hp:0<p):Tendsto (profile p) atTop (𝓝 0):=vacuum_IR_U.comp (arg_IR hp)
theorem slope_over_z3 {p z:ℝ}(hp:0<p)(hz:0<z):
    slope p z/z^3=p^4*vacuumFlux (p*z):=by
  unfold slope vacuumFlux w0
  field_simp [hp.ne',hz.ne']
  <;>ring
theorem slope_over_z3_IR {p:ℝ}(hp:0<p):Tendsto (fun z=>slope p z/z^3) atTop (𝓝 0):=by
  have J:=(vacuum_IR_flux.comp (arg_IR hp)).const_mul (p^4)
  rw [mul_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact (slope_over_z3 hp hz).symm
theorem Wronskian_IR {p q:ℝ}(hp:0<p)(hq:0<q):Tendsto (W p q) atTop (𝓝 0):=by
  have J:=((slope_over_z3_IR hp).mul (profile_IR hq)).sub ((profile_IR hp).mul (slope_over_z3_IR hq))
  norm_num at J
  apply J.congr'
  exact Eventually.of_forall fun z=>by unfold W;ring

def bareWard(L G p q ε:ℝ):ℝ:= -κ L G*p*q*W p q ε
theorem actual_Ward_IR_removed {p q ε:ℝ}(hp:0<p)(hq:0<q)(he:0<ε)(L G:ℝ):
    Tendsto (fun R=>∫z in ε..R,bulkVertex L G p q z) atTop (𝓝 (bareWard L G p q ε)):=by
  have J:=((Wronskian_IR hp hq).sub_const (W p q ε)).const_mul (κ L G*p*q)
  have H:Tendsto (fun R=>κ L G*p*q*(W p q R-W p q ε)) atTop (𝓝 (bareWard L G p q ε)):=by
    convert J using 1
    unfold bareWard
    ring
  apply H.congr'
  filter_upwards [eventually_ge_atTop ε] with R hR
  exact (Wronskian_integral hp hq he hR L G).symm

def cutoffResponse(L G p ε:ℝ):ℝ:= -κ L G*slope p ε/(ε^3*profile p ε)
theorem actual_cutoff_Ward {p q ε:ℝ}(hp:0<p)(hq:0<q)(he:0<ε)(L G:ℝ):
    bareWard L G p q ε=p*q*profile p ε*profile q ε*
      (cutoffResponse L G p ε-cutoffResponse L G q ε):=by
  unfold bareWard cutoffResponse W
  field_simp [he.ne',(profile_pos hp he).ne',(profile_pos hq he).ne']
  <;>ring
#print axioms original_Euclidean_vertex
#print axioms Wronskian_integral
#print axioms actual_Ward_IR_removed
#print axioms actual_cutoff_Ward
end AdS5CFT4.Gauge.TTTWard
