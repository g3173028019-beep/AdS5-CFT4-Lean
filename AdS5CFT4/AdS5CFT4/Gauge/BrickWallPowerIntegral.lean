import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! Actual integrated near-horizon power law with a continuous
coefficient at the regular proper horizon. No assumed
asymptotic indefinite integration and no divergent integral
at zero in the statement. -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real MeasureTheory Set Filter
open scoped Topology
theorem pow_primitive (m:ℕ)(hm:0<m){u:ℝ}(hu:0<u):
    HasDerivAt (fun x:ℝ=>-1/((m:ℝ)*x^m)) (1/u^(m+1)) u:=by
  have M:(m:ℝ)≠0:=by positivity
  have A:=((hasDerivAt_id u).pow m).const_mul (m:ℝ)
  have N:(m:ℝ)*u^m≠0:=mul_ne_zero M (pow_ne_zero _ hu.ne')
  have B:=(hasDerivAt_const u (-1:ℝ)).div A N
  have E:m=m-1+1:=by omega
  convert B using 1
  · rfl
  have H:u^m=u^(m-1)*u:=by rw [←pow_succ,show m-1+1=m by omega]
  have K:u^(m+1)=u^(m-1)*u*u:=by rw [pow_succ,H]
  change 1/u^(m+1)=(0*((m:ℝ)*u^m)-(-1)*((m:ℝ)*((m:ℝ)*u^(m-1)*1)))/((m:ℝ)*u^m)^2
  rw [K,H]
  field_simp [M,hu.ne']
  <;>ring
theorem pow_integral (m:ℕ)(hm:0<m){a b:ℝ}(ha:0<a)(hab:a≤b):
    (∫u in a..b,1/u^(m+1))=1/((m:ℝ)*a^m)-1/((m:ℝ)*b^m):=by
  have C:ContinuousOn (fun u:ℝ=>1/u^(m+1)) (Icc a b):=by
    have D:Continuous (fun u:ℝ=>u^(m+1)):=continuous_id.pow _
    have Ne:∀x∈Icc a b,(fun u:ℝ=>u^(m+1)) x≠0:=fun x hx=>pow_ne_zero (m+1) (lt_of_lt_of_le ha hx.1).ne'
    exact continuousOn_const.div D.continuousOn Ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u:ℝ=>-1/((m:ℝ)*u^m))
    (fun u hu=>pow_primitive m hm (by rw [uIcc_of_le hab] at hu;linarith [hu.1]))
    (C.intervalIntegrable_of_Icc hab)]
  ring
def wallDensity(m:ℕ)(f:ℝ→ℝ)(u:ℝ):ℝ:=f u/u^(m+1)
theorem wall_integrable(m:ℕ){f:ℝ→ℝ}(hf:Continuous f){a b:ℝ}(ha:0<a)(hab:a≤b):
    IntervalIntegrable (wallDensity m f) volume a b:=by
  have C:ContinuousOn (wallDensity m f) (Icc a b):=by
    have D:Continuous (fun u:ℝ=>u^(m+1)):=continuous_id.pow _
    exact hf.continuousOn.div D.continuousOn (fun u hu=>pow_ne_zero _ (lt_of_lt_of_le ha hu.1).ne')
  exact C.intervalIntegrable_of_Icc hab
theorem scaled_comparison(m:ℕ)(hm:0<m){f:ℝ→ℝ}(hf:Continuous f){a d b c:ℝ}
    (ha:0<a)(had:a≤d)(hdb:d≤b)
    (hc:∀u∈Icc a d,c≤f u):
    c/(m:ℝ)*(1-a^m/d^m)+a^m*(∫u in d..b,wallDensity m f u)
      ≤a^m*(∫u in a..b,wallDensity m f u):=by
  have N:(m:ℝ)≠0:=by positivity
  have hd:0<d:=lt_of_lt_of_le ha had
  have V:IntervalIntegrable (fun u:ℝ=>c/u^(m+1)) volume a d:=
    wall_integrable m continuous_const ha had
  have F:=wall_integrable m hf ha had
  have G:=wall_integrable m hf hd hdb
  have A:=intervalIntegral.integral_mono_on had V F (fun u hu=>div_le_div_of_nonneg_right (hc u hu) (pow_nonneg (le_trans ha.le hu.1) _))
  have B:(∫u in a..d,c/u^(m+1))=c*(1/((m:ℝ)*a^m)-1/((m:ℝ)*d^m)):=by
    have H:(fun u:ℝ=>c/u^(m+1))=fun u:ℝ=>c*(1/u^(m+1)):=by
      funext u;ring
    rw [H,intervalIntegral.integral_const_mul,pow_integral m hm ha had]
  have E:a^m*c*(1/((m:ℝ)*a^m)-1/((m:ℝ)*d^m))=c/(m:ℝ)*(1-a^m/d^m):=by
    field_simp [ha.ne',hd.ne',N]
  rw [B] at A
  have H:=mul_le_mul_of_nonneg_left A (pow_nonneg ha.le m)
  rw [←intervalIntegral.integral_add_adjacent_intervals F G,mul_add]
  linarith [E,H]
#print axioms pow_integral
#print axioms scaled_comparison
end AdS5CFT4.Gauge.BrickWall
