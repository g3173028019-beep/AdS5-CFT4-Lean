import AdS5CFT4.Moduli.BFScreenWallis
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! The actual horizon Gauss solution has the logarithmic
BF source and a finite UV response constant as an absolutely
convergent specified sum. This avoids assuming the literature
analytic continuation formula (the additional elementary
evaluation of this constant is not needed for the exact
mixed-boundary relation). -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Filter Set Finset
open scoped Topology

def uvFinite:ℝ:=∑' n:ℕ,hErr n
def remSum(x:ℝ):ℝ:=∑' n:ℕ,x^n*hErr n

theorem remSum_cont:ContinuousOn remSum (Icc (0:ℝ) 1):=by
  unfold remSum
  apply continuousOn_tsum (u:=fun n:ℕ=>|hErr n|)
  · intro n;fun_prop
  · exact hErr_summable
  · intro n x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

theorem log_full_series{x:ℝ}(hx:|x|<1):
    HasSum (fun n:ℕ=>x^n/(n:ℝ)) (-log (1-x)):=by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [Finset.sum_range_one] using hasSum_pow_div_log_of_abs_lt_one hx

theorem actual_h0_subtract_log{x:ℝ}(x0:0≤x)(x1:x<1):
    h0 x+log (1-x)/π=remSum x:=by
  have H:=half_real_series x0 x1
  have A:|x|<1:=by simpa [abs_of_nonneg x0] using x1
  have L:=(log_full_series A).mul_left (π⁻¹)
  have D:=H.sub L
  have S:HasSum (fun n:ℕ=>x^n*hErr n) (h0 x-π⁻¹*(-log (1-x))):=by
    convert D using 1
    funext n
    unfold hErr
    ring
  unfold remSum
  rw [S.tsum_eq]
  ring

theorem uv_argument_limit:Tendsto (fun z:ℝ=>1-z^4) (𝓝[>] 0) (𝓝[Icc (0:ℝ) 1] 1):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (fun z:ℝ=>1-z^4) 0:=by fun_prop
    have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa using H
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    exact ⟨sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le),sub_le_self _ (pow_nonneg hz.1.le 4)⟩

theorem actual_horizon_BF_finite_part:
    Tendsto (fun z=>horizonY z+4/π*log z) (𝓝[>] (0:ℝ)) (𝓝 uvFinite):=by
  have C:=remSum_cont 1 (right_mem_Icc.mpr zero_le_one)
  have L:=C.tendsto.comp uv_argument_limit
  have V:remSum 1=uvFinite:=by simp [remSum,uvFinite]
  rw [V] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  have X0:0≤1-z^4:=sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)
  have X1:1-z^4<1:=sub_lt_self _ (pow_pos hz.1 _)
  rw [Function.comp_apply,←actual_h0_subtract_log X0 X1]
  unfold horizonY
  rw [show 1-(1-z^4)=z^4 by ring,log_pow]
  ring

/-- At positive T, depth z=πT ζ. With boundary expansion
ζ²(α log(μζ)+β), divide off the common overall factor and
permit a mixed condition β/α=κ. -/
def mixedRatio(T mu:ℝ):ℝ:=log (π*T/mu)-π*uvFinite/4

theorem mixed_ratio_unique_temperature{T mu k:ℝ}(Tp:0<T)(mp:0 < mu):
    mixedRatio T mu=k ↔ T=mu/π*exp (k+π*uvFinite/4):=by
  have E:0<π*T/mu:=by positivity
  unfold mixedRatio
  constructor
  · intro H
    have K:log (π*T/mu)=k+π*uvFinite/4:=by linarith
    have L:=congrArg exp K
    rw [exp_log E] at L
    calc T=mu/π*(π*T/mu):=by field_simp [mp.ne',pi_ne_zero] <;>ring
         _=_:=by rw [L]
  · intro H
    rw [H,show π*(mu/π*exp (k+π*uvFinite/4))/mu=exp (k+π*uvFinite/4) by field_simp [mp.ne',pi_ne_zero] <;>ring,log_exp]
    ring

/-- Same measured finite part in the physical boundary scale
and the dimensionless horizon normalization, not a chosen
source/response ratio. -/
theorem physical_horizon_BF_finite_part{T mu:ℝ}(Tp:0<T)(mp:0 < mu):
    Tendsto (fun ζ=>horizonY (π*T*ζ)+4/π*log (mu*ζ))
      (𝓝[>] (0:ℝ)) (𝓝 (uvFinite-4/π*log (π*T/mu))):=by
  have A:0<π*T:=mul_pos pi_pos Tp
  have H:Tendsto (fun ζ:ℝ=>π*T*ζ) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C:ContinuousAt (fun ζ:ℝ=>π*T*ζ) 0:=by fun_prop
      have L:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      simpa using L
    · filter_upwards [self_mem_nhdsWithin] with ζ hz
      exact mul_pos A (show 0<ζ from hz)
  have L:=(actual_horizon_BF_finite_part.comp H).sub_const (4/π*log (π*T/mu))
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with ζ hz
  have zp:0<ζ:=hz
  simp only [Function.comp_apply]
  rw [log_mul A.ne' zp.ne',log_mul mp.ne' zp.ne',log_div A.ne' mp.ne']
  ring

theorem actual_mixed_response_ratio{T mu:ℝ}(Tp:0<T)(mp:0 < mu):
    Tendsto (fun ζ=>-(π/4)*horizonY (π*T*ζ)-log (mu*ζ))
      (𝓝[>] (0:ℝ)) (𝓝 (mixedRatio T mu)):=by
  have L:=(physical_horizon_BF_finite_part Tp mp).const_mul (-(π/4))
  have K:-(π/4)*(uvFinite-4/π*log (π*T/mu))=mixedRatio T mu:=by
    unfold mixedRatio;field_simp [pi_ne_zero] <;>ring
  rw [K] at L
  apply L.congr'
  filter_upwards with ζ
  field_simp [pi_ne_zero] <;>ring

#print axioms actual_horizon_BF_finite_part
#print axioms actual_mixed_response_ratio
#print axioms physical_horizon_BF_finite_part
#print axioms mixed_ratio_unique_temperature
end AdS5CFT4.Moduli.BFScreen
