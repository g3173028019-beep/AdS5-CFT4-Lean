import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Actual real physical total-energy regulator finite term.
Use t=ε/4, hence y=e^(−2t)=e^(−ε/2). The required subtraction
involves y/(1-y)² rather than a coordinate-dependent arbitrary
finite part in y. Prove the true limit via ordinary hyperbolic
jets and L'Hôpital. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real Filter Set
open scoped Topology
private theorem id0:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
theorem actual_sinh_linear:Tendsto (fun t:ℝ=>sinh t/t) (𝓝[>] 0) (𝓝 1):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=cosh) (g':=fun _=>1)
  · filter_upwards with t;exact hasDerivAt_sinh t
  · filter_upwards with t;exact hasDerivAt_id' t
  · filter_upwards with t;exact one_ne_zero
  · simpa using continuous_sinh.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · exact id0
  · have E:=continuous_cosh.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa using E
theorem actual_cosh_quad:Tendsto (fun t:ℝ=>(cosh t-1)/t^2) (𝓝[>] 0) (𝓝 (1/2)):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=sinh) (g':=fun t=>2*t)
  · filter_upwards with t;exact (hasDerivAt_cosh t).sub_const 1
  · filter_upwards with t;simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t);positivity
  · have E:=continuous_cosh.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa using E.sub_const 1
  · simpa using id0.pow 2
  · apply (actual_sinh_linear.div_const 2).congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    field_simp [ht.ne'] <;>ring
theorem actual_sinh_cubic:Tendsto (fun t:ℝ=>(sinh t-t)/t^3) (𝓝[>] 0) (𝓝 (1/6)):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=>cosh t-1) (g':=fun t=>3*t^2)
  · filter_upwards with t
    simpa using (hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
  · filter_upwards with t;simpa using hasDerivAt_pow 3 t
  · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t);positivity
  · have E:=continuous_sinh.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa using E.sub id0
  · simpa using id0.pow 3
  · have A:=actual_cosh_quad.div_const 3
    have E:((1:ℝ)/2)/3=1/6:=by norm_num
    rw [E] at A
    apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    field_simp [ht.ne'] <;>ring
theorem hyperbolic_finite:
    Tendsto (fun t:ℝ=>1/(4*(sinh t)^2)-1/(4*t^2)) (𝓝[>] 0) (𝓝 (-1/12)):=by
  have H: Tendsto (fun t:ℝ=>(-1/4)*(((sinh t-t)/t^3)*(sinh t/t+1)/(sinh t/t)^2))
      (𝓝[>] 0) (𝓝 (-1/12)):=by
    have E:=(((actual_sinh_cubic.mul (actual_sinh_linear.const_add 1)).div (actual_sinh_linear.pow 2) (by norm_num)).const_mul (-1/4:ℝ))
    convert E using 1 <;>norm_num <;>funext t <;>ring
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have S:=sinh_pos_iff.mpr ht
  field_simp [ht.ne',S.ne'] <;>ring
def cutoff(t:ℝ):ℝ:=exp (-2*t)
theorem actual_cutoff_range {t:ℝ}(ht:0<t):cutoff t∈Ioo (0:ℝ) 1:=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
theorem actual_cutoff_limit:Tendsto cutoff (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous cutoff:=by unfold cutoff;fun_prop
  have E:=C.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  simpa [cutoff] using E
theorem regulator_identity {t:ℝ}(ht:0<t):
    cutoff t/(1-cutoff t)^2=1/(4*(sinh t)^2):=by
  have E1:exp (-t)*exp t=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  have E2:exp (-t)*exp (-t)=cutoff t:=by unfold cutoff;rw [←exp_add];congr 1;ring
  have A:1-cutoff t=2*exp (-t)*sinh t:=by
    rw [sinh_eq]
    linear_combination -E1+E2
  rw [A,←E2]
  have P:=exp_pos (-t)
  have S:=sinh_pos_iff.mpr ht
  field_simp [P.ne',S.ne'] <;>ring
theorem regulator_finite:
    Tendsto (fun t:ℝ=>cutoff t/(1-cutoff t)^2-1/(4*t^2)) (𝓝[>] 0) (𝓝 (-1/12)):=by
  apply hyperbolic_finite.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  rw [regulator_identity ht]
#print axioms actual_sinh_cubic
#print axioms regulator_finite
end AdS5CFT4.Gauge.RP5KK
