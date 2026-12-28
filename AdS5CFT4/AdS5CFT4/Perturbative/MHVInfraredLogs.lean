import AdS5CFT4.Perturbative.MHVTriangleFlux
import AdS5CFT4.Perturbative.MHVAmplitudeBox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Standard Higgs IR subtraction, with a controlled error

A mass-dependent exact triangle is not substituted for the standard
counterterm by fiat. The difference between the actual four triangles and
½(log²(S/m)+log²(T/m)) tends to zero without a residual function of S/T. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box.Triangle
open Real Set MeasureTheory Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def excess (u : ℝ) :=log ((1+sqrt (1+4*u))/2)
theorem excess_bound {u : ℝ} (U : 0≤u) : 0≤excess u ∧ excess u≤u:=by
  have S:=sq_sqrt (by positivity : 0≤1+4*u);have Z:=sqrt_nonneg (1+4*u)
  have A : 1≤sqrt (1+4*u):=by nlinarith
  have B : sqrt (1+4*u)≤1+2*u:=by nlinarith [sq_nonneg u]
  unfold excess
  exact ⟨log_nonneg (by linarith),by linarith [Real.log_le_sub_one_of_pos (show 0<(1+sqrt (1+4*u))/2 by positivity)]⟩

theorem split_rho {v : ℝ} (V : 0<v) : 2*rho v=log v+2*excess (1/v):=by
  have P :=sqrt_pos_of_pos V
  have S : sqrt (1+(sqrt v/2)^2)=sqrt v/2*sqrt (1+4/v):=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [mul_pow,div_pow,sq_sqrt V.le,sq_sqrt (by positivity : 0≤1+4/v)];field_simp;ring
  have E : exp (rho v)=sqrt v*((1+sqrt (1+4/v))/2):=by rw [rho,exp_arsinh,S];ring
  have H:=congrArg log E;rw [log_exp,log_mul P.ne' (by positivity),log_sqrt V.le] at H
  unfold excess;rw [H,show 4*(1/v)=4/v by ring];ring

theorem one_log {s : ℝ} (S : 0<s) :
    Tendsto (fun m=>period (s/m)-log (s/m)^2) (𝓝[>] 0) (𝓝 0):=by
  have id0 : Tendsto (fun m : ℝ=>m) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have ml : Tendsto (fun m : ℝ=>m*log m) (𝓝[>] 0) (𝓝 0):=by
    simpa only [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have product : Tendsto (fun m : ℝ=>(m/s)*log (s/m)) (𝓝[>] 0) (𝓝 0):=by
    have A:=((id0.mul_const (log s)).sub ml).div_const s
    simp only [zero_mul,sub_zero,zero_div] at A
    apply A.congr';filter_upwards [self_mem_nhdsWithin] with m M
    have m0 : 0<m:=M;rw [log_div S.ne' m0.ne'];ring
  have u0 : Tendsto (fun m : ℝ=>m/s) (𝓝[>] 0) (𝓝 0):=by simpa using id0.div_const s
  have top:= (product.const_mul 4).add ((u0.pow 2).const_mul 4)
  norm_num1 at top
  apply squeeze_zero' _ _ top <;>
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds S).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with m M ms
  all_goals
    have m0 : 0<m:=M
    have V:=div_pos S m0
    have L:=log_nonneg ((one_le_div m0).mpr ms.le)
    have E:=split_rho V
    rw [show 1/(s/m)=m/s by field_simp] at E
    have D:=excess_bound (div_pos m0 S).le
    rw [parameter_value V.le,show 4*rho (s/m)^2-log (s/m)^2=4*excess (m/s)*log (s/m)+4*excess (m/s)^2 by nlinarith only [congrArg (fun z : ℝ=>z^2) E]]
  · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.1) L) (mul_nonneg (by norm_num) (sq_nonneg _))
  · nlinarith [mul_le_mul_of_nonneg_right D.2 L,pow_le_pow_left₀ D.1 D.2 2]

def standard (s t m : ℝ) :=bare s t m+(log (s/m)^2+log (t/m)^2)/2
theorem physical_IR (s t : ℝ) (S : 0<s) (T : 0<t) :
    Tendsto (standard s t) (𝓝[>] 0) (𝓝 ((s+t)*box6zero s t)):=by
  have H:=(finite_limit S T).sub (((one_log S).add (one_log T)).div_const 2)
  simp only [add_zero,zero_div,sub_zero] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with m M
  change finitePart s t m-((period (s/m)-log (s/m)^2)+(period (t/m)-log (t/m)^2))/2=standard s t m
  rw [finitePart,localPinches,face_value S T M];unfold standard;ring

end AdS5CFT4.Perturbative.FourCusp.Box.Triangle
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.Triangle.physical_IR
