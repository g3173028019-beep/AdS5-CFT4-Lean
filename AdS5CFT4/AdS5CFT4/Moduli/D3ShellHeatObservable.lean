import AdS5CFT4.Moduli.D3ShellHeatMoment
import AdS5CFT4.Moduli.D3ShellMassObservable
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory Metric
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass
open scoped Topology Interval

def shellHeat(v a:ℝ)(u:FiveSphere):ℝ:=shellObservable v (fun s=>exp (-s/a^2)) u
lemma heat_kernel_vanish{v a x:ℝ}(vp:0<v)(ap:0<a)(hx:2*v/a≤x):heatKernel v a x=0:=by
 have S:1≤a*x/(2*v):=by
  apply (le_div_iff₀ (by positivity:0<2*v)).mpr
  have T:2*v≤x*a:=(div_le_iff₀ ap).mp hx
  linarith
 have T:1-(a*x/(2*v))^2≤0:=by nlinarith
 simp [heatKernel,sqrt_eq_zero_of_nonpos T]
lemma heat_kernel_extend{v a:ℝ}(vp:0<v)(ap:0<a):
 (∫x in (0:ℝ)..(2*v/a),heatKernel v a x)=∫x in Ioi (0:ℝ),heatKernel v a x:=by
 have p:0≤2*v/a:=by positivity
 rw [intervalIntegral.integral_of_le p,←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioi]
 congr 1
 funext x
 by_cases h:0<x
 · by_cases k:x≤2*v/a
   · simp [h,k]
   · simp [h,k,heat_kernel_vanish vp ap (le_of_not_ge k)]
 · simp [h]
theorem actual_shell_heat_rescale{v a:ℝ}(vp:0<v)(ap:0<a)(u:FiveSphere):
 shellHeat v a u/a^5=(8/(3*π*v^5))*∫x in Ioi (0:ℝ),heatKernel v a x:=by
 unfold shellHeat
 rw [actual_shell_observable_mass vp _ (by fun_prop) (fun _=>exp_nonneg _) u]
 let f:ℝ→ℝ:=fun m=>massJac v m*exp (-(m^2)/a^2)
 change ((8/(3*π))*(∫m in (0:ℝ)..2*v,f m))/a^5=_
 have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=2*v/a) f ap.ne'
 have E:a*(2*v/a)=2*v:=by field_simp [ap.ne'] <;> ring
 simp only [mul_zero,E,smul_eq_mul] at H
 have K:(∫x in (0:ℝ)..(2*v/a),f (a*x))=
  (a^4/v^5)*∫x in (0:ℝ)..(2*v/a),heatKernel v a x:=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have T:-(a*x)^2/a^2= -x^2:=by field_simp [ap.ne'] <;>ring
  unfold f massJac heatKernel heatGauss
  dsimp only
  rw [T]
  ring
 rw [K] at H
 have W:=congrArg (fun z:ℝ=>a*z) H
 rw [←mul_assoc a a⁻¹,mul_inv_cancel₀ ap.ne',one_mul] at W
 rw [←W,heat_kernel_extend vp ap]
 field_simp [ap.ne',vp.ne',pi_ne_zero] <;>ring
theorem actual_shell_heat_dimension{v:ℝ}(vp:0<v)(u:FiveSphere):
 Tendsto (fun a:ℝ=>shellHeat v a u/a^5) (𝓝[>]0) (𝓝 (1/(sqrt π*v^5))):=by
 have J:=(heat_moment_limit v).const_mul (8/(3*π*v^5))
 have E:8/(3*π*v^5)*(3*sqrt π/8)=1/(sqrt π*v^5):=by
  field_simp [pi_ne_zero,(sqrt_pos.mpr pi_pos).ne',vp.ne']
  nlinarith [sq_sqrt pi_pos.le]
 rw [E] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
 exact (actual_shell_heat_rescale vp ha u).symm
#print axioms actual_shell_heat_rescale
#print axioms actual_shell_heat_dimension
end AdS5CFT4.Moduli.ShellNeutral
