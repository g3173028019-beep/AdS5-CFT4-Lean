import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
/-! # The actual CP3 weak calorimeter kernel at both detector endpoints
The expression below is exactly Calorimeter.W in CalorimeterSmearing.
The independent cut and Mellin derivations of that kernel precede this
endpoint calculation. This narrow analytic leaf does not re-import
the extensive CP3 Mellin absolute-convergence dependency graph.
The statements are pointwise apart from endpoints, not distributional
replacements of the Born delta functions. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Calorimeter
def weakKernel(z:ℝ):= -log (1-z)/(4*z^2*(1-z))
theorem log_jet:Tendsto (fun z:ℝ↦ -log (1-z)/z) (𝓝[>] 0) (𝓝 1):=by
  have D:HasDerivAt (fun z:ℝ↦ -log (1-z)) 1 0:=by
    have H:=(((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))).log (by norm_num)).neg
    change HasDerivAt (-fun z:ℝ↦log (1-z)) 1 0
    simpa using H
  have H:=D.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using H
theorem collinear:Tendsto (fun z:ℝ↦z*weakKernel z) (𝓝[>] 0) (𝓝 (1/4)):=by
  have D:Tendsto (fun z:ℝ↦4*(1-z)) (𝓝[>] 0) (𝓝 (4:ℝ)):=by
    simpa using ((by fun_prop : Continuous (fun z:ℝ↦4*(1-z))).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have H:=log_jet.div D (by norm_num)
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz
  change (-log (1-z)/z)/(4*(1-z))=z*weakKernel z
  unfold weakKernel;by_cases h:z=1
  · simp [h]
  · field_simp [(show z≠0 from ne_of_gt hz),sub_ne_zero.mpr (Ne.symm h)] <;>ring
theorem recoil:Tendsto (fun y:ℝ↦y*weakKernel (1-y)/(-log y)) (𝓝[>] 0) (𝓝 (1/4)):=by
  have C:ContinuousAt (fun y:ℝ↦1/(4*(1-y)^2)) 0:=by fun_prop (disch:=norm_num)
  have D:Tendsto (fun y:ℝ↦1/(4*(1-y)^2)) (𝓝[>] 0) (𝓝 (1/4)):=by
    convert C.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0) using 2 <;>norm_num

  apply D.congr'
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with y hy hy1
  have h0:y≠0:=ne_of_gt hy
  have h1:1-y≠0:=ne_of_gt (sub_pos.mpr hy1.2)
  have L:log y≠0:=(log_neg hy hy1.2).ne
  unfold weakKernel;rw [show 1-(1-y)=y by ring];field_simp [h0,h1,L]
#print axioms collinear
#print axioms recoil
end AdS5CFT4.SUSY.Calorimeter
