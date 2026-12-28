import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.Multi.XRay
open Real Set Filter MeasureTheory
open scoped Topology

def unitKernel(t:ℝ):ℝ:=1/(1+t^2)^2
def unitPrim(t:ℝ):ℝ:=(t/(1+t^2)+arctan t)/2
lemma unit_integrable:Integrable unitKernel:=by
 have M:Measurable unitKernel:=by unfold unitKernel;fun_prop
 apply integrable_inv_one_add_sq.mono' M.aestronglyMeasurable
 filter_upwards with t
 rw [Real.norm_eq_abs,abs_of_nonneg (by unfold unitKernel;positivity)]
 unfold unitKernel
 rw [one_div]
 apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
 nlinarith [sq_nonneg (t^2),sq_nonneg t]
lemma unit_jet(t:ℝ):HasDerivAt unitPrim (unitKernel t) t:=by
 have D:=((hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_add 1) (by positivity :1+t^2≠0)).add (hasDerivAt_arctan t)
 apply (D.div_const 2).congr_deriv
 unfold unitKernel
 simp
 field_simp [show 1+t^2≠0 by positivity] <;>ring
lemma unit_top:Tendsto unitPrim atTop (𝓝 (π/4)):=by
 have I:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
 have R:Tendsto (fun t:ℝ=>t⁻¹/(1+(t⁻¹)^2)) atTop (𝓝 0):=by
  have T := I.div ((I.pow 2).const_add 1) (by norm_num)
  change Tendsto (fun t:ℝ=>t⁻¹/(1+(t⁻¹)^2)) atTop (𝓝 (0/(1+0^2))) at T
  simpa using T
 have R':Tendsto (fun t:ℝ=>t/(1+t^2)) atTop (𝓝 0):=by
  apply R.congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with t ht
  have tp:0<t:=ht
  field_simp [tp.ne',show 1+t^2≠0 by positivity] <;>ring
 have A:=Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
 have E: (0+π/2)/2=π/4:=by ring
 rw [←E]
 exact (R'.add A).div_const 2
lemma unit_odd(t:ℝ):unitPrim (-t) = -unitPrim t:=by
 unfold unitPrim
 simp [Real.arctan_neg] <;>ring
lemma unit_bot:Tendsto unitPrim atBot (𝓝 (-π/4)):=by
 have H: Tendsto (fun t:ℝ=> -(unitPrim (-t))) atBot (𝓝 (-(π/4))):=(unit_top.comp tendsto_neg_atBot_atTop).neg
 have E:-(π/4)= -π/4:=by ring
 rw [E] at H
 apply H.congr
 intro t
 rw [unit_odd,neg_neg]
theorem unit_integral:(∫ t:ℝ,unitKernel t)=π/2:=by
 have H:=integral_of_hasDerivAt_of_tendsto unit_jet unit_integrable unit_bot unit_top
 rw [H];ring

def lineKernel(b c t:ℝ):ℝ:=1/((t+c)^2+b^2)^2
lemma line_kernel_scale{b:ℝ}(bp:0<b)(c t:ℝ):lineKernel b c t=(1/b^4)*unitKernel ((t+c)/b):=by
 unfold lineKernel unitKernel
 field_simp [bp.ne',show (t+c)^2+b^2≠0 by positivity] <;>ring
theorem actual_line_integral{b:ℝ}(bp:0<b)(c:ℝ):Integrable (lineKernel b c) ∧ (∫ t:ℝ,lineKernel b c t)=π/(2*b^3):=by
 have I:Integrable (fun t:ℝ=>unitKernel (t/b)):=by
  simpa [div_eq_mul_inv,mul_comm] using unit_integrable.comp_mul_left' (inv_ne_zero bp.ne')
 have J:=I.comp_add_right c
 have E:lineKernel b c=fun t=> (1/b^4)*unitKernel ((t+c)/b):=funext (line_kernel_scale bp c)
 rw [E]
 refine ⟨J.const_mul _,?_⟩
 rw [integral_const_mul,integral_add_right_eq_self (μ:=(volume:Measure ℝ)) (fun t:ℝ=>unitKernel (t/b)) c,
   Measure.integral_comp_div,abs_of_pos bp,smul_eq_mul,unit_integral]
 field_simp [bp.ne'] <;>ring
#print axioms unit_integral
#print axioms actual_line_integral
end AdS5CFT4.Moduli.Multi.XRay
