import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
/-! Independent exact quartic integral for the subtracted infrared
Kubo response. Actual primitive, both improper endpoints and
integrability; no numerical integral or assigned Γ-function value. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def root2:ℝ:=sqrt 2
theorem root2_pos:0<root2:=sqrt_pos.2 (by norm_num)
theorem root2_sq:root2^2=2:=sq_sqrt (by norm_num)
def plus(x:ℝ):ℝ:=1+x^2+root2*x
def minus(x:ℝ):ℝ:=1+x^2-root2*x
theorem plus_square(x:ℝ):1+(root2*x+1)^2=2*plus x:=by
  unfold plus
  calc _=1+root2^2*x^2+2*root2*x+1:=by ring
       _=_:=by rw [root2_sq];ring
theorem minus_square(x:ℝ):1+(root2*x-1)^2=2*minus x:=by
  unfold minus
  calc _=1+root2^2*x^2-2*root2*x+1:=by ring
       _=_:=by rw [root2_sq];ring
theorem plus_pos(x:ℝ):0<plus x:=by
  have P:0<1+(root2*x+1)^2:=by positivity
  rw [plus_square] at P;linarith
theorem minus_pos(x:ℝ):0<minus x:=by
  have P:0<1+(root2*x-1)^2:=by positivity
  rw [minus_square] at P;linarith
theorem product(x:ℝ):plus x*minus x=1+x^4:=by
  unfold plus minus
  calc _=1+2*x^2+x^4-root2^2*x^2:=by ring
       _=_:=by rw [root2_sq];ring
theorem plus_jet(x:ℝ):HasDerivAt plus (2*x+root2) x:=by
  apply (((hasDerivAt_pow 2 x).const_add 1).add ((hasDerivAt_id' x).const_mul root2)).congr_deriv
  norm_num
theorem minus_jet(x:ℝ):HasDerivAt minus (2*x-root2) x:=by
  apply (((hasDerivAt_pow 2 x).const_add 1).sub ((hasDerivAt_id' x).const_mul root2)).congr_deriv
  norm_num
def quarticKernel(x:ℝ):ℝ:=1/(1+x^4)
def quarticPrimitive(x:ℝ):ℝ:=
   (log (plus x)-log (minus x))/(4*root2)+
   (arctan (root2*x+1)+arctan (root2*x-1))/(2*root2)
theorem quartic_jet(x:ℝ):HasDerivAt quarticPrimitive (quarticKernel x) x:=by
  have A:=((plus_jet x).log (plus_pos x).ne').fun_sub ((minus_jet x).log (minus_pos x).ne')
  have B:HasDerivAt (fun z:ℝ=>arctan (root2*z+1))
     (root2/(1+(root2*x+1)^2)) x:=by
    have J:HasDerivAt (fun z:ℝ=>root2*z+1) root2 x:=by
      simpa using (((hasDerivAt_id' x).const_mul root2).add_const 1)
    apply J.arctan.congr_deriv
    ring
  have C:HasDerivAt (fun z:ℝ=>arctan (root2*z-1))
     (root2/(1+(root2*x-1)^2)) x:=by
    have J:HasDerivAt (fun z:ℝ=>root2*z-1) root2 x:=by
      simpa using (((hasDerivAt_id' x).const_mul root2).sub_const 1)
    apply J.arctan.congr_deriv
    ring
  apply ((A.div_const (4*root2)).fun_add ((B.fun_add C).div_const (2*root2))).congr_deriv
  rw [plus_square,minus_square]
  have W:(x+root2)*minus x+(root2-x)*plus x=2*root2:=by unfold plus minus;ring
  calc _=((x+root2)*minus x+(root2-x)*plus x)/(2*root2*(plus x*minus x)):=by
         field_simp [root2_pos.ne',(plus_pos x).ne',(minus_pos x).ne'] <;>ring
       _=quarticKernel x:=by
         rw [W,product];unfold quarticKernel
         field_simp [root2_pos.ne',show 1+x^4≠0 by positivity]
theorem quartic_zero:quarticPrimitive 0=0:=by
  simp [quarticPrimitive,plus,minus,arctan_neg]
theorem ratio_top:Tendsto (fun x=>plus x/minus x) atTop (𝓝 1):=by
  have I:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have J:Tendsto (fun x:ℝ=>x⁻¹^2) atTop (𝓝 0):=by simpa using I.pow 2
  have A:=(J.const_add 1).add (I.const_mul root2)
  have B:=(J.const_add 1).sub (I.const_mul root2)
  have E:=A.div B (by norm_num)
  norm_num at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change (1+(x^2)⁻¹+root2*x⁻¹)/(1+(x^2)⁻¹-root2*x⁻¹)=plus x/minus x
  have P:1+(x^2)⁻¹+root2*x⁻¹=plus x/x^2:=by unfold plus;field_simp [hx.ne'] <;>ring
  have M:1+(x^2)⁻¹-root2*x⁻¹=minus x/x^2:=by unfold minus;field_simp [hx.ne'] <;>ring
  rw [P,M];field_simp [hx.ne',(minus_pos x).ne']
theorem log_ratio_top:Tendsto (fun x=>log (plus x)-log (minus x)) atTop (𝓝 0):=by
  have J:=((continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.comp ratio_top)
  simp only [log_one] at J
  apply J.congr
  intro x;rw [Function.comp_apply,log_div (plus_pos x).ne' (minus_pos x).ne']
theorem quartic_top:Tendsto quarticPrimitive atTop (𝓝 (π/(2*root2))):=by
  have A:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop root2_pos)))
  have B:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_atTop_add_const_right atTop (-1) (tendsto_id.const_mul_atTop root2_pos)))
  have E:(fun x:ℝ=>arctan (root2*x-1))=arctan ∘ (fun x:ℝ=>root2*x+(-1)):=by funext x;rfl
  have C:Tendsto (fun x:ℝ=>arctan (root2*x-1)) atTop (𝓝 (π/2)):=by rw [E];exact B
  have D:Tendsto (fun x:ℝ=>arctan (root2*x+1)) atTop (𝓝 (π/2)):=A
  have Z:=(log_ratio_top.div_const (4*root2)).add ((D.add C).div_const (2*root2))
  have N:(0/(4*root2)+(π/2+π/2)/(2*root2))=π/(2*root2):=by ring
  rw [N] at Z
  exact Z
theorem actual_quartic_mass:
    IntegrableOn quarticKernel (Ioi 0)∧
    (∫x in Ioi (0:ℝ),quarticKernel x)=π/(2*root2):=by
  have H:IntegrableOn quarticKernel (Ioi 0):=integrableOn_Ioi_deriv_of_nonneg' (a:=0) (fun x _=>quartic_jet x)
    (fun x _=>by unfold quarticKernel;positivity) quartic_top
  refine ⟨H,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>quartic_jet x) H quartic_top,quartic_zero,sub_zero]
#print axioms quartic_jet
#print axioms actual_quartic_mass
end AdS5CFT4.Gauge.HydroTail
