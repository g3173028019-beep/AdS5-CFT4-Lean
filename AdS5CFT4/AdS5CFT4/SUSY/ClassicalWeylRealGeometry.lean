import AdS5CFT4.SUSY.ClassicalWeylMetricLaplacian
import AdS5CFT4.SUSY.CurvedWeylMetricJet
import AdS5CFT4.Moduli.D3DilatonEulerDensity
/-! Physical real conformal log matched to the independently
verified smooth complex coefficient chart by uniqueness of the
actual first and second coordinate derivatives. The measure,
inverse metric and R/6 factors are the original actual geometry,
not simply weight assignments. -/
noncomputable section
open Matrix Real BigOperators
open scoped ContDiff
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton
open AdS5CFT4.Gauge.IIBLinear (shift shift0)
open AdS5CFT4.SUSY.CurvedWeyl (scalar_line grad_line)
lemma point_line(x:Point)(μ:Space):
 HasDerivAt (fun t=>shift x μ t) (direction μ) 0:=by
 apply hasDerivAt_pi.mpr
 intro i
 by_cases H:i=μ
 · subst i
   simpa [AdS5CFT4.Gauge.IIBLinear.shift,direction] using (hasDerivAt_id' (0:ℝ)).const_add (x μ)
 · simpa [AdS5CFT4.Gauge.IIBLinear.shift,direction,H,Pi.single_apply] using hasDerivAt_const (0:ℝ) (x i)
lemma actual_smooth_line(f:Smooth)(x:Point)(μ:Space):
 HasDerivAt (fun t=>f.val (shift x μ t)) (ev x (continuum.partialD μ f)) 0:=by
 have D:HasFDerivAt f.val (fderiv ℝ f.val x) x:=
  ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) x).hasFDerivAt
 exact D.comp_hasDerivAt_of_eq 0 (point_line x μ) (shift0 x μ).symm
def RealRead(u:Smooth)(T:Scalar4):Prop:=∀x:Point,ev x u=(T.field x:ℂ)
theorem actual_v_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point)(μ:Space):
 ev x (v u μ)=(T.d x μ:ℂ):=by
 have F: (fun t=>u.val (shift x μ t))=fun t=>(T.field (shift x μ t):ℂ):=
  funext (fun t=>H (shift x μ t))
 have J:=actual_smooth_line u x μ
 rw [F] at J
 exact J.unique ((scalar_line T x μ).ofReal_comp)
theorem actual_v2_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point)(μ ν:Space):
 ev x (continuum.partialD μ (v u ν))=(T.h x μ ν:ℂ):=by
 have F:(fun t=>(v u ν).val (shift x μ t))=fun t=>(T.d (shift x μ t) ν:ℂ):=
  funext (fun t=>actual_v_read u T H _ ν)
 have J:=actual_smooth_line (v u ν) x μ
 rw [F] at J
 exact J.unique ((grad_line T x μ ν).ofReal_comp)
theorem actual_a_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x (a u)=(Real.exp (T.field x):ℂ):=by
 change Complex.exp (ev x u)=_
 rw [H x,Complex.ofReal_exp]
theorem actual_b_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x (b u)=(Real.exp (-T.field x):ℂ):=by
 change Complex.exp (-(ev x u))=_
 rw [H x,Complex.ofReal_exp,Complex.ofReal_neg]
lemma actual_weight_read(x:Point)(μ:Space):ev x (w μ)=(sign μ:ℂ):=by
 by_cases h:μ=0 <;>simp [w,lorentzWeight,sign,h]
theorem actual_box_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x (boxU u)=(box (T.h x):ℂ):=by
 unfold boxU box
 simp only [map_sum,map_mul,Complex.ofReal_sum,Complex.ofReal_mul,actual_weight_read,actual_v2_read u T H]
theorem actual_q_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x (qU u)=(minkNorm (T.d x):ℂ):=by
 unfold qU minkNorm
 simp only [map_sum,map_mul,map_pow,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,actual_weight_read,actual_v_read u T H]
theorem actual_measure_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x ((a u)^4)=(Real.sqrt (-(confMat T x).det):ℂ):=by
 rw [map_pow,actual_a_read u T H,actual_conformal_volume,←Complex.ofReal_pow,←Real.exp_nat_mul]
 norm_num
theorem actual_inverse_diagonal_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point)(μ:Space):
 ev x ((b u)^2*w μ)=(confInverse T x μ μ:ℂ):=by
 rw [map_mul,map_pow,actual_b_read u T H,actual_weight_read]
 unfold confInverse flat δ
 simp only [↓reduceIte,one_mul,←Complex.ofReal_pow,←Complex.ofReal_mul,←Real.exp_nat_mul]
 norm_num
theorem actual_curvatureSixth_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 ev x (curvatureSixth u)=((actualR T x/6:ℝ):ℂ):=by
 unfold curvatureSixth
 rw [map_neg,map_mul,map_pow,map_add,actual_b_read u T H,actual_box_read u T H,actual_q_read u T H,true_scalar_curvature]
 simp only [←Complex.ofReal_pow,←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_neg,←Real.exp_nat_mul]
 norm_num
 ring
#print axioms actual_v_read
#print axioms actual_v2_read
#print axioms actual_measure_read
#print axioms actual_inverse_diagonal_read
#print axioms actual_curvatureSixth_read
end AdS5CFT4.SUSY.ClassicalWeyl
