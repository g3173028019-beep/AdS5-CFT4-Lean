import AdS5CFT4.Moduli.D3DilatonConformalRiemann
import AdS5CFT4.Gauge.IIBLinearActualRicci
/-! Actual compensator Weyl scaling of an arbitrary curved metric
field, not assumed conformally flat or Einstein. Reuse the
original matrix connection jet and the genuine Scalar4
derivatives. At a normal point the original (possibly nonzero)
second metric derivatives survive in the rescaled metric. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
abbrev Metric:=Vec→M
lemma shift_update(x:Vec)(a:Ix)(s:ℝ):shift x a s=Function.update x a (x a+s):=by
 funext i
 by_cases h:i=a <;>simp [shift,h]
lemma scalar_line(u:Scalar4)(x:Vec)(a:Ix):
 HasDerivAt (fun s=>u.field (shift x a s)) (u.d x a) 0:=by
 have H:HasDerivAt (fun s:ℝ=>x a+s) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add _
 have J:=(u.first x a).comp_of_eq 0 H (by simp)
 simpa only [shift_update,Function.comp_def,mul_one] using J
lemma grad_line(u:Scalar4)(x:Vec)(a b:Ix):
 HasDerivAt (fun s=>u.d (shift x a s) b) (u.h x a b) 0:=by
 have H:HasDerivAt (fun s:ℝ=>x a+s) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add _
 have J:=(u.second x a b).comp_of_eq 0 H (by simp)
 simpa only [shift_update,Function.comp_def,mul_one] using J
def weylMetric(g:Metric)(u:Scalar4):Metric:=fun x=>exp (2*u.field x) • g x
def c(u:Scalar4)(x:Vec):ℝ:=exp (2*u.field x)
lemma c_line(u:Scalar4)(x:Vec)(a:Ix):
 HasDerivAt (fun s=>c u (shift x a s)) (2*u.d x a*c u x) 0:=by
 have J:=((scalar_line u x a).const_mul 2).exp
 simpa [c,mul_comm,mul_left_comm,mul_assoc] using J
/-- Literal original derivative of the scaled metric at *all*
points, including a nonconstant base metric. -/
theorem first_weyl(g:Metric)(hg:Smooth1 g)(u:Scalar4)(x:Vec)(a:Ix):
 metricPart (weylMetric g u) x a=c u x • (metricPart g x a+(2*u.d x a) • g x):=by
 apply Matrix.ext
 intro i j
 have G:HasDerivAt (fun s=>g (shift x a s) i j) (metricPart g x a i j) 0:=(hg x a i j).hasDerivAt
 have J:=(c_line u x a).fun_mul G
 have K:=J.congr_deriv (show _=c u x*(metricPart g x a i j+2*u.d x a*g x i j) by simp [shift0];ring)
 exact K.deriv
theorem first_smooth(g:Metric)(hg:Smooth1 g)(u:Scalar4):Smooth1 (weylMetric g u):=by
 intro x a i j
 exact ((c_line u x a).fun_mul (hg x a i j).hasDerivAt).differentiableAt
def secondW(g:Metric)(u:Scalar4)(x:Vec)(a b:Ix):M:=
 c u x • (metricSecond g x a b+
  (2*u.d x a) • metricPart g x b+(2*u.d x b) • metricPart g x a+
  (2*u.h x a b+4*u.d x a*u.d x b) • g x)
theorem second_weyl(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)(a b:Ix):
 metricSecond (weylMetric g u) x a b=secondW g u x a b:=by
 apply Matrix.ext
 intro i j
 unfold metricSecond
 simp_rw [first_weyl g hg u]
 change deriv (fun s=>c u (shift x a s)*(metricPart g (shift x a s) b i j+
   2*u.d (shift x a s) b*g (shift x a s) i j)) 0=_
 have G:HasDerivAt (fun s=>g (shift x a s) i j) (metricPart g x a i j) 0:=(hg x a i j).hasDerivAt
 have D:HasDerivAt (fun s=>metricPart g (shift x a s) b i j)
  (metricSecond g x a b i j) 0:=(hg2 x a b i j).hasDerivAt
 have J:=(c_line u x a).fun_mul (D.fun_add (((grad_line u x a b).const_mul 2).fun_mul G))
 apply (J.congr_deriv _).deriv
 simp only [secondW,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,shift0]
 ring
theorem second_smooth(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4):Smooth2 (weylMetric g u):=by
 intro x a b i j
 simp_rw [first_weyl g hg u]
 exact ((c_line u x a).fun_mul ((hg2 x a b i j).hasDerivAt.fun_add
  (((grad_line u x a b).const_mul 2).fun_mul (hg x a i j).hasDerivAt))).differentiableAt
theorem normal_weyl_parts(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η):
 weylMetric g u x=c u x • η ∧
 (∀a,metricPart (weylMetric g u) x a=(2*c u x*u.d x a) • η) ∧
 (∀a b,metricSecond (weylMetric g u) x a b=
   c u x • (metricSecond g x a b+(2*u.h x a b+4*u.d x a*u.d x b) • η)):=by
 refine ⟨by simp [weylMetric,c,base],?_,?_⟩
 · intro a
   rw [first_weyl g hg u,normal,base]
   simp [smul_smul,mul_comm,mul_left_comm,mul_assoc]
 · intro a b
   rw [second_weyl g hg hg2 u]
   simp [secondW,normal,base]
#print axioms first_weyl
#print axioms second_weyl
#print axioms normal_weyl_parts
end AdS5CFT4.SUSY.CurvedWeyl
