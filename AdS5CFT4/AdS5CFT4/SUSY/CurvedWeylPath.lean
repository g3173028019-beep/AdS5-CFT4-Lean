import AdS5CFT4.SUSY.CurvedWeylEulerMeasure
/-! Literal nonflat Euler path g_t=e^{-2tτ}g and real t
transgression. Includes the two mixed curved terms in addition
to the independently verified flat result. -/
noncomputable section
open Matrix Real BigOperators MeasureTheory
open scoped Interval
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
lemma path_schouten(T:Scalar4)(x:Vec)(t:ℝ)(i j:Ix):
 schouten (scalarScale (-t) T) x i j=
 t*T.h x i j+t^2*(T.d x i*T.d x j-flat i j*minkNorm (T.d x)/2):=by
 unfold schouten reducedSchouten
 change -(-t*T.h x i j)+(-t*T.d x i)*(-t*T.d x j)-
  flat i j*minkNorm (fun i=>-t*T.d x i)/2=_
 rw [mink_scale]
 ring
lemma path_trace(T:Scalar4)(x:Vec)(t:ℝ):
 box (schouten (scalarScale (-t) T) x)=t*box (T.h x)-t^2*minkNorm (T.d x):=by
 rw [schouten_trace]
 change -(box (fun i j=>-t*T.h x i j)+minkNorm (fun i=>-t*T.d x i))=_
 rw [scale_box,mink_scale]
 ring
lemma inn_path(R:M)(T:Scalar4)(x:Vec)(t:ℝ):
 inn2 R (schouten (scalarScale (-t) T) x)=
 t*inn2 R (T.h x)+t^2*(mixedHess (T.d x) R-box R*minkNorm (T.d x)/2):=by
 rw [←inn_metric R]
 unfold inn2 mixedHess
 simp_rw [path_schouten]
 simp [Fin.sum_univ_succ,η,flat,δ,sign]
 ring
lemma Einstein_path(R:M)(T:Scalar4)(x:Vec)(t:ℝ):
 EinsteinHess R (schouten (scalarScale (-t) T) x)=
 t*EinsteinHess R (T.h x)+t^2*mixedHess (T.d x) R:=by
 unfold EinsteinHess
 rw [inn_path,path_trace]
 ring
theorem actual_curved_path(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(T:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j)(t:ℝ):
 physicalDensity (weylMetric g (scalarScale (-t) T)) x=
 physicalDensity g x-8*t*EinsteinHess (ric g x) (T.h x)+
 8*t^2*((box (T.h x))^2-hessNorm (T.h x)-mixedHess (T.d x) (ric g x))-
 8*t^3*(2*mixedHess (T.d x) (T.h x)+minkNorm (T.d x)*box (T.h x)):=by
 have H:EinsteinHess (ric g x) (schouten (scalarScale (-t) T) x)=
  t*EinsteinHess (ric g x) (T.h x)+t^2*mixedHess (T.d x) (ric g x):=
   Einstein_path (Matrix.of (ric g x)) T x t
 rw [actual_curved_Euler g hg hg2 _ x normal base sym mixed,path_euler,H]
 ring
def pathDensityIntegral(g:Metric)(T:Scalar4)(x:Vec):ℝ:=
 ∫t in (0:ℝ)..1,T.field x*physicalDensity (weylMetric g (scalarScale (-t) T)) x
/-- Integral of the genuine path polynomial, all curvature
coefficients evaluated in the original normal chart. -/
theorem physical_path_integral(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(T:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j):
 pathDensityIntegral g T x=
 T.field x*(physicalDensity g x-4*EinsteinHess (ric g x) (T.h x)+
 (8/3)*((box (T.h x))^2-hessNorm (T.h x)-mixedHess (T.d x) (ric g x))-
 4*mixedHess (T.d x) (T.h x)-2*minkNorm (T.d x)*box (T.h x)):=by
 let A:=T.field x*physicalDensity g x
 let B:= -8*T.field x*EinsteinHess (ric g x) (T.h x)
 let C:=8*T.field x*((box (T.h x))^2-hessNorm (T.h x)-mixedHess (T.d x) (ric g x))
 let D:= -8*T.field x*(2*mixedHess (T.d x) (T.h x)+minkNorm (T.d x)*box (T.h x))
 have E:(fun t:ℝ=>T.field x*physicalDensity (weylMetric g (scalarScale (-t) T)) x)=
  fun t=> A+B*t+C*t^2+D*t^3:=by
  funext t
  rw [actual_curved_path g hg hg2 T x normal base sym mixed]
  dsimp [A,B,C,D]
  ring
 unfold pathDensityIntegral
 rw [E]
 have I0:IntervalIntegrable (fun _ :ℝ=>A) volume 0 1:=continuous_const.intervalIntegrable ..
 have I1:IntervalIntegrable (fun t:ℝ=>B*t) volume 0 1:=(by fun_prop:Continuous (fun t:ℝ=>B*t)).intervalIntegrable ..
 have I2:IntervalIntegrable (fun t:ℝ=>C*t^2) volume 0 1:=(by fun_prop:Continuous (fun t:ℝ=>C*t^2)).intervalIntegrable ..
 have I3:IntervalIntegrable (fun t:ℝ=>D*t^3) volume 0 1:=(by fun_prop:Continuous (fun t:ℝ=>D*t^3)).intervalIntegrable ..
 rw [intervalIntegral.integral_add ((I0.add I1).add I2) I3,
  intervalIntegral.integral_add (I0.add I1) I2,intervalIntegral.integral_add I0 I1]
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 norm_num [integral_pow,integral_id]
 dsimp [A,B,C,D]
 ring
#print axioms Einstein_path
#print axioms actual_curved_path
#print axioms physical_path_integral
end AdS5CFT4.SUSY.CurvedWeyl
