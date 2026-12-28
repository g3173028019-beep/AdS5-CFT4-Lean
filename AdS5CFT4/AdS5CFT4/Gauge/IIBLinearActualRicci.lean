import AdS5CFT4.Gauge.IIBLinearNormalRicci
/-! Lift the local normal-metric Ricci jet to the original coordinate
Ricci of genuine metric fields. For a differentiable one-parameter
linear perturbation of two C² coordinate fields, actual first and
second derivatives are linear in the amplitude; local inverse exists
near zero. Thus linearRicci is the derivative of the original
coordinate Ricci, not a free algebraic coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real Filter
open scoped Topology BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def Smooth1(g:Coord ι→Mat ι):Prop:=
  ∀x a i j,DifferentiableAt ℝ (fun t=>g (shift x a t) i j) 0
def Smooth2(g:Coord ι→Mat ι):Prop:=
  ∀x a b i j,DifferentiableAt ℝ (fun t=>metricPart g (shift x a t) b i j) 0

def perturb(g h:Coord ι→Mat ι)(t:ℝ):Coord ι→Mat ι:=fun x=>g x+t•h x

theorem metricPart_linear {g h:Coord ι→Mat ι}(hg:Smooth1 g)(hh:Smooth1 h)(t:ℝ)(x:Coord ι)(a:ι):
    metricPart (perturb g h t) x a=metricPart g x a+t•metricPart h x a:=by
  ext i j
  change deriv (fun s=>g (shift x a s) i j+t*h (shift x a s) i j) 0=_
  exact ((hg x a i j).hasDerivAt.fun_add ((hh x a i j).hasDerivAt.const_mul t)).deriv

theorem metricSecond_linear {g h:Coord ι→Mat ι}
    (hg:Smooth1 g)(hh:Smooth1 h)(hg2:Smooth2 g)(hh2:Smooth2 h)(t:ℝ)(x:Coord ι)(a b:ι):
    metricSecond (perturb g h t) x a b=metricSecond g x a b+t•metricSecond h x a b:=by
  ext i j
  unfold metricSecond
  simp_rw [metricPart_linear hg hh]
  change deriv (fun s=>metricPart g (shift x a s) b i j+t*metricPart h (shift x a s) b i j) 0=_
  exact ((hg2 x a b i j).hasDerivAt.fun_add ((hh2 x a b i j).hasDerivAt.const_mul t)).deriv

theorem perturb_smooth1 {g h:Coord ι→Mat ι}(hg:Smooth1 g)(hh:Smooth1 h)(t:ℝ):
    Smooth1 (perturb g h t):=by
  intro x a i j
  exact (hg x a i j).add ((hh x a i j).const_mul t)

theorem perturb_smooth2 {g h:Coord ι→Mat ι}
    (hg:Smooth1 g)(hh:Smooth1 h)(hg2:Smooth2 g)(hh2:Smooth2 h)(t:ℝ):
    Smooth2 (perturb g h t):=by
  intro x a b i j
  simp_rw [metricPart_linear hg hh]
  exact (hg2 x a b i j).add ((hh2 x a b i j).const_mul t)

theorem actual_normal_Ricci_linearization {g h:Coord ι→Mat ι}
    (hg:Smooth1 g)(hh:Smooth1 h)(hg2:Smooth2 g)(hh2:Smooth2 h)
    (x:Coord ι)(gn:(g x).det≠0)(normal:metricPart g x=0)(i j:ι):
    HasDerivAt (fun t=>coordinateRicci (perturb g h t) x i j)
      (linearRicci (g x) (h x) (metricSecond g x) (metricSecond h x) i j) 0:=by
  have D:Continuous (fun t:ℝ=>perturb g h t x):=by
    unfold perturb
    fun_prop
  have C:ContinuousAt (fun t:ℝ=>(perturb g h t x).det) 0:=D.matrix_det.continuousAt
  have N:∀ᶠ t:ℝ in 𝓝 0,(perturb g h t x).det≠0:=
    C.eventually_ne (by simpa [perturb] using gn)
  apply (normal_actual_Ricci_variation (g x) (h x) (metricPart h x)
    (metricSecond g x) (metricSecond h x) gn i j).congr_of_eventuallyEq
  filter_upwards [N] with t ht
  rw [actual_Ricci_jet _ x i j (perturb_smooth1 hg hh t x) ht (perturb_smooth2 hg hh hg2 hh2 t x)]
  have A:metricPart (perturb g h t) x=Dpath (metricPart h x) t:=by
    funext a
    rw [metricPart_linear hg hh,normal,Pi.zero_apply,zero_add]
    rfl
  have B:metricSecond (perturb g h t) x=Epath (metricSecond g x) (metricSecond h x) t:=by
    funext a b
    rw [metricSecond_linear hg hh hg2 hh2];rfl
  rw [A,B]
  rfl

#print axioms metricPart_linear
#print axioms metricSecond_linear
#print axioms actual_normal_Ricci_linearization
end AdS5CFT4.Gauge.IIBLinear
