import AdS5CFT4.Gauge.JPLeadingScaling
import AdS5CFT4.Gauge.JPLeadingIdeal
/-! Continuity of the original coordinate curvature in the true
local scaling chart follows from jointly continuous metric 2-jets
and nondegenerate frozen metric. This explicitly certifies the
order of limits at each fixed exterior x, without a uniform
near-horizon convergence assertion. Standard coordinate Riemann
identity from the Levi-Civita Christoffel connection is the math
input; the diagonal curvature at ε=0 was independently checked in
the actual orthonormal frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Finset Filter Set
open scoped Topology BigOperators
def chartDiag(s:ℝ)(p:C):I→ℝ
 | none=>(1/(4*p.2.2))^2
 | some i=>sign (some i)*moveFactor s p i
def chartMetric(s:ℝ)(p:C)(a b:I):ℝ:=if a=b then chartDiag s p a else 0
def dir:I→C
 | none=>(0,0,1)
 | some i=>if i=0 then (0,1,0) else (0,0,0)
def first(s:ℝ)(p:C)(k a b:I):ℝ:=fderiv ℝ (fun y=>chartMetric s y a b) p (dir k)
def second(s:ℝ)(p:C)(l k a b:I):ℝ:=fderiv ℝ (fderiv ℝ (fun y=>chartMetric s y a b)) p (dir l) (dir k)
def lowerGamma(s:ℝ)(p:C)(a b c:I):ℝ:=(first s p b a c+first s p c a b-first s p a b c)/2
def coordinateR(s:ℝ)(p:C)(a b c d:I):ℝ:=
    (second s p b c a d+second s p a d b c-second s p b d a c-second s p a c b d)/2+
    ∑j:I,(lowerGamma s p j a d*lowerGamma s p j b c-lowerGamma s p j a c*lowerGamma s p j b d)/chartDiag s p j
def coordinateK(s:ℝ)(p:C):ℝ:=∑a:I,∑b:I,∑c:I,∑d:I,
  (coordinateR s p a b c d)^2/(chartDiag s p a*chartDiag s p b*chartDiag s p c*chartDiag s p d)
theorem actual_chart_freeze(s t x:ℝ)(a b:I):chartMetric s (0,t,x) a b=metric s x a b:=by
  unfold chartMetric metric
  split_ifs with h
  · subst b
    cases a <;>simp [chartDiag,coframe,sign,moving_at_zero]
  · rfl
theorem chartDiag_C2 {s t x:ℝ}(xp:0<x)(x1:x<1)(a:I):
    ContDiffAt ℝ 2 (fun p=>chartDiag s p a) (0,t,x):=by
  cases a with
  | none=>unfold chartDiag;fun_prop (disch:=change 4*x≠0;positivity)
  | some i=>unfold chartDiag;exact contDiffAt_const.mul (moving_C2 (s:=s) (t:=t) xp x1 i)
theorem chartDiag_nonzero {s t x:ℝ}(xp:0<x)(a:I):chartDiag s (0,t,x) a≠0:=by
  cases a with
  | none=>unfold chartDiag;positivity
  | some i=>
    simp only [chartDiag]
    rw [moving_at_zero]
    exact mul_ne_zero (by simp only [sign,eta];split_ifs <;>norm_num) (pow_ne_zero _ (frameScale_pos s x i).ne')
theorem chartMetric_C2 {s t x:ℝ}(xp:0<x)(x1:x<1)(a b:I):
    ContDiffAt ℝ 2 (fun p=>chartMetric s p a b) (0,t,x):=by
  unfold chartMetric
  split_ifs <;>first | exact chartDiag_C2 xp x1 a | exact contDiffAt_const
theorem first_cont {s t x:ℝ}(xp:0<x)(x1:x<1)(k a b:I):ContinuousAt (fun p=>first s p k a b) (0,t,x):=
  ((chartMetric_C2 xp x1 a b).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
theorem second_cont {s t x:ℝ}(xp:0<x)(x1:x<1)(l k a b:I):ContinuousAt (fun p=>second s p l k a b) (0,t,x):=
  ((((chartMetric_C2 xp x1 a b).fderiv_right (m:=1) (by decide)).continuousAt_fderiv (by decide)).clm_apply continuousAt_const).clm_apply continuousAt_const
theorem gamma_cont {s t x:ℝ}(xp:0<x)(x1:x<1)(a b c:I):ContinuousAt (fun p=>lowerGamma s p a b c) (0,t,x):=by
  unfold lowerGamma
  exact (((first_cont xp x1 b a c).add (first_cont xp x1 c a b)).sub (first_cont xp x1 a b c)).div_const 2
theorem R_cont {s t x:ℝ}(xp:0<x)(x1:x<1)(a b c d:I):ContinuousAt (fun p=>coordinateR s p a b c d) (0,t,x):=by
  unfold coordinateR
  apply ((((second_cont xp x1 b c a d).add (second_cont xp x1 a d b c)).sub (second_cont xp x1 b d a c)).sub (second_cont xp x1 a c b d)).div_const 2 |>.add
  apply tendsto_finsetSum _
  intro j _
  exact (((gamma_cont xp x1 j a d).mul (gamma_cont xp x1 j b c)).sub ((gamma_cont xp x1 j a c).mul (gamma_cont xp x1 j b d))).div
    ((chartDiag_C2 xp x1 j).continuousAt) (chartDiag_nonzero xp j)
theorem actual_curvature_cont {s t x:ℝ}(xp:0<x)(x1:x<1):
    ContinuousAt (coordinateK s) (0,t,x):=by
  unfold coordinateK
  apply tendsto_finsetSum _
  intro a _
  apply tendsto_finsetSum _
  intro b _
  apply tendsto_finsetSum _
  intro c _
  apply tendsto_finsetSum _
  intro d _
  have A(i:I):ContinuousAt (fun p=>chartDiag s p i) (0,t,x):=(chartDiag_C2 xp x1 i).continuousAt
  have N(i:I):chartDiag s (0,t,x) i≠0:=chartDiag_nonzero xp i
  exact ((R_cont xp x1 a b c d).pow 2).div (((A a).mul (A b)).mul (A c) |>.mul (A d))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (N a) (N b)) (N c)) (N d))
theorem ordered_curvature_limit {s t x:ℝ}(xp:0<x)(x1:x<1)(s4:s<4):
    Tendsto (fun τ=>coordinateK s (slow s τ,t,x)) atTop (𝓝 (coordinateK s (0,t,x))):=
  (actual_curvature_cont xp x1).tendsto.comp ((slow_tends_zero s4).prodMk_nhds tendsto_const_nhds)
#print axioms actual_chart_freeze
#print axioms actual_curvature_cont
#print axioms ordered_curvature_limit
end AdS5CFT4.Gauge.JP
