import AdS5CFT4.Gauge.SphereTensorVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Genuine high-temperature global BVP by a bounded real Volterra
operator: a=H²/L²>2, horizon-normalized profile P(0)=1.
A true contraction on C([0,1]), preserving positive functions,
constructs the exterior and UV endpoint simultaneously. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
def liftDeriv(a:ℝ)(f:Space)(x:ℝ):ℝ:=derivOp a f (clip x)
theorem lift_cont {a:ℝ}(ha:0<a)(f:Space):Continuous (liftDeriv a f):=
  (derivOp_cont ha f).comp clipC
def primitive(a:ℝ)(f:Space)(x:ℝ):ℝ:=1+∫t in (0:ℝ)..x,liftDeriv a f t
theorem primitive_cont {a:ℝ}(ha:0<a)(f:Space):Continuous (primitive a f):=
  continuous_const.add (intervalIntegral.continuous_primitive (fun x y=>(lift_cont ha f).intervalIntegrable x y) 0)
def affine(a:ℝ)(ha:0<a)(f:Space):Space where
  toFun x:=primitive a f x
  continuous_toFun:=(primitive_cont ha f).comp continuous_subtypeVal
theorem primitive_jet {a:ℝ}(ha:0<a)(f:Space)(x:ℝ):
    HasDerivAt (primitive a f) (liftDeriv a f x) x:=by
  have C:=lift_cont ha f
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 x)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add 1
theorem affine_diff {a:ℝ}(ha:0<a)(f g:Space):‖affine a ha f-affine a ha g‖≤2/a*‖f-g‖:=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))).mpr
  intro x
  change ‖(1+∫t in (0:ℝ)..(x:ℝ),liftDeriv a f t)-(1+∫t in (0:ℝ)..(x:ℝ),liftDeriv a g t)‖≤_
  rw [show (1+∫t in (0:ℝ)..(x:ℝ),liftDeriv a f t)-(1+∫t in (0:ℝ)..(x:ℝ),liftDeriv a g t)=
    (∫t in (0:ℝ)..(x:ℝ),liftDeriv a (f-g) t) by
      unfold liftDeriv
      simp_rw [derivOp_sub]
      have A:IntervalIntegrable (fun t=>derivOp a f (clip t)) volume 0 x:=(lift_cont ha f).intervalIntegrable _ _
      have B:IntervalIntegrable (fun t=>derivOp a g (clip t)) volume 0 x:=(lift_cont ha g).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub A B]
      ring]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(x:ℝ))
    (fun t _=>derivOp_bound ha (f-g) (clip t))
  simp only [sub_zero,abs_of_nonneg x.property.1] at H
  exact H.trans (by
    have P:=mul_le_mul_of_nonneg_left x.property.2 (show 0≤2/a*‖f-g‖ by positivity)
    simpa [mul_comm,mul_left_comm,mul_assoc] using P)
def K(a:ℝ)(ha:0<a):ℝ≥0:=⟨2/a,by positivity⟩
theorem contract {a:ℝ}(H:2<a):ContractingWith (K a (by linarith)) (affine a (by linarith)):=by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change 2/a<1
    exact (div_lt_one (by linarith)).2 H
  · intro f g
    rw [dist_eq_norm,dist_eq_norm]
    exact affine_diff (by linarith) f g
def sol(a:ℝ)(h:2<a):Space:=(contract h).fixedPoint
theorem fixed {a:ℝ}(h:2<a):affine a (by linarith) (sol a h)=sol a h:=(contract h).fixedPoint_isFixedPt
theorem affine_ge_one {a:ℝ}(ha:0<a)(f:Space)(hf:∀x,1≤f x)(x:Seg):
    1≤affine a ha f x:=by
  change 1≤1+∫t in (0:ℝ)..(x:ℝ),liftDeriv a f t
  have N:0≤∫t in (0:ℝ)..(x:ℝ),liftDeriv a f t:=by
    apply intervalIntegral.integral_nonneg x.property.1
    intro t _
    exact mul_nonneg (coef_pos ha _).le (le_trans zero_le_one (avg_ge_one f hf (clip t)))
  linarith
theorem sol_positive {a:ℝ}(h:2<a)(x:Seg):1≤sol a h x:=by
  have J:∀n:ℕ,∀x:Seg,1≤((affine a (by linarith))^[n] (1:Space)) x:=by
    intro n
    induction n with
    | zero=>intro x;simp
    | succ n ih=>rw [Function.iterate_succ_apply'];exact affine_ge_one (by linarith) _ ih
  have L:=((continuous_eval_const x).tendsto (sol a h)).comp ((contract h).tendsto_iterate_fixedPoint (1:Space))
  exact ge_of_tendsto L (Eventually.of_forall (fun n=>J n x))
def zeroX:Seg:=⟨0,by norm_num⟩
def oneX:Seg:=⟨1,by norm_num⟩
theorem sol_horizon {a:ℝ}(h:2<a):sol a h zeroX=1:=by
  have E:=congrArg (fun f:Space=>f zeroX) (fixed h)
  change (1+∫t in (0:ℝ)..0,liftDeriv a (sol a h) t)=sol a h zeroX at E
  simpa using E.symm
theorem sol_UV_gt_one {a:ℝ}(h:2<a):1+2/(2*a+1)≤sol a h oneX:=by
  have E:=congrArg (fun f:Space=>f oneX) (fixed h)
  change (1+∫t in (0:ℝ)..1,liftDeriv a (sol a h) t)=sol a h oneX at E
  have P (t:ℝ):2/(2*a+1)≤liftDeriv a (sol a h) t:=by
    have T:0<a:=by linarith
    have A:=avg_ge_one (sol a h) (sol_positive h) (clip t)
    have C:2/(2*a+1)≤coef a (clip t):=by
      unfold coef
      have Z:0≤1-(clip t:ℝ):=sub_nonneg.mpr (clip t).property.2
      have Q:(1-(clip t:ℝ))*(a+1)≤1*(a+1):=mul_le_mul_of_nonneg_right (by linarith [(clip t).property.1]) (by linarith)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    change _≤coef a (clip t)*avg (sol a h) (clip t)
    exact C.trans (by simpa using mul_le_mul_of_nonneg_left A (coef_pos T _).le)
  have I:=intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c:=(2/(2*a+1))))
    ((lift_cont (by linarith) (sol a h)).intervalIntegrable (μ:=volume) 0 1) (fun t _=>P t)
  rw [←E]
  simpa using add_le_add_left I 1
def normalized(a:ℝ)(h:2<a)(x:Seg):ℝ:=sol a h x/sol a h oneX
theorem normalized_response {a:ℝ}(h:2<a):
    normalized a h oneX=1 ∧ 0<normalized a h zeroX ∧ normalized a h zeroX<1:=by
  have V:1<sol a h oneX:=by
    have P:=sol_UV_gt_one h
    have Q:0<2/(2*a+1):=by positivity
    linarith
  unfold normalized
  rw [sol_horizon h]
  refine ⟨div_self (by linarith),by positivity,?_⟩
  exact (div_lt_one (by linarith)).2 V
#print axioms contract
#print axioms sol_positive
#print axioms normalized_response
end AdS5CFT4.Gauge.SphereTensor
