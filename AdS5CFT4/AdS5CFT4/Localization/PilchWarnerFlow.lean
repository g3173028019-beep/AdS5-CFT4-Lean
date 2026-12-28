import AdS5CFT4.Localization.PilchWarnerRadial
import AdS5CFT4.Localization.PilchWarnerPotential
import Mathlib.Analysis.SpecialFunctions.Arcosh
/-! # Actual canonical two-scalar PW first-order solution
Use the physically selected γ=0 branch and its independently
derived p(c)>0. Let radius L=2/g, R=ρ²=p^(1/3), canonical
x=√6 log R, y=√2 arcosh c, warp
A=log(M)+log R−(1/2)log(c²−1).
Construct a true proper radial coordinate from dr/dc=
−L/[R²(c²−1)] and compute all three derivatives in that
nondegenerate radial chart. They exactly solve the independent
canonical superpotential BPS equations. No full ten-dimensional
uplift or new spherical-boundary solution is claimed.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerFlow
open PilchWarnerRadial PilchWarnerPotential

def root(c:ℝ):ℝ:=exp (log (p c)/3)
def x(c:ℝ):ℝ:=sqrt 6/3*log (p c)
def y(c:ℝ):ℝ:=sqrt 2*arcosh c
def warp(M c:ℝ):ℝ:=log M+log (p c)/3-log (c^2-1)/2
def rate(L c:ℝ):ℝ:= -(root c)^2*(c^2-1)/L
def radial(L c:ℝ):ℝ:=∫t in (2:ℝ)..c,(rate L t)⁻¹
def derivative(L:ℝ)(F:ℝ→ℝ)(c:ℝ):ℝ:=deriv F c/deriv (radial L) c

theorem root_pos(c:ℝ):0<root c:=exp_pos _
theorem cube {c:ℝ}(C:1<c):root c^3=p c:=by
  unfold root
  calc exp (log (p c)/3)^3=exp (log (p c)/3+log (p c)/3+log (p c)/3):=by rw [exp_add,exp_add];ring
    _=p c:=by rw [show log (p c)/3+log (p c)/3+log (p c)/3=log (p c) by ring,exp_log (positive C)]

theorem R_match(c:ℝ):R (x c)=root c:=by
  unfold R x root
  congr 1
  field_simp [show sqrt (6:ℝ)≠0 by positivity]

theorem y_match {c:ℝ}(C:1<c):
    cosh (y c/sqrt 2)=c ∧sinh (y c/sqrt 2)=sqrt (c^2-1):=by
  have H:y c/sqrt 2=arcosh c:=by unfold y;field_simp [show sqrt (2:ℝ)≠0 by positivity]
  rw [H,cosh_arcosh C.le,sinh_arcosh C.le]
  exact ⟨rfl,rfl⟩

theorem rate_neg {L c:ℝ}(L0:0<L)(C:1<c):rate L c<0:=by
  unfold rate
  have D:0<c^2-1:=by nlinarith [sq_nonneg (c-1)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (root_pos c))) D) L0

theorem x_jet {c:ℝ}(C:1<c):
    HasDerivAt x (sqrt 6/3*(2*(c*p c-1)/(c^2-1)/p c)) c:=by
  exact ((p_deriv C).log (positive C).ne').const_mul _

theorem y_jet {c:ℝ}(C:1<c):
    HasDerivAt y (sqrt 2/(sqrt (c^2-1))) c:=by
  have H:=(hasDerivAt_arcosh (show c∈Ioi (1:ℝ) from C)).const_mul (sqrt 2)
  unfold y
  simpa [div_eq_mul_inv] using H

theorem warp_jet(M:ℝ){c:ℝ}(C:1<c):
    HasDerivAt (warp M) (2*(c*p c-1)/(c^2-1)/p c/3-c/(c^2-1)) c:=by
  have D:0<c^2-1:=by nlinarith [sq_nonneg (c-1)]
  have H:=((((p_deriv C).log (positive C).ne').div_const 3).const_add (log M)).sub
    ((((hasDerivAt_id' c).pow 2).sub_const 1).log D.ne' |>.div_const 2)
  apply H.congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem rate_cont(L:ℝ){c:ℝ}(C:1<c):ContinuousAt (rate L) c:=by
  unfold rate root
  have P:=((p_deriv C).continuousAt.log (positive C).ne').div_const 3
  exact ((((continuous_exp.continuousAt.comp P).pow 2).neg).mul
    (((continuous_id.continuousAt (x:=c)).pow 2).sub continuousAt_const)).div_const L

theorem radial_jet {L c:ℝ}(L0:0<L)(C:1<c):
    HasDerivAt (radial L) (rate L c)⁻¹ c:=by
  have M:Measurable (fun t ↦(rate L t)⁻¹):=by unfold rate root p;fun_prop
  have I:IntervalIntegrable (fun t ↦(rate L t)⁻¹) volume 2 c:=by
    apply ContinuousOn.intervalIntegrable
    intro t T
    have P:1<t:=(lt_min (by norm_num) C).trans_le T.1
    exact ((rate_cont L P).inv₀ (rate_neg L0 P).ne).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I M.stronglyMeasurable.stronglyMeasurableAtFilter
    ((rate_cont L C).inv₀ (rate_neg L0 C).ne)

theorem original_derivative {L c:ℝ}(L0:0<L)(C:1<c)(F:ℝ→ℝ):
    derivative L F c=rate L c*deriv F c:=by
  unfold derivative
  rw [(radial_jet L0 C).deriv,div_inv_eq_mul,mul_comm]

theorem flow_x {L c:ℝ}(L0:0<L)(C:1<c):
    derivative L x c=Ux L (x c) (y c):=by
  rw [original_derivative L0 C,(x_jet C).deriv,Ux,R_match,(y_match C).1]
  unfold rate
  have P:=positive C
  have D:0<c^2-1:=by nlinarith [sq_nonneg (c-1)]
  have S:0<sqrt (6:ℝ):=by positivity
  rw [←cube C]
  field_simp [L0.ne',D.ne',S.ne',(root_pos c).ne']
  norm_num
  ring

theorem flow_y {L c:ℝ}(L0:0<L)(C:1<c):
    derivative L y c=Uy L (x c) (y c):=by
  rw [original_derivative L0 C,(y_jet C).deriv,Uy,R_match,(y_match C).2]
  unfold rate
  have D:0<c^2-1:=by nlinarith [sq_nonneg (c-1)]
  have S:0<sqrt (2:ℝ):=by positivity
  have T:0<sqrt (c^2-1):=sqrt_pos.2 D
  field_simp [L0.ne',S.ne',T.ne',(root_pos c).ne'] <;> norm_num [sq_sqrt D.le] <;> ring

theorem flow_warp {L c:ℝ}(L0:0<L)(C:1<c)(M:ℝ):
    derivative L (warp M) c= -U L (x c) (y c)/6:=by
  rw [original_derivative L0 C,(warp_jet M C).deriv,U,R_match,(y_match C).1]
  unfold rate
  have D:0<c^2-1:=by nlinarith [sq_nonneg (c-1)]
  rw [←cube C]
  field_simp [L0.ne',D.ne',(root_pos c).ne'] <;>ring

#print axioms radial_jet
#print axioms flow_x
#print axioms flow_y
#print axioms flow_warp
end AdS5CFT4.Localization.PilchWarnerFlow
