import Mathlib.Analysis.Calculus.Deriv.Shift
import AdS5CFT4.Gauge.IIBShearTimeFrame
import AdS5CFT4.Gauge.IIBShearFullTensor
/-! # No discarded clock–radial interference in stationary retarded shear
The full sourced orthonormal curvature can have time-space/radial-space
off-diagonal entries. Reflection of a single time leg, on the *full*
Einstein + Weyl⁴ scalar, forbids terms first order in both the constant
clock source and any stationary radial deformation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringCartan BlackStringProduct BlackStringWeyl BlackR4Contraction
def parity10:Ten→ℝ | .inl i=>timeParity i | .inr _=>1
theorem parity10_sq (i):parity10 i^2=1:=by cases i <;>simp [parity10,time_sq]
def productR (L:ℝ) (q p dq dp:Fin 4→ℝ):Tensor Ten ℝ
 | .inl a,.inl b,.inl c,.inl d=>curv2 q p dq dp a b c d
 | .inr a,.inr b,.inr c,.inr d=>diagonal (fun i j:Fin 5=>if i=j then 0 else 1/L^2) a b c d
 | _,_,_,_=>0
theorem productR_reflect (L:ℝ) (q p dq dp:Fin 4→ℝ):productR L q (-p) dq (-dp)=refl parity10 (productR L q p dq dp):=by
  funext a b c d;cases a <;>cases b <;>cases c <;>cases d <;>simp [productR,refl,parity10,riem_reverse]
def sourcedR (L H r e z v d:ℝ):Tensor Ten ℝ:=productR L (qShift L H r e v) (clockSlope L H r z) (dShift L H r e v d) (dClock L H r z)
def sourceAction (L H r e z v d γ:ℝ):=scalar4 (sourcedR L H r e z v d)+γ*twiceW (Weyl4 10 (sourcedR L H r e z v d))/2
theorem actual_clock_even (L H r e z v d γ:ℝ):sourceAction L H r e (-z) v d γ=sourceAction L H r e z v d γ:=by
  have h:clockSlope L H r (-z)= -clockSlope L H r z:=by funext i;simp [clockSlope] <;>ring
  have k:dClock L H r (-z)= -dClock L H r z:=by funext i;simp [dClock] <;>ring
  unfold sourceAction sourcedR;rw [h,k,productR_reflect,scalar4_refl _ parity10_sq,weyl4_refl _ parity10_sq,quartic_reflection _ parity10_sq]
theorem staticR (L H r e v d:ℝ):sourcedR L H r e 0 v d=diagonal (metricR L H r e v d):=by
  have a:clockSlope L H r 0=0:=by funext i;simp [clockSlope] <;>ring
  have b:dClock L H r 0=0:=by funext i;simp [dClock] <;>ring
  have O (a b c:I):omega 0 a b c=0:=by cases a <;>cases b <;>cases c <;>simp [omega]
  have B (a b c:I):BlackStringCartan.bracket 0 a b c=0:=by cases a <;>cases b <;>cases c <;>simp [BlackStringCartan.bracket]
  unfold sourcedR;rw [a,b];funext i j k l;cases i <;>cases j <;>cases k <;>cases l
  case inl.inl.inl.inl a b c d =>
    change curv2 _ 0 _ 0 _ _ _ _=_
    simp only [curv2,Ω,bracket2,O,B,add_zero]
    change BlackStringCartan.curv _ _ _ _ _ _=_
    rw [BlackStringCartan.riemann];simp [diagonal,metricR]
  all_goals simp [productR,diagonal,metricR,sectionalR]
theorem static_actual (L H r e v d γ:ℝ):sourceAction L H r e 0 v d γ=Lagr γ (metricR L H r e v d):=by
  have z (i):metricR L H r e v d i i=0:=by cases i with
    | inl j=>cases j <;>simp [metricR,sectionK]
    | inr j=>simp [metricR,sectionalR]
  rw [sourceAction,staticR,scalar4_diagonal _ z,weyl4_diagonal _ _ z];rfl
theorem even_at_zero (f:ℝ→ℝ) (p:∀t,f (-t)=f t):deriv f 0=0:=by
  have e:(fun t=>f (-t))=f:=funext p
  have D:=deriv_comp_neg f (0:ℝ)
  rw [e,neg_zero] at D;linarith
theorem mixed_clock_radial (L H r v d γ:ℝ):
    deriv (fun e:ℝ=>deriv (fun t:ℝ=>sourceAction L H r e t v d γ) 0) 0=0:=by
  have z (e:ℝ):deriv (fun t:ℝ=>sourceAction L H r e t v d γ) 0=0:=even_at_zero _ (fun _=>actual_clock_even _ _ _ _ _ _ _ _)
  simp_rw [z];simp
#print axioms actual_clock_even
#print axioms static_actual
#print axioms mixed_clock_radial
end AdS5CFT4.Gauge.IIBShear
