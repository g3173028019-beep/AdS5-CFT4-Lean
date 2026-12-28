import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! # Actual codimension-three angular Rodrigues functional
We use x=(1+cos θ)/2, the uniform normalized angular marginal of
a fixed-axis invariant function on S². The endpoint-flat polynomial
x^s(1−x)^s supplies a genuine measured high-spin projector.
No formal truncation of an infinite defect OPE is used here. -/
noncomputable section
open Polynomial Set MeasureTheory
open scoped Interval
namespace AdS5CFT4.Localization.UnequalDefect

def qPoly(s:ℕ):ℝ[X]:=X^s*(1-X)^s
def qDiff(s j:ℕ)(x:ℝ):ℝ:=(derivative^[j] (qPoly s)).eval x
def angP(s:ℕ)(x:ℝ):ℝ:=(-1)^s/(s.factorial:ℝ)*qDiff s s x

lemma q_zero(s:ℕ)(x:ℝ):qDiff s 0 x=x^s*(1-x)^s:=by
  simp [qDiff,qPoly]

lemma qDiff_cont(s j:ℕ):Continuous (qDiff s j):=Polynomial.continuous (derivative^[j] (qPoly s))
lemma qDiff_deriv(s j:ℕ)(x:ℝ):HasDerivAt (qDiff s j) (qDiff s (j+1) x) x:=by
  unfold qDiff
  rw [Function.iterate_succ_apply']
  exact (derivative^[j] (qPoly s)).hasDerivAt x

lemma q_left {s j:ℕ}(J:j<s):qDiff s j 0=0:=by
  have H:(X:ℝ[X])^s ∣ qPoly s:=dvd_mul_right _ _
  obtain ⟨p,P⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd j H
  unfold qDiff
  rw [P,eval_mul,eval_pow,eval_X,zero_pow (by omega : s-j≠0),zero_mul]

lemma q_right {s j:ℕ}(J:j<s):qDiff s j 1=0:=by
  have H:(1-X:ℝ[X])^s ∣ qPoly s:=dvd_mul_left _ _
  obtain ⟨p,P⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd j H
  unfold qDiff
  rw [P,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow (by omega : s-j≠0),zero_mul]

lemma transfer_one (s j:ℕ)(J:j<s)(u du:ℝ→ℝ)
    (U:ContinuousOn u (Icc 0 1))(V:ContinuousOn du (Icc 0 1))
    (A:∀x∈Ioo (0:ℝ) 1,HasDerivAt u (du x) x):
    (∫x in (0:ℝ)..1,u x*qDiff s (j+1) x)=
      -(∫x in (0:ℝ)..1,du x*qDiff s j x):=by
  have C:ContinuousOn u [[(0:ℝ),1]]:=by simpa [uIcc_of_le zero_le_one] using U
  have E:ContinuousOn du [[(0:ℝ),1]]:=by simpa [uIcc_of_le zero_le_one] using V
  have H:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt C (qDiff_cont s j).continuousOn
    (fun x hx=>A x (by simpa using hx)) (fun x _=>qDiff_deriv s j x)
    E.intervalIntegrable ((qDiff_cont s (j+1)).intervalIntegrable 0 1)
  rw [H,q_left J,q_right J,mul_zero,mul_zero,sub_self,zero_sub]

theorem transfer_all (s n m:ℕ)(H:n≤s)(u:ℕ→ℝ→ℝ)
    (U:∀k,ContinuousOn (u k) (Icc 0 1))
    (V:∀k x, x∈Ioo (0:ℝ) 1→HasDerivAt (u k) (u (k+1) x) x):
    (∫x in (0:ℝ)..1,u m x*qDiff s n x)=
      (-1:ℝ)^n*(∫x in (0:ℝ)..1,u (m+n) x*qDiff s 0 x):=by
  induction n generalizing m with
  | zero=>simp
  | succ n ih=>
    rw [transfer_one s n (by omega) _ _ (U m) (U (m+1)) (fun x X=>V m x X)]
    rw [ih (m+1) (by omega),pow_succ,show m+1+n=m+(n+1) by omega]
    ring

theorem measured_transfer (s:ℕ)(u:ℕ→ℝ→ℝ)
    (U:∀k,ContinuousOn (u k) (Icc 0 1))
    (V:∀k x, x∈Ioo (0:ℝ) 1→HasDerivAt (u k) (u (k+1) x) x):
    (∫x in (0:ℝ)..1,angP s x*u 0 x)=
      (1/(s.factorial:ℝ))*(∫x in (0:ℝ)..1,u s x*(x^s*(1-x)^s)) :=by
  have Z:(s.factorial:ℝ)≠0:=by positivity
  simp_rw [angP,show ∀x:ℝ, ((-1:ℝ)^s/(s.factorial:ℝ)*qDiff s s x)*u 0 x=
    (-1)^s/(s.factorial:ℝ)*(u 0 x*qDiff s s x) by intro x;ring]
  rw [intervalIntegral.integral_const_mul,transfer_all s s 0 le_rfl u U V]
  simp_rw [Nat.zero_add,q_zero]
  field_simp [Z]
  rw [←pow_mul,show s*2=2*s by omega,pow_mul]
  norm_num

#print axioms measured_transfer
end AdS5CFT4.Localization.UnequalDefect
