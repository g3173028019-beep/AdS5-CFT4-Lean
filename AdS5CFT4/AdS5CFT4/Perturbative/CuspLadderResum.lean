import AdS5CFT4.Perturbative.CuspLadderMajorant
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Absolute all-rung summation on every finite rectangle,
and actual interchange through both original rung integrals.
This gives the exact Volterra equation for the summed
planar scalar ladders, not merely the formal derivative
of a diagrammatic geometric series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real MeasureTheory Set intervalIntegral Filter

def total(P:ℝ×ℝ→ℝ)(z:ℝ×ℝ):ℝ:=∑' n,ladder P n z

theorem bound_mono {M T S t s:ℝ}(m:0≤M)(T0:t∈Icc 0 T)(S0:s∈Icc 0 S)(n:ℕ):
    bound M n t s≤bound M n T S:=by
  have ht:0≤T:=T0.1.trans T0.2
  have hs:0≤S:=S0.1.trans S0.2
  have hu:0≤t:=T0.1
  have hv:0 ≤ s:=S0.1
  unfold bound
  exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ T0.1 T0.2 n) (by positivity))
    (pow_le_pow_left₀ S0.1 S0.2 n) (by positivity) (by positivity)

theorem total_continuousOn {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(t:0≤T)(s:0≤S):
    ContinuousOn (total P) (Icc 0 T×ˢ Icc 0 S):=by
  unfold total
  apply continuousOn_tsum (fun n=>(ladder_cont A n).continuousOn) (bound_summable m t s)
  intro n z Z
  obtain ⟨X,Y⟩:=Z
  have E:=rung_majorant A m H n z.1 z.2 X.1 Y.1
  rw [Real.norm_eq_abs,abs_of_nonneg E.1]
  exact E.2.trans (bound_mono m X Y n)

theorem interval_series {f:ℕ→ℝ→ℝ}{u:ℕ→ℝ}(U:Summable u)
    (A:∀n,Continuous (f n))(T:ℝ)(t:0≤T)
    (B:∀n x,x∈Icc 0 T→‖f n x‖≤u n):
    (∑' n,∫x in (0:ℝ)..T,f n x)=∫x in (0:ℝ)..T,∑' n,f n x:=by
  simp only [intervalIntegral.integral_of_le t]
  apply integral_tsum_of_summable_integral_norm
  · intro n;exact ((A n).intervalIntegrable 0 T).1
  · apply (U.mul_right T).of_nonneg_of_le
    · intro n;exact integral_nonneg (fun x=>norm_nonneg _)
    · intro n
      rw [←intervalIntegral.integral_of_le t]
      calc
        _≤∫x in (0:ℝ)..T,u n:=by
          exact intervalIntegral.integral_mono_on t
            ((A n).norm.intervalIntegrable _ _) intervalIntegrable_const (fun x X=>B n x X)
        _=_:=by simp [mul_comm]

theorem integrand_bound {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S u v:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(U:u∈Icc 0 T)(V:v∈Icc 0 S)(n:ℕ):
    ‖P (u,v)*ladder P n (u,v)‖≤M*bound M n T S:=by
  have J:=rung_majorant A m H n u v U.1 V.1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (H _).1 J.1)]
  exact mul_le_mul (H _).2 (J.2.trans (bound_mono m U V n)) J.1 m

theorem rung_series_inner {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S u:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(U:u∈Icc 0 T)(s:0≤S):
    (∑' n,∫v in (0:ℝ)..S,P (u,v)*ladder P n (u,v))=
      ∫v in (0:ℝ)..S,P (u,v)*total P (u,v):=by
  have C:∀n:ℕ,Continuous (fun v:ℝ=>P (u,v)*ladder P n (u,v)):=
    fun n=>(A.mul (ladder_cont A n)).comp (continuous_const.prodMk continuous_id)
  rw [interval_series ((bound_summable m (U.1.trans U.2) s).mul_left M) C S s
    (fun n v V=>integrand_bound A m H U V n)]
  unfold total
  apply intervalIntegral.integral_congr
  intro v V
  change (∑'n, P (u,v)*ladder P n (u,v)) = P (u,v)*(∑'n,ladder P n (u,v))
  rw [tsum_mul_left]

theorem outer_bound {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S u:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(U:u∈Icc 0 T)(s:0≤S)(n:ℕ):
    ‖∫v in (0:ℝ)..S,P (u,v)*ladder P n (u,v)‖≤(M*bound M n T S)*S:=by
  have C : Continuous (fun v:ℝ=>P (u,v)*ladder P n (u,v)):=
    (A.mul (ladder_cont A n)).comp (continuous_const.prodMk continuous_id)
  have J:∫v in (0:ℝ)..S,‖P (u,v)*ladder P n (u,v)‖ ≤
      ∫v in (0:ℝ)..S,M*bound M n T S:=
    intervalIntegral.integral_mono_on s (C.norm.intervalIntegrable _ _) intervalIntegrable_const
      (fun v V=>integrand_bound A m H U V n)
  exact (intervalIntegral.norm_integral_le_integral_norm s).trans
    (J.trans_eq (by simp [mul_comm];ring))

theorem rung_series_outer {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(t:0≤T)(s:0≤S):
    (∑' n,step P (ladder P n) (T,S))=step P (total P) (T,S):=by
  have C:∀n:ℕ,Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*ladder P n (u,v)):=by
    intro n
    apply continuous_parametric_intervalIntegral_of_continuous' (a₀:=0) (b₀:=S)
    exact A.mul (ladder_cont A n)
  unfold step
  rw [interval_series (((bound_summable m t s).mul_left M).mul_right S) C T t
    (fun n u U=>outer_bound A m H U s n)]
  apply intervalIntegral.integral_congr
  intro u U
  rw [uIcc_of_le t] at U
  exact rung_series_inner A m H U s

theorem actual_volterra {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(t:0≤T)(s:0≤S):
    total P (T,S)=1+step P (total P) (T,S):=by
  have J:=packet_summable A m H T S t s
  unfold total at *
  rw [J.tsum_eq_zero_add]
  change 1+∑' n,step P (ladder P n) (T,S)=_
  rw [rung_series_outer A m H t s]
  rfl

#print axioms total_continuousOn
#print axioms actual_volterra
end AdS5CFT4.Perturbative.CuspLadder
