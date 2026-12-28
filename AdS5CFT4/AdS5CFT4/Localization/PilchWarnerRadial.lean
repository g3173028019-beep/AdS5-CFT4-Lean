import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! # Actual zero-temperature Pilch–Warner radial solution
For the physical γ=0 branch, c=cosh(2χ)>1, the N=2* flow has
p=ρ⁶=c+(c²−1)/2 log((c−1)/(c+1)).
Derive the exact ODE p'=2(cp−1)/(c²−1) of this actual function.
Its positivity is not assumed: identify it with a positive
compact real integral, whose IR scaling and UV limit can then
be controlled without cancellation of two divergent terms.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerRadial

def p(c:ℝ):ℝ:=c+(c^2-1)/2*log ((c-1)/(c+1))
def gammaP(γ c:ℝ):ℝ:=p c+γ*(c^2-1)

theorem p_deriv {c:ℝ}(C:1<c):HasDerivAt p (2*(c*p c-1)/(c^2-1)) c:=by
  have A:c+1≠0:=by linarith
  have B:c-1≠0:=by linarith
  have F:=((((hasDerivAt_id' c).sub_const 1).div ((hasDerivAt_id' c).add_const 1) A).log (div_ne_zero B A))
  have G:=(((((hasDerivAt_id' c).pow 2).sub_const 1).div_const 2).mul F)
  have H:=(hasDerivAt_id' c).add G
  apply H.congr_deriv
  try simp only [Pi.pow_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  unfold p
  have D:c^2-1≠0:=by nlinarith [sq_nonneg (c-1)]
  field_simp [A,B,D] <;>ring

theorem gamma_deriv(γ:ℝ){c:ℝ}(C:1<c):
    HasDerivAt (gammaP γ) (2*(c*gammaP γ c-1)/(c^2-1)) c:=by
  have H:=(p_deriv C).add ((((hasDerivAt_id' c).pow 2).sub_const 1).const_mul γ)
  apply H.congr_deriv
  try simp only [Pi.pow_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  unfold gammaP
  field_simp [show c^2-1≠0 by nlinarith [sq_nonneg (c-1)]] <;>ring

def rational(c t:ℝ):ℝ:=c*(1-t^2)/(c^2-t^2)
def antiderivative(c t:ℝ):ℝ:=log ((c+t)/(c-t))/2

theorem gap_pos {c t:ℝ}(C:1<c)(T:t∈Icc (0:ℝ) 1):0<c^2-t^2:=by
  exact sub_pos.mpr ((sq_lt_sq₀ T.1 (by linarith)).2 (T.2.trans_lt C))

theorem antiderivD {c t:ℝ}(C:1<c)(T:t∈Icc (0:ℝ) 1):
    HasDerivAt (antiderivative c) (c/(c^2-t^2)) t:=by
  have A:c+t≠0:=by linarith [T.1]
  have B:c-t≠0:=by linarith [T.2]
  have H:=((((hasDerivAt_id' t).const_add c).div ((hasDerivAt_id' t).const_sub c) B).log (div_ne_zero A B)).div_const 2
  apply H.congr_deriv
  simp only [Pi.div_apply,id_eq]
  field_simp [A,B,(gap_pos C T).ne'] <;>ring

theorem rational_cont {c:ℝ}(C:1<c):ContinuousOn (rational c) (Icc (0:ℝ) 1):=by
  unfold rational
  fun_prop (disch:=intro t T;exact (gap_pos C T).ne')

theorem actual_integral {c:ℝ}(C:1<c):
    (∫t in (0:ℝ)..1,rational c t)=p c:=by
  have H:ContinuousOn (fun t:ℝ ↦c/(c^2-t^2)) (Icc (0:ℝ) 1):=by
    fun_prop (disch:=intro t T;exact (gap_pos C T).ne')
  have A:(∫t in (0:ℝ)..1,c/(c^2-t^2))=antiderivative c 1-antiderivative c 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le zero_le_one]
      exact fun t T ↦antiderivD C T
    · exact H.intervalIntegrable_of_Icc zero_le_one
  have F(t:ℝ)(T:t∈Icc (0:ℝ) 1):
      rational c t=c-(c^2-1)*(c/(c^2-t^2)):=by
    unfold rational
    field_simp [(gap_pos C T).ne'] <;>ring
  calc
    _=∫t in (0:ℝ)..1,c-(c^2-1)*(c/(c^2-t^2)):=by
      apply intervalIntegral.integral_congr
      intro t T
      rw [uIcc_of_le zero_le_one] at T
      exact F t T
    _=_:=by
      rw [intervalIntegral.integral_sub intervalIntegrable_const ((H.intervalIntegrable_of_Icc zero_le_one).const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,A]
      unfold p antiderivative
      have K:c≠0:=by linarith
      rw [add_zero,sub_zero,div_self K,log_one,zero_div,sub_zero]
      rw [show (c+1)/(c-1)=((c-1)/(c+1))⁻¹ by field_simp,log_inv]
      ring

theorem lower {c:ℝ}(C:1<c):2/(3*c)≤p c:=by
  have H:Continuous (fun t:ℝ ↦(1-t^2)/c):=by fun_prop
  have A:(∫t in (0:ℝ)..1,(1-t^2)/c)≤∫t in (0:ℝ)..1,rational c t:=by
    apply intervalIntegral.integral_mono_on zero_le_one (H.intervalIntegrable _ _) ((rational_cont C).intervalIntegrable_of_Icc zero_le_one)
    intro t T
    unfold rational
    have c0:0<c:=by linarith
    have T0:0≤1-t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (add_nonneg zero_le_one T.1)]
    apply (div_le_div_iff₀ c0 (gap_pos C T)).2
    nlinarith only [mul_nonneg T0 (sq_nonneg t)]
  have E:(∫t in (0:ℝ)..1,(1-t^2)/c)=2/(3*c):=by
    have I:IntervalIntegrable (fun t:ℝ ↦t^2) volume 0 1:=(continuous_id.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const I,
      intervalIntegral.integral_const,integral_pow]
    norm_num
    ring
  rw [E,actual_integral C] at A
  exact A

theorem positive {c:ℝ}(C:1<c):0<p c:=
  (div_pos (by norm_num) (mul_pos (by norm_num) (by linarith))).trans_le (lower C)

#print axioms p_deriv
#print axioms actual_integral
#print axioms positive
end AdS5CFT4.Localization.PilchWarnerRadial
