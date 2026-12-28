import AdS5CFT4.Localization.MacdonaldElectricMoment
import AdS5CFT4.Localization.MacdonaldElectricCircle
import AdS5CFT4.Localization.MacdonaldLineSecondEval
/-! # Measured electric Wilson norms and magnetic return on finite-product locus
The independent circle moment solution uses the original Laurent
weight; the two magnetic coefficients were obtained from actual
rational difference compositions, not from this electric result.
-/
open LaurentPolynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
def f1(q t:ℝ):ℝ:= -(1+q)*(1-t)/(1-q*t)
def f2(q t:ℝ):ℝ:= -(1+q^2)*(1-t)/(1-q^2*t)*(1+f1 q t)
def fundamentalNorm(q t:ℝ):ℝ:=(1-q)*(1+t)/(1-q*t)
theorem first_scalar(q t:ℝ)(hq:q≠0):
    1+t-(t*q+q⁻¹)= -(1-q)*(1-q*t)/q:=by field_simp [hq];ring
theorem first_moment_measured{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    momentCT q m 1=f1 q (q^(m+1))*vacuumCT q m:=by
  let t:=q^(m+1)
  have t0:0<t:=by dsimp [t];positivity
  have t1:t<1:=pow_lt_one₀ hq.le hq1 (by omega)
  have H:1-q*t≠0:=(sub_pos.mpr (show q*t<1 by nlinarith)).ne'
  have J:1-q≠0:=sub_ne_zero.mpr hq1.ne'
  have E:=first_recurrence q hq.ne' m
  change (1+t-(t*q+q⁻¹))*momentCT q m 1=(t-1)*(q-q⁻¹)*vacuumCT q m at E
  rw [first_scalar q t hq.ne'] at E
  have F:-(1-q)*(1-q*t)/q≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr J) H) hq.ne'
  apply (mul_right_inj' F).mp
  rw [E]
  have L(q t V:ℝ)(hq:q≠0)(H:1-q*t≠0):
      (t-1)*(q-q⁻¹)*V= (-(1-q)*(1-q*t)/q)*(f1 q t*V):=by
    have H':1-t*q≠0:=by simpa [mul_comm] using H
    unfold f1;field_simp [hq,H,H'] <;> ring
  exact L q t _ hq.ne' H
theorem second_scalar(q t:ℝ)(hq:q≠0):
    1+t-(t*q^2+(q⁻¹)^2)= -(1-q^2)*(1-q^2*t)/(q^2):=by field_simp [hq];ring
theorem second_moment_measured{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    momentCT q m 2=f2 q (q^(m+1))*vacuumCT q m:=by
  let t:=q^(m+1)
  have t0:0<t:=by dsimp [t];positivity
  have t1:t<1:=pow_lt_one₀ hq.le hq1 (by omega)
  have Q:q^2<1:=pow_lt_one₀ hq.le hq1 (by norm_num)
  have H:1-q^2*t≠0:=(sub_pos.mpr (show q^2*t<1 by nlinarith)).ne'
  have J:1-q^2≠0:=sub_ne_zero.mpr Q.ne'
  have E:=second_recurrence q hq.ne' m
  change (1+t-(t*q^2+(q⁻¹)^2))*momentCT q m 2=(t-1)*(q^2-(q⁻¹)^2)*(momentCT q m 1+vacuumCT q m) at E
  rw [second_scalar q t hq.ne',first_moment_measured hq hq1] at E
  have F:-(1-q^2)*(1-q^2*t)/q^2≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr J) H) (pow_ne_zero _ hq.ne')
  apply (mul_right_inj' F).mp
  rw [E]
  have L(q t V:ℝ)(hq:q≠0)(H:1-q^2*t≠0):
      (t-1)*(q^2-(q⁻¹)^2)*(f1 q t*V+V)= (-(1-q^2)*(1-q^2*t)/q^2)*(f2 q t*V):=by
    have H':1-t*q^2≠0:=by simpa [mul_comm] using H
    unfold f2;field_simp [hq,H,H'] <;> ring
  exact L q t _ hq.ne' H
def wilsonOnePoly:LP:=C 2+fMode 1
def wilsonTwoPoly:LP:=C 3+C 2*fMode 1+fMode 2
def measured1(q:ℝ)(m:ℕ):ℝ:=(compactWeight q (m+1)*wilsonOnePoly).coeff 0/vacuumCT q m
def measured2(q:ℝ)(m:ℕ):ℝ:=(compactWeight q (m+1)*wilsonTwoPoly).coeff 0/vacuumCT q m
theorem measure1_moments{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    measured1 q m=2+f1 q (q^(m+1)):=by
  unfold measured1 wilsonOnePoly
  rw [mul_add,mul_comm (compactWeight q _) (C 2),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,constant_mul_coeff,
      ←vacuumCT_eq,←momentCT_eq,first_moment_measured hq hq1]
  have P:vacuumCT q m≠0:=(actual_vacuum_ct_pos hq hq1 (m+1)).ne'
  field_simp [P] <;> ring
theorem measure2_moments{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    measured2 q m=3+2*f1 q (q^(m+1))+f2 q (q^(m+1)):=by
  unfold measured2 wilsonTwoPoly
  have E:compactWeight q (m+1)*(C 3+C 2*fMode 1+fMode 2)=
      C 3*compactWeight q (m+1)+C 2*(compactWeight q (m+1)*fMode 1)+
      compactWeight q (m+1)*fMode 2:=by ring
  rw [E]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,constant_mul_coeff,←vacuumCT_eq,←momentCT_eq,
    first_moment_measured hq hq1,second_moment_measured hq hq1]
  have P:vacuumCT q m≠0:=(actual_vacuum_ct_pos hq hq1 (m+1)).ne'
  field_simp [P] <;> ring
theorem fund_identity{q t:ℝ}(H:1-q*t≠0):2+f1 q t=fundamentalNorm q t:=by
  unfold f1 fundamentalNorm
  field_simp [H] <;> ring
theorem sym_identity{q t:ℝ}(H:1-q*t≠0)(J:1-q^2*t≠0):
    3+2*f1 q t+f2 q t=topReturn q t+(kappa q t)^2:=by
  unfold f2 f1 topReturn kappa
  field_simp [H,J] <;> ring
theorem measured_fundamental_dual{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    measured1 q m=zeroShift 2 q (q^(m+1)) (vacuum (q^(m+1))):=by
  let t:=q^(m+1)
  have t0:0<t:=by dsimp [t];positivity
  have t1:t<1:=pow_lt_one₀ hq.le hq1 (by omega)
  have H:1-q*t≠0:=(sub_pos.mpr (show q*t<1 by nlinarith)).ne'
  have J:1-t≠0:=sub_ne_zero.mpr t1.ne'
  rw [measure1_moments hq hq1,fund_identity H,fundamental_regular_return hq hq1 t0 t1]
  unfold fundamentalNorm
  norm_num
  field_simp [H,J] <;> ring
theorem measured_symmetric_dual{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    measured2 q m=secondReturn q (q^(m+1)) (vacuum (q^(m+1))):=by
  let t:=q^(m+1)
  have t0:0<t:=by dsimp [t];positivity
  have t1:t<1:=pow_lt_one₀ hq.le hq1 (by omega)
  have Q:q^2<1:=pow_lt_one₀ hq.le hq1 (by norm_num)
  have H:1-q*t≠0:=(sub_pos.mpr (show q*t<1 by nlinarith)).ne'
  have J:1-q^2*t≠0:=(sub_pos.mpr (show q^2*t<1 by nlinarith)).ne'
  rw [measure2_moments hq hq1,sym_identity H J,second_return hq hq1 t0 t1]
#print axioms measured_fundamental_dual
#print axioms measured_symmetric_dual
end AdS5CFT4.Localization.MacdonaldLine
