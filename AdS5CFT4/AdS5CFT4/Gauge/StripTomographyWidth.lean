import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Genuine AdS5 static planar spatial metric in area-radius
gauge: ds²_spatial=L²/z²[H(z)² dz²+dx²+dy²+dw²].
A Lorentzian static time coefficient does not enter this
equal-time observable. The classical connected RT strip first
integral fixes the actual width; t=z⁶ makes its kernel Abel.
Primary comparison Bilson arXiv:1012.1812. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Set Matrix
open scoped BigOperators
def gram(L z h dz:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![L^2/z^2*(1+h^2*dz^2),0,0;0,L^2/z^2,0;0,0,L^2/z^2]
def area(L z h dz:ℝ):ℝ:=L^3/z^3*sqrt (1+h^2*dz^2)
def p(L z h dz:ℝ):ℝ:=L^3/z^3/sqrt (1+h^2*dz^2)
def profileSlope(H:ℝ→ℝ)(Z z:ℝ):ℝ:=H z*z^3/sqrt (Z^6-z^6)
def length(H:ℝ→ℝ)(Z:ℝ):ℝ:=2*(∫z in Ioo 0 Z,profileSlope H Z z)

theorem actual_area_measure {L z:ℝ}(lp:0<L)(zp:0<z)(h dz:ℝ):
    sqrt ((gram L z h dz).det)=area L z h dz:=by
  rw [gram,Matrix.det_fin_three]
  norm_num
  rw [show L^2/z^2*(1+h^2*dz^2)*(L^2/z^2)*(L^2/z^2)=(L^3/z^3)^2*(1+h^2*dz^2) by
    field_simp [zp.ne'], sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl

theorem actual_turning_value(L Z h:ℝ):p L Z h 0=L^3/Z^3:=by simp [p]

theorem actual_strip_slope {L Z z h q:ℝ}(lp:0<L)(zp:0<z)(Zp:z<Z)(hp:0<h)(qp:0<q)
    (fixed:p L z h q=L^3/Z^3):
    1/q=profileSlope (fun _=>h) Z z:=by
  have P:0<Z:=zp.trans Zp
  have S:0<sqrt (1+h^2*q^2):=sqrt_pos.mpr (by positivity)
  have R:0<Z^6-z^6:=sub_pos.mpr (pow_lt_pow_left₀ Zp zp.le (by norm_num))
  unfold p at fixed
  have J:sqrt (1+h^2*q^2)=Z^3/z^3:=by
    field_simp [lp.ne',zp.ne',P.ne',S.ne'] at fixed ⊢
    linear_combination -fixed
  have EQ:1+h^2*q^2=(Z^3/z^3)^2:=by rw [←J,sq_sqrt (by positivity)]
  have Q:(h*z^3*q)^2=Z^6-z^6:=by
    have H:=EQ
    field_simp [zp.ne'] at H
    linear_combination H
  have H0:sqrt (Z^6-z^6)=h*z^3*q:=by rw [←Q,sqrt_sq (by positivity)]
  unfold profileSlope
  rw [H0]
  field_simp [zp.ne',hp.ne',qp.ne']

def g(H:ℝ→ℝ)(t:ℝ):ℝ:=t^(-(1/3:ℝ))*H (t^(1/6:ℝ))
def abel(G:ℝ→ℝ)(s:ℝ):ℝ:=∫t in Ioo 0 s,G t/sqrt (s-t)

theorem actual_abel_width(H:ℝ→ℝ){Z:ℝ}(Zp:0<Z):
    abel (g H) (Z^6)=3*length H Z:=by
  have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun z:ℝ=>z^6) (f':=fun z=>6*z^5)
    (g:=fun t=>g H t/sqrt (Z^6-t)) (a:=0) (b:=Z)
    (by fun_prop) (fun z _=>by simpa using (hasDerivAt_id' z).fun_pow 6)
    (fun z hz=>by
      have H:=hz.1
      rw [min_eq_left Zp.le] at H
      exact mul_nonneg (by norm_num) (pow_nonneg H.le _))
  simp only [zero_pow (by norm_num:6≠0)] at E
  rw [intervalIntegral.integral_of_le Zp.le,intervalIntegral.integral_of_le (by positivity:0≤Z^6),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at E
  have EQ:(∫z in Ioo (0:ℝ) Z,((fun t=>g H t/sqrt (Z^6-t)) ∘ fun z=>z^6) z*(6*z^5))=
      ∫z in Ioo (0:ℝ) Z,6*profileSlope H Z z:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have A:(z^6)^(-(1/3:ℝ))=(z^2)⁻¹:=by
      rw [←Real.rpow_natCast_mul hz.1.le]
      norm_num [Real.rpow_neg hz.1.le,Real.rpow_ofNat]
    have B:(z^6)^(1/6:ℝ)=z:=by
      rw [←Real.rpow_natCast_mul hz.1.le]
      norm_num
    unfold g profileSlope
    simp only [Function.comp_apply,A,B]
    have P:z^6<Z^6:=pow_lt_pow_left₀ hz.2 hz.1.le (by norm_num)
    have S:0<sqrt (Z^6-z^6):=sqrt_pos.mpr (sub_pos.mpr P)
    field_simp [hz.1.ne',S.ne'] <;>ring
  rw [EQ,integral_const_mul] at E
  unfold abel length
  linear_combination -E

#print axioms actual_area_measure
#print axioms actual_strip_slope
#print axioms actual_abel_width
end AdS5CFT4.Gauge.StripTomography
