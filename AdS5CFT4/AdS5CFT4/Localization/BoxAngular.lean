import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! # Angular part of the Euclidean one-loop scalar box period
The conformal frame puts the other three points at 0, a unit vector, and
infinity. An explicit continuous arctangent primitive avoids any appeal
to completeness of spherical harmonics, even at collinear angles. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.BoxAngular

def D (r θ : ℝ) := 1-2*r*cos θ+r^2
theorem continuous_D (r : ℝ) : Continuous (D r) := by unfold D;fun_prop
theorem den_pos {r : ℝ} (r0 : 0≤r) (r1 : r<1) (θ : ℝ) : 0<D r θ := by
  have C := mul_le_mul_of_nonneg_left (cos_le_one θ) r0
  unfold D;nlinarith only [C,sq_pos_of_pos (sub_pos.mpr r1)]
theorem plane (r θ : ℝ) : (1-r*cos θ)^2+(-r*sin θ)^2=D r θ := by
  unfold D;linear_combination r^2*(sin_sq_add_cos_sq θ)
def angle (r θ : ℝ) := arctan ((-r*sin θ)/(1-r*cos θ))
theorem angle_d {r : ℝ} (r0 : 0≤r) (r1 : r<1) (θ : ℝ) :
    HasDerivAt (angle r) ((r^2-r*cos θ)/D r θ) θ := by
  have A : 0<1-r*cos θ := by have H := mul_le_mul_of_nonneg_left (cos_le_one θ) r0;linarith
  have G := den_pos r0 r1 θ
  have H := (((hasDerivAt_sin θ).const_mul (-r)).fun_div (((hasDerivAt_cos θ).const_mul r).const_sub 1) A.ne').arctan
  apply H.congr_deriv
  have E : 1+(-r*sin θ/(1-r*cos θ))^2=D r θ/(1-r*cos θ)^2 := by
    rw [←plane];field_simp <;> ring
  rw [E];field_simp
  linear_combination r^2*(sin_sq_add_cos_sq θ)

def prim (r θ : ℝ) := θ/2+sin θ/(2*r)+(1-r^2)/(2*r^2)*angle r θ
theorem primitive {r : ℝ} (r0 : 0<r) (r1 : r<1) (θ : ℝ) :
    HasDerivAt (prim r) (sin θ^2/D r θ) θ := by
  have Dp := den_pos r0.le r1 θ
  apply ((((hasDerivAt_id' θ).div_const 2).fun_add ((hasDerivAt_sin θ).div_const (2*r))).fun_add
    ((angle_d r0.le r1 θ).const_mul ((1-r^2)/(2*r^2)))).congr_deriv
  field_simp;unfold D
  linear_combination -2*r*(sin_sq_add_cos_sq θ)

theorem single {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    (∫ θ in 0..π,sin θ^2/D r θ)=π/2 := by
  rcases r0.eq_or_lt with h|h
  · subst r;simp [D,integral_sin_sq]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦primitive h r1 θ)
      ((continuous_sin.pow 2).div (continuous_D r) (fun θ ↦(den_pos h.le r1 θ).ne') |>.intervalIntegrable _ _)]
    simp [prim,angle]

/-- Angular inner integral of the actual rational box kernel: the diagonal
q=r is not needed when integrating 0<q<r<1. -/
theorem double {q r : ℝ} (q0 : 0≤q) (qr : q<r) (r1 : r<1) :
    (∫ θ in 0..π,sin θ^2/(D r θ*D q θ))=π/(2*(1-r*q)) := by
  have r0 := q0.trans qr.le
  have q1 := qr.trans r1
  have rq1 : r*q<1 := by nlinarith [mul_nonneg (sub_nonneg.mpr r1.le) q0]
  have H (θ : ℝ) : sin θ^2/(D r θ*D q θ)=
      (r*(sin θ^2/D r θ)-q*(sin θ^2/D q θ))/((r-q)*(1-r*q)) := by
    have R := den_pos r0 r1 θ
    have Q := den_pos q0 q1 θ
    have Z : 0<r-q := sub_pos.mpr qr
    have Z' : 0<1-r*q := sub_pos.mpr rq1
    field_simp;unfold D;ring
  have I (s : ℝ) (s0 : 0≤s) (s1 : s<1) : Continuous (fun θ ↦s*(sin θ^2/D s θ)) :=
    continuous_const.mul ((continuous_sin.pow 2).div (continuous_D s) (fun θ ↦(den_pos s0 s1 θ).ne'))
  simp_rw [H]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((I r r0 r1).intervalIntegrable _ _) ((I q q0 q1).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,single q0 q1,single r0 r1]
  field_simp [sub_ne_zero.mpr qr.ne',sub_ne_zero.mpr rq1.ne'] <;> ring
#print axioms double
end AdS5CFT4.Localization.BoxAngular
