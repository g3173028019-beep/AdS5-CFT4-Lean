import AdS5CFT4.Localization.SurfaceBubbleFirst
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact finite spherical level surface around a center at y=a,
with the standard orientation (x1,x2,y). The sphere radius r<a keeps
the entire surface away from the y=0 boundary. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real MeasureTheory intervalIntegral

noncomputable def sphereU (r θ:ℝ) := r^2*(Real.sin θ)^2
noncomputable def sphereY (a r θ:ℝ) := a+r*Real.cos θ
noncomputable def sphereS (a r θ:ℝ) := Real.sqrt (r^2+4*a^2+4*a*r*Real.cos θ)

theorem sphere_y_pos {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) : 0<sphereY a r θ := by
  have hc := Real.neg_one_le_cos θ
  have H:=mul_le_mul_of_nonneg_left hc hr.le
  unfold sphereY
  linarith

theorem sphere_s_pos {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) : 0<sphereS a r θ := by
  have ha:0<a:=hr.trans h
  have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (show 0≤4*a*r by positivity)
  have H : 0<(2*a-r)^2 := by exact sq_pos_of_pos (by linarith)
  unfold sphereS
  apply Real.sqrt_pos.mpr
  nlinarith

theorem sphere_s_sq {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    (sphereS a r θ)^2=r^2+4*a^2+4*a*r*Real.cos θ := by
  have H:=sphere_s_pos hr h θ
  unfold sphereS at H ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp H).le

theorem sphere_r_sq (a r θ:ℝ) :
    sphereU r θ+(sphereY a r θ-a)^2=r^2 := by
  unfold sphereU sphereY
  linear_combination r^2*(Real.sin_sq_add_cos_sq θ)

theorem sphere_s_id (a r θ:ℝ) :
    sphereU r θ+(sphereY a r θ+a)^2=r^2+4*a^2+4*a*r*Real.cos θ := by
  unfold sphereU sphereY
  linear_combination r^2*(Real.sin_sq_add_cos_sq θ)

theorem sphere_disc {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    disc a (sphereU r θ) (sphereY a r θ)=r^2*(sphereS a r θ)^2 := by
  rw [disc_factor,sphere_r_sq,sphere_s_id,sphere_s_sq hr h]

theorem sphere_root {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    root a (sphereU r θ) (sphereY a r θ)=r*sphereS a r θ := by
  unfold root
  rw [sphere_disc hr h θ,←mul_pow,Real.sqrt_sq (mul_nonneg hr.le (sphere_s_pos hr h θ).le)]

noncomputable def sphereConn (a r θ:ℝ) :=
  (r+2*a*Real.cos θ)/(2*sphereS a r θ)-1/2

theorem sphere_conn_actual {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    conn a (sphereU r θ) (sphereY a r θ)=sphereConn a r θ := by
  have H : bigA a (sphereU r θ) (sphereY a r θ)-2*a^2 =
      r*(r+2*a*Real.cos θ) := by
    unfold bigA sphereU sphereY
    linear_combination r^2*(Real.sin_sq_add_cos_sq θ)
  unfold conn sphereConn
  rw [sphere_root hr h θ,H]
  field_simp [ne_of_gt hr,ne_of_gt (sphere_s_pos hr h θ)]

theorem sphereS_deriv {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    HasDerivAt (sphereS a r) (-2*a*r*Real.sin θ/sphereS a r θ) θ := by
  have H := (((Real.hasDerivAt_cos θ).const_mul (4*a*r)).const_add (r^2+4*a^2)).sqrt
    (show r^2+4*a^2+4*a*r*Real.cos θ≠0 from
      ne_of_gt (by have P:=sphere_s_pos hr h θ; exact Real.sqrt_pos.mp P))
  convert H using 1
  · rfl
  · change -2*a*r*Real.sin θ/sphereS a r θ =
      (4*a*r*(-Real.sin θ))/(2*sphereS a r θ)
    field_simp [ne_of_gt (sphere_s_pos hr h θ)]
    ring

noncomputable def sphereConnD (a r θ:ℝ) :=
  -2*a^2*(2*a+r*Real.cos θ)*Real.sin θ/(sphereS a r θ)^3

theorem sphereConn_deriv {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    HasDerivAt (sphereConn a r) (sphereConnD a r θ) θ := by
  have U := ((Real.hasDerivAt_cos θ).const_mul (2*a)).const_add r
  have S := (sphereS_deriv hr h θ).const_mul 2
  have D := (U.div S (ne_of_gt (mul_pos (by norm_num:(0:ℝ)<2) (sphere_s_pos hr h θ)))).sub_const (1/2)
  convert D using 1
  · rfl
  · unfold sphereConnD
    field_simp [ne_of_gt (sphere_s_pos hr h θ)]
    have H:=sphere_s_sq hr h θ
    linear_combination a*Real.sin θ*H

theorem sphere_conn_north {a r:ℝ} (hr:0<r) (h:r<a) : sphereConn a r 0=0 := by
  have ha:0<a:=hr.trans h
  have H : sphereS a r 0=2*a+r := by
    unfold sphereS
    rw [Real.cos_zero,show r^2+4*a^2+4*a*r*1=(2*a+r)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold sphereConn
  rw [Real.cos_zero,H]
  field_simp [show 2*a+r≠0 by positivity]
  ring

theorem sphere_conn_south {a r:ℝ} (hr:0<r) (h:r<a) : sphereConn a r Real.pi= -1 := by
  have H : sphereS a r Real.pi=2*a-r := by
    unfold sphereS
    rw [Real.cos_pi,show r^2+4*a^2+4*a*r*(-1)=(2*a-r)^2 by ring,Real.sqrt_sq (by linarith)]
  unfold sphereConn
  rw [Real.cos_pi,H]
  field_simp [show 2*a-r≠0 by linarith]
  ring

#print axioms sphere_conn_actual
#print axioms sphereConn_deriv
end AdS5CFT4.Localization.SurfaceBubble
