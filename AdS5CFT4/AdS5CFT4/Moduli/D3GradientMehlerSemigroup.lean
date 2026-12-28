import AdS5CFT4.Moduli.D3GradientMehlerInitial
import AdS5CFT4.Moduli.D3LandauSemigroup
/-! Exact convolution of the one-dimensional Mehler kernel
of the selected W scalar gradient, for arbitrary x,y.
Hyperbolic addition plus a real completed-square Gaussian
supply the genuine semigroup identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory
theorem osc_width_add {b s t:ℝ}(bp:0<b)(sp:0<s)(tp:0<t):
    oscWidth b (s+t)=oscWidth b s-(oscCross b s)^2/(4*(oscWidth b s+oscWidth b t))∧
    oscWidth b (s+t)=oscWidth b t-(oscCross b t)^2/(4*(oscWidth b s+oscWidth b t)):=by
  have S:0<oscWidth b s+oscWidth b t:=add_pos (actual_osc_amp_width bp sp).2.1 (actual_osc_amp_width bp tp).2.1
  have W:oscWidth b (s+t)=(oscWidth b s*oscWidth b t+b^2/4)/(oscWidth b s+oscWidth b t):=by
    unfold oscWidth
    rw [(heat_width_add (show 0<2*b by positivity) sp tp).1]
    ring
  constructor
  · rw [W,osc_width_cross_square bp sp]
    field_simp [S.ne'] <;>ring
  · rw [W,osc_width_cross_square bp tp]
    field_simp [S.ne'] <;>ring
theorem osc_cross_add {b s t:ℝ}(bp:0<b)(sp:0<s)(tp:0<t):
    oscCross b (s+t)=oscCross b s*oscCross b t/(2*(oscWidth b s+oscWidth b t)):=by
  have ss:sinh (2*b*s)≠0:=(sinh_pos_iff.mpr (by positivity:0<2*b*s)).ne'
  have st:sinh (2*b*t)≠0:=(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne'
  have stot:sinh (2*b*s)*cosh (2*b*t)+cosh (2*b*s)*sinh (2*b*t)≠0:=by
    rw [←sinh_add];positivity
  have ws:0<oscWidth b s+oscWidth b t:=add_pos (actual_osc_amp_width bp sp).2.1 (actual_osc_amp_width bp tp).2.1
  apply (eq_div_iff (show 2*(oscWidth b s+oscWidth b t)≠0 by positivity)).mpr
  unfold oscCross oscWidth width
  rw [mul_add,sinh_add]
  field_simp [ss,st,stot,bp.ne'] <;>ring
theorem osc_amp_add {b s t:ℝ}(bp:0<b)(sp:0<s)(tp:0<t):
    oscAmp b s*oscAmp b t*sqrt (π/(oscWidth b s+oscWidth b t))=oscAmp b (s+t):=by
  have P:0<oscWidth b s+oscWidth b t:=add_pos (actual_osc_amp_width bp sp).2.1 (actual_osc_amp_width bp tp).2.1
  have p1:0<amp (2*b) s:=(amp_width (show 0<2*b by positivity) sp).1
  have p2:0<amp (2*b) t:=(amp_width (show 0<2*b by positivity) tp).1
  have p3:0<amp (2*b) (s+t):=(amp_width (show 0<2*b by positivity) (add_pos sp tp)).1
  have E:(oscAmp b s*oscAmp b t*sqrt (π/(oscWidth b s+oscWidth b t)))^2=(oscAmp b (s+t))^2:=by
    unfold oscAmp oscWidth
    change 0<width (2*b) s+width (2*b) t at P
    rw [mul_pow,mul_pow,sq_sqrt p1.le,sq_sqrt p2.le,sq_sqrt (div_nonneg pi_pos.le P.le),sq_sqrt p3.le]
    rw [←(heat_width_add (show 0<2*b by positivity) sp tp).2]
    ring
  have J:|oscAmp b s*oscAmp b t*sqrt (π/(oscWidth b s+oscWidth b t))|=|oscAmp b (s+t)|:=
    (sq_eq_sq_iff_abs_eq_abs _ _).mp E
  rwa [abs_of_nonneg (by unfold oscAmp;positivity),abs_of_nonneg (by unfold oscAmp;positivity)] at J
theorem integral_real_completed_gaussian {w:ℝ}(wp:0<w)(c:ℝ):
    (∫z:ℝ,exp (-w*z^2+c*z))=sqrt (π/w)*exp (c^2/(4*w)):=by
  have e(z:ℝ): -w*z^2+c*z= -w*(z-c/(2*w))^2+c^2/(4*w):=by field_simp [wp.ne'];ring
  simp_rw [e,exp_add]
  rw [integral_mul_const]
  rw [show (∫z:ℝ,exp (-w*(z-c/(2*w))^2))=(∫z:ℝ,exp (-w*z^2)) by
    simp only [sub_eq_add_neg]
    exact integral_add_right_eq_self (μ:=(volume:Measure ℝ)) (fun z:ℝ=>exp (-w*z^2)) (-(c/(2*w)))]
  rw [integral_gaussian]
theorem osc_merge_exponent {b s t:ℝ}(bp:0<b)(sp:0<s)(tp:0<t)(x y:ℝ):
    -oscWidth b s*x^2-oscWidth b t*y^2+
      (oscCross b s*x+oscCross b t*y)^2/(4*(oscWidth b s+oscWidth b t))=
      -oscWidth b (s+t)*(x^2+y^2)+oscCross b (s+t)*x*y:=by
  obtain ⟨Hs,Ht⟩:=osc_width_add bp sp tp
  have Hc:=osc_cross_add bp sp tp
  calc
    _= -(oscWidth b s-(oscCross b s)^2/(4*(oscWidth b s+oscWidth b t)))*x^2-
        (oscWidth b t-(oscCross b t)^2/(4*(oscWidth b s+oscWidth b t)))*y^2+
        oscCross b s*oscCross b t/(2*(oscWidth b s+oscWidth b t))*x*y:=by
      have P:0<oscWidth b s+oscWidth b t:=add_pos (actual_osc_amp_width bp sp).2.1 (actual_osc_amp_width bp tp).2.1
      field_simp [P.ne'] <;>ring
    _=_:=by rw [←Hs,←Ht,←Hc];ring
theorem oscillator_semigroup {b s t:ℝ}(bp:0<b)(sp:0<s)(tp:0<t)(x y:ℝ):
    (∫z:ℝ,oscKernel b s x z*oscKernel b t z y)=oscKernel b (s+t) x y:=by
  let W:=oscWidth b s+oscWidth b t
  let C:=oscCross b s*x+oscCross b t*y
  let E:=-oscWidth b s*x^2-oscWidth b t*y^2
  have Wp:0<W:=add_pos (actual_osc_amp_width bp sp).2.1 (actual_osc_amp_width bp tp).2.1
  have h(z:ℝ):oscKernel b s x z*oscKernel b t z y=
      (oscAmp b s*oscAmp b t*exp E)*exp (-W*z^2+C*z):=by
    unfold oscKernel
    rw [mul_mul_mul_comm,←exp_add,mul_assoc (oscAmp b s*oscAmp b t),←exp_add]
    congr 2;unfold E W C;ring
  simp_rw [h]
  rw [integral_const_mul,integral_real_completed_gaussian Wp]
  unfold oscKernel
  calc _=oscAmp b s*oscAmp b t*sqrt (π/W)*exp (E+C^2/(4*W)):=by rw [exp_add];ring
    _=_:=by unfold W C E;rw [osc_amp_add bp sp tp,osc_merge_exponent bp sp tp]
#print axioms oscillator_semigroup
end AdS5CFT4.Moduli.Schwinger
