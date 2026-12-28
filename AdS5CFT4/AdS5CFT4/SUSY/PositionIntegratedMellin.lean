import AdS5CFT4.SUSY.IntegratedMellinKernel

/-! # The original Euclidean position I₂ equals the integrated Mellin contour
The inverse transform and the angular/radial functional are kept distinct.
The real part of a fully measurable, absolutely-integrable input may be
taken after the true Schwinger/Fourier integrals. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open Schwinger IntegratedFrame BoxPeriod

def core (M:Amp)(u v:ℝ):=∫s:ℝ×ℝ,input M s*powc u (P s.2-2)*powc v (P s.1-2) ∂volume.prod volume
def frame (M:Amp)(u v:ℝ):=u*v*(core M u v).re
def invM (M:Amp)(u v:ℝ):=∫s:ℝ×ℝ,input M s*powc u (P s.2)*powc v (P s.1-2) ∂volume.prod volume
def positionI (M:Amp):=iTwo (dressing (frame M))/4

theorem original_position {u:ℝ}(U:0<u)(M:Amp)(v:ℝ):
    (u^2:ℝ)*(core M u v) = invM M u v := by
  unfold core invM;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with s
  have H:powc u (P s.2)=powc u (P s.2-2)*(u:ℂ)^2:=by
    calc _=powc u ((P s.2-2)+2):=by rw [sub_add_cancel]
         _=_:=by rw [pc_add,show powc u 2=(u:ℂ)^2 by rw [show (2:ℂ)=1+1 by norm_num,pc_add,pc_one U];ring]
  rw [H];push_cast;ring

theorem as_position {r θ:ℝ}(R:0<r)(a:0<θ)(b:θ<π)(M:Amp) :
    dressing (frame M) r θ=(invM M (Localization.BoxAngular.D r θ) (r^2)).re:=by
  have D:=dpos a b r
  rw [←original_position D M]
  unfold dressing frame;rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [R.ne']

theorem position_row (M:Amp)(z:ℝ×ℝ):
    (∫s,mixed M s z ∂volume.prod volume)=(sqrt (disc z.2 z.1):ℂ)*core M z.2 z.1 := by
  unfold core;rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with s
  unfold mixed charShape rho;rw [neg_sub,neg_sub];ring

theorem inverse_bridge {M:Amp}(m:Measurable (input M))(h:Integrable (input M) (volume.prod volume)):
    positionI M=(contour M).re := by
  have H:=mixed_int m h
  have z:((2*π:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (mul_pos two_pos pi_pos).ne'
  have absM:absolute M:=by
    apply (H.integral_prod_left.const_mul (((2*π:ℝ):ℂ)⁻¹)).congr
    filter_upwards with s;change ((2*π:ℝ):ℂ)⁻¹*(∫x,mixed M s x ∂scales)=_
    rw [gamma_marginal];field_simp [z]
  let f:=fun z:ℝ×ℝ↦∫s,mixed M s z ∂volume.prod volume
  have fi:Integrable f scales:=H.integral_prod_right
  have E (z:ℝ×ℝ)(p:0<z.1 ∧0<z.2):K z.2 z.1*frame M z.2 z.1=(f z).re:=by
    unfold f;rw [position_row,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    unfold K frame;field_simp [p.1.ne',p.2.ne']
  have I:good (frame M):=fi.re.congr (pos2.mono (fun _ p↦(E _ p).symm))
  have V:period (frame M)=(∫z,f z ∂scales).re:=by
    have rc:(∫z,(f z).re ∂scales)=(∫z,f z ∂scales).re:=integral_re fi
    rw [←rc]
    calc _=(∫x,IntegratedFrame.pair (frame M) x ∂scales):=(integral_prod _ I).symm
         _=_:=integral_congr_ae (pos2.mono (fun z hz↦E z hz))
  have S:(∫z,f z ∂scales)=(2*π:ℝ)*(∫s,obs M s ∂volume.prod volume):=by
    rw [←integral_const_mul];unfold f
    rw [integral_integral_swap (f:=fun z s↦mixed M s z) H.swap]
    apply integral_congr_ae;filter_upwards with s;exact gamma_marginal M s
  rw [positionI,area,V,S,joint absM]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.neg_re,Complex.neg_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.one_re,Complex.one_im,zero_div,neg_zero,zero_mul,sub_zero]
  field_simp [pi_ne_zero];ring

#print axioms inverse_bridge
end AdS5CFT4.SUSY.StrongIntegrated
