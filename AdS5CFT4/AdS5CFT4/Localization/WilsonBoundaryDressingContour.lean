import AdS5CFT4.Localization.WilsonBoundaryDressingWeight
/-! True Cauchy circle integral. The inversion and parity relations
follow from the actual compact circle measure rather than a guessed
analytic continuation, and keep track of the coupling-dependent constant. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv z_ne zinv_inv z_cont circle_int)
open SchurGas (circle)
open CuspLaurent (char char_shift reflect char_reflect_one reflected_integral)
open CurvatureNotebookBessel (inversion_integral z_conj)

def density(g:ℝ)(x:ℂ)(t:ℝ):ℂ:=z t/(x-z t)*L g t
def P(g:ℝ)(x:ℂ):ℂ:=∫t,density g x t ∂circle
def mean(g:ℝ):ℂ:=∫t,L g t ∂circle

lemma offCircle {x:ℂ}(H:‖x‖≠1)(t:ℝ):x-z t≠0:=by
  intro E
  have X:=sub_eq_zero.mp E
  exact H (by rw [X,z_norm])
lemma inv_offCircle {x:ℂ}(H:‖x‖≠1):‖x⁻¹‖≠1:=by
  rw [norm_inv]
  intro E
  exact H (inv_eq_one.mp E)
lemma density_cont(g:ℝ){x:ℂ}(H:‖x‖≠1):Continuous (density g x):=
  (z_cont.div (continuous_const.sub z_cont) (offCircle H)).mul (L_cont g)
lemma density_int(g:ℝ){x:ℂ}(H:‖x‖≠1):Integrable (density g x) circle:=circle_int _ (density_cont g H)
lemma density_periodic(g:ℝ)(x:ℂ):Function.Periodic (density g x) 1:=by
  intro t
  unfold density z
  rw [char_shift,L_periodic]

lemma density_invert(g:ℝ){x:ℂ}(X:x≠0)(H:‖x‖≠1)(t:ℝ):
    density g x t+density g x⁻¹ (-t)= -L g t:=by
  unfold density
  rw [L_inversion,z_inversion,zinv_inv]
  have D:=offCircle H t
  have E:=offCircle (inv_offCircle H) (-t)
  rw [z_inversion,zinv_inv] at E
  have Z:=z_ne t
  have D':z t-x≠0:=sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp D))
  field_simp [X,D,D',E,Z]
  ring

theorem inversion(g:ℝ){x:ℂ}(X:x≠0)(H:‖x‖≠1):P g x+P g x⁻¹= -mean g:=by
  have A:=inversion_integral _ (density_periodic g x⁻¹)
  have B:Integrable (fun t=>density g x⁻¹ (-t)) circle:=
    circle_int _ ((density_cont g (inv_offCircle H)).comp continuous_neg)
  unfold P mean
  rw [←A,←integral_add (density_int g H) B]
  simp_rw [density_invert g X H,integral_neg]

lemma density_parity(g:ℝ)(x:ℂ)(t:ℝ):density g (-x) (reflect t)=density g x (-t):=by
  unfold density
  have E:z (reflect t)= -zinv t:=char_reflect_one _
  rw [E,z_inversion,L_reflect,L_inversion,←neg_sub,neg_div_neg_eq]
  rw [show -zinv t - -x=x-zinv t by ring]

theorem parity(g:ℝ)(x:ℂ):P g (-x)=P g x:=by
  unfold P
  rw [←reflected_integral _ (density_periodic g (-x))]
  simp_rw [density_parity]
  exact inversion_integral _ (density_periodic g x)

lemma density_conj(g:ℝ)(x:ℂ)(t:ℝ):conj (density g x t)=density g (conj x) (-t):=by
  unfold density
  rw [map_mul,map_div₀,map_sub,z_conj,L_real,L_inversion]

theorem conjugation(g:ℝ)(x:ℂ):conj (P g x)=P g (conj x):=by
  unfold P
  rw [←integral_conj]
  simp_rw [density_conj]
  exact inversion_integral _ (density_periodic g (conj x))

theorem mean_real(g:ℝ):conj (mean g)=mean g:=by
  unfold mean
  rw [←integral_conj]
  simp_rw [L_real]

theorem imaginary_real(g y:ℝ):conj (P g (I*(y:ℂ)))=P g (I*(y:ℂ)):=by
  rw [conjugation,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,parity]

#print axioms inversion
#print axioms imaginary_real
end AdS5CFT4.Localization.BoundaryDressing
