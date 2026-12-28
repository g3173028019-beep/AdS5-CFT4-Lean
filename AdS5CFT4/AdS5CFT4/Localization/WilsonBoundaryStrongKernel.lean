import AdS5CFT4.Localization.WilsonBoundaryWeakDictionary
/-! Exact folded boundary mirror contour. The strong limit approaches
a singular point of the unit circle, so a fixed exterior-x
expansion does not suffice. This leaf derives the actual real
Poisson kernel at the moving exterior root. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv z_ne zinv_inv w circle_int)
open CuspLaurent (reflect reflected_integral char)
open CurvatureNotebookBessel (inversion_integral)
open SchurGas (circle)

def delta(g a:ℝ):ℝ:=a/(4*g)
def foldKernel(y:ℝ)(t:ℝ):ℝ:=(y^4-1)/((y^2-1)^2+4*y^2*(z t).re^2)
def rawFold(y:ℝ)(t:ℝ):ℂ:=((y:ℂ)^2-z t^2)/((y:ℂ)^2+z t^2)

lemma z_shift_neg(t:ℝ):z (reflect (-t))= -z t:=by
  change char 1 (reflect (-t))= -z t
  rw [CuspLaurent.char_reflect_one]
  change -zinv (-t)= -z t
  rw [←z_inversion]
  simp

lemma density_negZ(g:ℝ)(x:ℂ)(t:ℝ):
    density g x (reflect (-t))=(-z t)/(x+z t)*L g t:=by
  unfold density
  rw [z_shift_neg,L_reflect,L_inversion,sub_neg_eq_add]

lemma folded_point(g y t:ℝ)(Y:1<y):
    density g (I*(y:ℂ)) t+density g (I*(y:ℂ)) (reflect (-t))+L g t=
      rawFold y t*L g t:=by
  rw [density_negZ]
  unfold density rawFold
  have O:1<‖I*(y:ℂ)‖:=by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans Y)] using Y
  have D:=offCircle O.ne' t
  have E:I*(y:ℂ)+z t≠0:=by
    have H:=offCircle O.ne' (reflect (-t))
    rw [z_shift_neg,sub_neg_eq_add] at H
    exact H
  have U:(I*(y:ℂ)-z t)*(I*(y:ℂ)+z t)= -(y:ℂ)^2-z t^2:=by
    rw [show (I*(y:ℂ)-z t)*(I*(y:ℂ)+z t)=(Complex.I)^2*(y:ℂ)^2-z t^2 by ring,Complex.I_sq]
    ring
  have J:((y:ℂ)^2+z t^2)≠0:=by
    have H:=mul_ne_zero D E
    rw [U] at H
    intro X
    apply H
    linear_combination -X
  field_simp [D,E,J]
  rw [U]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma fold_real(y t:ℝ)(Y:1<y):(rawFold y t).re=foldKernel y t:=by
  let b:=z t
  have B:‖b‖=1:=z_norm _
  have B2:‖b^2‖=1:=by rw [norm_pow,B,one_pow]
  have H:Complex.normSq (b^2)=1:=by rw [Complex.normSq_eq_norm_sq,B2];norm_num
  have S:b.re^2+b.im^2=1:=by
    have J:=Complex.sq_norm b
    rw [B,Complex.normSq_apply,←sq,←sq] at J
    linarith
  unfold rawFold foldKernel
  change (((y:ℂ)^2-b^2)/((y:ℂ)^2+b^2)).re=(y^4-1)/((y^2-1)^2+4*y^2*b.re^2)
  rw [Complex.div_re]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_sub,zero_add]
  have D:Complex.normSq ((y:ℂ)^2+b^2)=(y^2-1)^2+4*y^2*b.re^2:=by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    have H':(b^2).re^2+(b^2).im^2=1:=by simpa [Complex.normSq_apply,sq] using H
    have E':(b^2).re=b.re^2-b.im^2:=by rw [pow_two,Complex.mul_re,←sq,←sq]
    nlinarith [congrArg (fun r:ℝ=>2*y^2*r) S,congrArg (fun r:ℝ=>2*y^2*r) E']
  rw [Complex.ofReal_pow]
  rw [D,←add_div]
  congr 1
  have H':(b^2).re^2+(b^2).im^2=1:=by simpa [Complex.normSq_apply,sq] using H
  nlinarith

lemma fold_integrable(g y:ℝ)(Y:1<y):Integrable (fun t=>rawFold y t*L g t) circle:=by
  apply circle_int
  unfold rawFold
  have C:Continuous (fun t=>(y:ℂ)^2-z t^2):=continuous_const.sub (CurvatureContour.z_cont.pow 2)
  have D:Continuous (fun t=>(y:ℂ)^2+z t^2):=continuous_const.add (CurvatureContour.z_cont.pow 2)
  refine (C.div D (fun t E=>?_)).mul (L_cont g)
  have H:‖(y:ℂ)^2‖=‖z t^2‖:=by rw [show (y:ℂ)^2= -(z t^2) by linear_combination E,norm_neg]
  rw [norm_pow,norm_pow,z_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans Y)] at H
  nlinarith

theorem true_fold(g y:ℝ)(Y:1<y):
    (2*P g (I*(y:ℂ))+mean g).re=∫t,foldKernel y t*logReal g t ∂circle:=by
  have O:1<‖I*(y:ℂ)‖:=by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans Y)] using Y
  have A:=density_int g O.ne'
  have B:Integrable (fun t=>density g (I*y) (reflect (-t))) circle:=by
    apply circle_int
    exact (density_cont g O.ne').comp (by unfold reflect;fun_prop)
  have C:Integrable (L g) circle:=circle_int _ (L_cont g)
  have E:(∫t,density g (I*(y:ℂ)) (reflect (-t)) ∂circle)=P g (I*y):=by
    rw [inversion_integral (fun t=>density g (I*y) (reflect t)) ?_]
    · exact reflected_integral _ (density_periodic _ _)
    · intro t
      unfold reflect
      dsimp only
      rw [show 1/2-(t+1)=1/2-t-1 by ring,(density_periodic _ _).sub_eq]
  have F':2*P g (I*(y:ℂ))+mean g=∫t,rawFold y t*L g t ∂circle:=by
    rw [two_mul,show P g (I*(y:ℂ))+P g (I*(y:ℂ))=(∫t,density g (I*y) t ∂circle)+(∫t,density g (I*y) (reflect (-t)) ∂circle) by rw [E];rfl,
      mean,←integral_add A B]
    change (∫t,(density g (I*y) + fun t=>density g (I*y) (reflect (-t))) t ∂circle)+(∫t,L g t ∂circle)=_
    rw [←integral_add (A.add B) C]
    change (∫t,density g (I*y) t+density g (I*y) (reflect (-t))+L g t ∂circle)=_
    simp_rw [folded_point g y _ Y]
  rw [F']
  have K:=integral_re (fold_integrable g y Y)
  simp only [RCLike.re_to_complex] at K
  rw [←K]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.mul_re,L,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,fold_real y t Y]

#print axioms true_fold
end AdS5CFT4.Localization.BoundaryDressing
