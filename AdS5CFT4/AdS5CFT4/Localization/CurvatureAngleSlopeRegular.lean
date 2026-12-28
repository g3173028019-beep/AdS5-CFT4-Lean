import AdS5CFT4.Localization.CurvatureWeakExp
import Mathlib.Analysis.Real.Pi.Bounds
import AdS5CFT4.Localization.CurvatureTiltFinitePart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Genuine two-order expansion of the finite-part angular
integrand across t=0. A continuous bounded-angle extension
is only used to name the Taylor remainder globally; it agrees
with the physical cos/sinc ratio whenever |t|≤1. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureTiltKernel
open AdS5CFT4.Localization.CurvatureWeakJet (actual_exp expTail expTail_cont)

def sinTail(t:ℝ):ℂ:=(((-I)^3)*expTail (-(t:ℂ)*I)-I^3*expTail ((t:ℂ)*I))*I/2
def cosTail(t:ℝ):ℂ:=(I^3*expTail ((t:ℂ)*I)+(-I)^3*expTail (-(t:ℂ)*I))/2

lemma sinTail_cont:Continuous sinTail:=by
  unfold sinTail
  have A:Continuous (fun t:ℝ=>(t:ℂ)*I):=Complex.continuous_ofReal.mul_const _
  have B:Continuous (fun t:ℝ=>-(t:ℂ)*I):=Complex.continuous_ofReal.neg.mul_const _
  exact ((((expTail_cont.comp B).const_mul _).sub ((expTail_cont.comp A).const_mul _)).mul_const _).div_const _
lemma cosTail_cont:Continuous cosTail:=by
  unfold cosTail
  have A:Continuous (fun t:ℝ=>(t:ℂ)*I):=Complex.continuous_ofReal.mul_const _
  have B:Continuous (fun t:ℝ=>-(t:ℂ)*I):=Complex.continuous_ofReal.neg.mul_const _
  exact (((expTail_cont.comp A).const_mul _).add ((expTail_cont.comp B).const_mul _)).div_const _

lemma actual_sin_tail(t:ℝ):(Real.sin t:ℂ)=(t:ℂ)+(t:ℂ)^3*sinTail t:=by
  rw [Complex.ofReal_sin]
  unfold Complex.sin sinTail
  rw [actual_exp (-(t:ℂ)*I),actual_exp ((t:ℂ)*I)]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma actual_cos_tail(t:ℝ):(Real.cos t:ℂ)=1-(t:ℂ)^2/2+(t:ℂ)^3*cosTail t:=by
  rw [Complex.ofReal_cos]
  unfold Complex.cos cosTail
  rw [actual_exp (-(t:ℂ)*I),actual_exp ((t:ℂ)*I)]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma actual_sinc_tail(t:ℝ):(Real.sinc t:ℂ)=1+(t:ℂ)^2*sinTail t:=by
  by_cases T:t=0
  · simp [T]
  rw [Real.sinc_of_ne_zero T,Complex.ofReal_div,actual_sin_tail]
  field_simp [Complex.ofReal_ne_zero.mpr T]

def clip(t:ℝ):ℝ:=max (-1) (min 1 t)
lemma clip_cont:Continuous clip:=by unfold clip;fun_prop
lemma clip_bound(t:ℝ):|clip t|≤1:=by
  unfold clip
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma clip_eq(t:ℝ)(T:|t|≤1):clip t=t:=by
  unfold clip
  rw [min_eq_right (abs_le.mp T).2,max_eq_right (abs_le.mp T).1]
lemma clip_sinc_pos(t:ℝ):0<Real.sinc (clip t):=
  Real.sinc_pos ((clip_bound t).trans_lt (by linarith [Real.pi_gt_three] : (1:ℝ)<π))

def ratioTail(t:ℝ):ℂ:=(-(1/2:ℂ)+(t:ℂ)*cosTail t-sinTail t)/(Real.sinc (clip t):ℂ)
lemma ratioTail_cont:Continuous ratioTail:=by
  unfold ratioTail
  have D:Continuous (fun t:ℝ=>(Real.sinc (clip t):ℂ)):=
    Complex.continuous_ofReal.comp (Real.continuous_sinc.comp clip_cont)
  have N:Continuous (fun t:ℝ=>-(1/2:ℂ)+(t:ℂ)*cosTail t-sinTail t):=
    (continuous_const.add (Complex.continuous_ofReal.mul cosTail_cont)).sub sinTail_cont
  exact N.div₀ D (fun t=>Complex.ofReal_ne_zero.mpr (clip_sinc_pos t).ne')

lemma ratio_tail_actual(t:ℝ)(T:|t|≤1):
    (Real.cos t:ℂ)/(Real.sinc t:ℂ)=1+(t:ℂ)^2*ratioTail t:=by
  have N:(Real.sinc t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr
    (Real.sinc_pos (T.trans_lt (by linarith [Real.pi_gt_three] : (1:ℝ)<π))).ne'
  unfold ratioTail
  rw [clip_eq t T,actual_cos_tail,actual_sinc_tail] at *
  field_simp [N]
  ring

def expSlopeTail(u t:ℝ):ℂ:=8*(u:ℂ)^3*expTail (2*(u:ℂ)*(t:ℂ))
def expSlope(u t:ℝ):ℂ:=2*(u:ℂ)+2*(u:ℂ)^2*(t:ℂ)+(t:ℂ)^2*expSlopeTail u t
def smoothSlopeTail(u t:ℝ):ℂ:=2*I*(expSlopeTail u t+expSlope u t*ratioTail t)
def smoothSlope(u t:ℝ):ℂ:=4*I*(u:ℂ)+4*I*(u:ℂ)^2*(t:ℂ)+(t:ℂ)^2*smoothSlopeTail u t
lemma expSlopeTail_cont:Continuous (fun p:ℝ×ℝ=>expSlopeTail p.1 p.2):=by
  unfold expSlopeTail
  have U:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have T:Continuous (fun p:ℝ×ℝ=>(p.2:ℂ)):=Complex.continuous_ofReal.comp continuous_snd
  exact ((U.pow 3).const_mul 8).mul (expTail_cont.comp ((U.const_mul 2).mul T))
lemma expSlope_cont:Continuous (fun p:ℝ×ℝ=>expSlope p.1 p.2):=by
  unfold expSlope
  have U:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have T:Continuous (fun p:ℝ×ℝ=>(p.2:ℂ)):=Complex.continuous_ofReal.comp continuous_snd
  exact ((U.const_mul 2).add (((U.pow 2).const_mul 2).mul T)).add ((T.pow 2).mul expSlopeTail_cont)
lemma smoothSlopeTail_cont:Continuous (fun p:ℝ×ℝ=>smoothSlopeTail p.1 p.2):=
  (expSlopeTail_cont.add (expSlope_cont.mul (ratioTail_cont.comp continuous_snd))).const_mul _
lemma smoothSlope_cont:Continuous (fun p:ℝ×ℝ=>smoothSlope p.1 p.2):=by
  unfold smoothSlope
  have U:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have T:Continuous (fun p:ℝ×ℝ=>(p.2:ℂ)):=Complex.continuous_ofReal.comp continuous_snd
  exact ((U.const_mul (4*I)).add (((U.pow 2).const_mul (4*I)).mul T)).add ((T.pow 2).mul smoothSlopeTail_cont)

lemma expSlope_actual(u t:ℝ)(T:t≠0):
    expSlope u t=(Complex.exp ((2*t*u:ℝ):ℂ)-1)/(t:ℂ):=by
  unfold expSlope expSlopeTail
  rw [actual_exp]
  push_cast
  have E:2*(t:ℂ)*(u:ℂ)=2*(u:ℂ)*(t:ℂ):=by ring
  rw [E]
  field_simp [Complex.ofReal_ne_zero.mpr T]
  ring

theorem smoothSlope_actual(u t:ℝ)(T:t≠0)(B:|t|≤1):smoothSlope u t=limitSlope u t:=by
  have E:smoothSlope u t=2*I*expSlope u t*(1+(t:ℂ)^2*ratioTail t):=by
    unfold smoothSlope smoothSlopeTail expSlope
    simp only [expSlopeTail]
    ring
  rw [E,←ratio_tail_actual t B,expSlope_actual u t T]
  unfold limitSlope
  have S:(Real.sin t:ℂ)≠0:=by
    have H:0<Real.sinc t:=Real.sinc_pos (B.trans_lt (by linarith [Real.pi_gt_three] : (1:ℝ)<π))
    rw [Real.sinc_of_ne_zero T] at H
    exact Complex.ofReal_ne_zero.mpr (fun Z=>by rw [Z,zero_div] at H;exact lt_irrefl _ H)
  rw [Real.sinc_of_ne_zero T,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr T,S]

#print axioms actual_sinc_tail
#print axioms smoothSlope_actual
end AdS5CFT4.Localization.CurvatureTiltKernel
