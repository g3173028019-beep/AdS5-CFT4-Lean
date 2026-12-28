import AdS5CFT4.Localization.SphereWilsonPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
/-! # Original 2d light-cone loop-to-loop complex propagator
arXiv:0804.4098 §3.1, equations (31), (34), (35), with the
paper's normalization g²_2d=−g²_4d/(4π). For distinct positive
stereographic latitude coordinates u=tan(a/2), v=tan(b/2),
the original complex light-cone free contraction is integrated
directly. Its real part equals the actual 4d DGRT combined
gauge-scalar one pointwise; the imaginary part is a genuine log
derivative with zero period. This is the leading free rung only.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereLightcone
open SphereWilsonGeometry SphereWilsonPeriod
def θ(u:ℝ):ℝ:=2*arctan u
def S(u:ℝ):ℝ:=2*u/(1+u^2)
def Cc(u:ℝ):ℝ:=(1-u^2)/(1+u^2)
theorem θ_range {u:ℝ}(U:0<u):θ u∈Ioo (0:ℝ) π:=by
  unfold θ
  constructor
  · exact mul_pos (by norm_num) (arctan_pos.mpr U)
  · linarith [arctan_lt_pi_div_two u]
theorem sinθ(u:ℝ):sin (θ u)=S u:=by
  unfold θ S
  rw [sin_two_mul,sin_arctan,cos_arctan]
  field_simp [show 1+u^2≠0 by positivity,(sqrt_pos.2 (show 0<1+u^2 by positivity)).ne']
  rw [sq_sqrt (show 0≤1+u^2 by positivity)]
theorem cosθ(u:ℝ):cos (θ u)=Cc u:=by
  unfold θ Cc
  rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]
  field_simp [show 1+u^2≠0 by positivity] <;>ring
theorem cos_distinct {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v):cos (θ u)≠cos (θ v):=by
  rw [cosθ,cosθ]
  intro E
  unfold Cc at E
  field_simp [show 1+u^2≠0 by positivity,show 1+v^2≠0 by positivity] at E
  have P:u^2=v^2:=by nlinarith only [E]
  exact H ((sq_eq_sq₀ U.le V.le).1 P)
theorem A_stereo(u v:ℝ):A (θ u) (θ v)=2*(u^2+v^2)/((1+u^2)*(1+v^2)):=by
  unfold A
  rw [cosθ,cosθ]
  unfold Cc
  field_simp [show 1+u^2≠0 by positivity,show 1+v^2≠0 by positivity] <;>ring
theorem B_stereo(u v:ℝ):B (θ u) (θ v)=4*u*v/((1+u^2)*(1+v^2)):=by
  unfold B
  rw [sinθ,sinθ]
  unfold S
  field_simp [show 1+u^2≠0 by positivity,show 1+v^2≠0 by positivity] <;>ring
def Den(u v t:ℝ):ℝ:=u^2+v^2-2*u*v*cos t
theorem Den_pos {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(t:ℝ):0<Den u v t:=by
  unfold Den
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr H),
    mul_nonneg (mul_nonneg U.le V.le) (sub_nonneg.mpr (cos_le_one t))]
def original(g2d u v t:ℝ):ℂ:=
  ((2*g2d/π)*(S u*S v/4):ℝ)*
    (((u^2:ℝ):ℂ)*(↑(cos t)-Complex.I*↑(sin t))+((v^2:ℝ):ℂ)*(↑(cos t)+Complex.I*↑(sin t))-
      ((2*u*v:ℝ):ℂ))/(Den u v t:ℂ)
def realPart(g2d u v t:ℝ):ℝ:=((2*g2d/π)*(S u*S v/4))*((u^2+v^2)*cos t-2*u*v)/Den u v t
def imagPart(g2d u v t:ℝ):ℝ:=((2*g2d/π)*(S u*S v/4))*(v^2-u^2)*sin t/Den u v t
theorem components(g2d u v t:ℝ):
    (original g2d u v t).re=realPart g2d u v t ∧ (original g2d u v t).im=imagPart g2d u v t:=by
  unfold original realPart imagPart
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  constructor <;> ring
theorem real_equals {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(g4 t s:ℝ):
    realPart (-g4/(4*π)) u v (t-s)=g4/(4*π^2)*kernel (θ u) (θ v) t s:=by
  have P:=Den_pos U V H (t-s)
  have N:cos (θ u)*cos (θ v)*B (θ u) (θ v)*cos (t-s)+(B (θ u) (θ v))^2-
    B (θ u) (θ v)*cos (t-s)=-(A (θ u) (θ v))*B (θ u) (θ v)*cos (t-s)+(B (θ u) (θ v))^2:=by unfold A;ring
  unfold realPart kernel
  rw [scalar_inner,tangent_inner,N,actual_sep,A_stereo,B_stereo]
  unfold S
  have K:0<1+u^2:=by positivity
  have L:0<1+v^2:=by positivity
  have E:2*(u^2+v^2)/((1+u^2)*(1+v^2))-4*u*v/((1+u^2)*(1+v^2))*cos (t-s)=
    2*Den u v (t-s)/((1+u^2)*(1+v^2)):=by unfold Den;field_simp [K.ne',L.ne'] <;>ring
  rw [E]
  unfold Den at P ⊢
  field_simp [pi_ne_zero,K.ne',L.ne',P.ne'] <;>ring
def logDen(u v t:ℝ):ℝ:=log (Den u v t)
theorem log_D {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(t:ℝ):
    HasDerivAt (logDen u v) (2*u*v*sin t/Den u v t) t:=by
  have E:=(((Real.hasDerivAt_cos t).const_mul (2*u*v)).const_sub (u^2+v^2)).log (Den_pos U V H t).ne'
  apply E.congr_deriv
  unfold Den;ring
theorem imag_period_zero {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(g2d:ℝ):
    (∫t in (0:ℝ)..2*π,imagPart g2d u v t)=0:=by
  have F:Continuous (fun t:ℝ ↦2*u*v*sin t/Den u v t):=
    (continuous_sin.const_mul (2*u*v)).div
      (continuous_const.sub (continuous_cos.const_mul (2*u*v)))
      (fun t ↦(Den_pos U V H t).ne')
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity : (0:ℝ)≤2*π)
    (fun t _ ↦(log_D U V H t).continuousAt.continuousWithinAt)
    (fun t _ ↦log_D U V H t) (F.intervalIntegrable _ _)
  have K:logDen u v (2*π)=logDen u v 0:=by simp [logDen,Den,cos_two_pi,cos_zero]
  rw [K,sub_self] at J
  have E:(imagPart g2d u v)=(fun t ↦((2*g2d/π)*(S u*S v/4))*(v^2-u^2)/(2*u*v)*
    (2*u*v*sin t/Den u v t)):=by
    ext t;unfold imagPart;field_simp [U.ne',V.ne',(Den_pos U V H t).ne'] <;>ring
  rw [E,intervalIntegral.integral_const_mul,J,mul_zero]
theorem imag_shift_zero {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(g2d s:ℝ):
    (∫t in (0:ℝ)..2*π,imagPart g2d u v (t-s))=0:=by
  have P:Function.Periodic (imagPart g2d u v) (2*π):=by intro t;unfold imagPart Den;simp only [cos_add_two_pi,sin_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right,←show 0-s+2*π=2*π-s by ring,
    P.intervalIntegral_add_eq (0-s) 0,zero_add,imag_period_zero U V H]
theorem actual_complex_inner {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(g4 s:ℝ):
    (∫t in (0:ℝ)..2*π,original (-g4/(4*π)) u v (t-s))=
      Complex.ofReal (g4/(4*π^2)*(π*(A (θ u) (θ v)-abs (cos (θ u)-cos (θ v))))):=by
  let g2d:ℝ:= -g4/(4*π)
  have K:∀t:ℝ,original g2d u v (t-s)=
    (realPart g2d u v (t-s):ℂ)+Complex.I*(imagPart g2d u v (t-s):ℂ):=by
    intro t;apply Complex.ext
    · simpa [Complex.add_re,Complex.mul_re] using (components g2d u v (t-s)).1
    · simpa [Complex.add_im,Complex.mul_im] using (components g2d u v (t-s)).2
  have CDen:Continuous (fun t ↦Den u v (t-s)):=by unfold Den;fun_prop
  have CR:Continuous (fun t:ℝ ↦((2*g2d/π)*(S u*S v/4))*((u^2+v^2)*cos (t-s)-2*u*v)):=by fun_prop
  have CI:Continuous (fun t:ℝ ↦((2*g2d/π)*(S u*S v/4))*(v^2-u^2)*sin (t-s)):=by fun_prop
  have R:Continuous (fun t ↦realPart g2d u v (t-s)):=CR.div CDen (fun t ↦(Den_pos U V H (t-s)).ne')
  have I:Continuous (fun t ↦imagPart g2d u v (t-s)):=CI.div CDen (fun t ↦(Den_pos U V H (t-s)).ne')
  have C1:Continuous (fun t:ℝ ↦(realPart g2d u v (t-s):ℂ)):=Complex.continuous_ofReal.comp R
  have C2:Continuous (fun t:ℝ ↦Complex.I*(imagPart g2d u v (t-s):ℂ)):=
    (Complex.continuous_ofReal.comp I).const_mul _
  change (∫t in (0:ℝ)..2*π,original g2d u v (t-s))=_
  simp_rw [K]
  rw [intervalIntegral.integral_add (C1.intervalIntegrable _ _) (C2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,
    imag_shift_zero U V H,Complex.ofReal_zero,mul_zero,add_zero]
  have E(t:ℝ):realPart g2d u v (t-s)=g4/(4*π^2)*kernel (θ u) (θ v) t s:=real_equals U V H g4 t s
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,actual_inner (θ_range U) (θ_range V) (cos_distinct U V H)]
def originalCross(g4 u v:ℝ):ℂ:=∫s in (0:ℝ)..2*π,∫t in (0:ℝ)..2*π,original (-g4/(4*π)) u v (t-s)
theorem actual_complex_double {u v:ℝ}(U:0<u)(V:0<v)(H:u≠v)(g4:ℝ):
    originalCross g4 u v=((g4/(4*π^2)*crossKernel (θ u) (θ v)):ℝ):=by
  unfold originalCross crossKernel
  simp_rw [actual_complex_inner U V H g4,actual_inner (θ_range U) (θ_range V) (cos_distinct U V H)]
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul]
#print axioms components
#print axioms real_equals
#print axioms imag_shift_zero
#print axioms actual_complex_double
end AdS5CFT4.Localization.SphereLightcone
