import AdS5CFT4.Localization.CurvatureNotebookWeakCoefficient
/-! Exact rational tilted kernel of 1510.02098 (3.37–38) before
its exp(±2φu) factor. Taylor expansion is an actual finite identity
for each denominator; the cubic remainder is uniformly summable
for all real u and φ, so the only conditional term is the ordered
constant harmonic series, not the weak coefficients. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel
open AdS5CFT4.Localization.CurvatureNotebook (p_sum sine_sum cosine_sum sine2 cosine3)

def p(n:ℕ):ℝ:=n+1
def wave(φ:ℝ)(n:ℕ):ℂ:=Complex.exp ((2*φ*p n:ℝ)*I)
def plusDen(u:ℝ)(n:ℕ):ℂ:=(u:ℂ)+I*(p n:ℂ)
def minusDen(u:ℝ)(n:ℕ):ℂ:=(u:ℂ)-I*(p n:ℂ)
def term(φ u:ℝ)(n:ℕ):ℂ:=wave φ n/plusDen u n-wave (-φ) n/minusDen u n
def rest(φ u:ℝ)(n:ℕ):ℂ:=
  -wave φ n/((I*(p n:ℂ))^3*plusDen u n)+
    wave (-φ) n/((-I*(p n:ℂ))^3*minusDen u n)

lemma p_pos(n:ℕ):0<p n:=by unfold p;positivity
lemma wave_norm(φ:ℝ)(n:ℕ):‖wave φ n‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma plus_im(u:ℝ)(n:ℕ):(plusDen u n).im=p n:=by simp [plusDen,Complex.mul_im]
lemma minus_im(u:ℝ)(n:ℕ):(minusDen u n).im= -p n:=by simp [minusDen,Complex.mul_im]
lemma plus_ne(u:ℝ)(n:ℕ):plusDen u n≠0:=by
  intro H
  have E:=congrArg Complex.im H
  rw [plus_im,Complex.zero_im] at E
  exact (p_pos n).ne' E
lemma minus_ne(u:ℝ)(n:ℕ):minusDen u n≠0:=by
  intro H
  have E:=congrArg Complex.im H
  rw [minus_im,Complex.zero_im,neg_eq_zero] at E
  exact (p_pos n).ne' E
lemma plus_bound(u:ℝ)(n:ℕ):p n≤‖plusDen u n‖:=by
  have H:=Complex.abs_im_le_norm (plusDen u n)
  simpa [plus_im,abs_of_pos (p_pos n)] using H
lemma minus_bound(u:ℝ)(n:ℕ):p n≤‖minusDen u n‖:=by
  have H:=Complex.abs_im_le_norm (minusDen u n)
  simpa [minus_im,abs_of_pos (p_pos n)] using H

lemma wave_cos_sin(φ:ℝ)(n:ℕ):
    wave φ n=(Real.cos (2*φ*p n):ℂ)+I*(Real.sin (2*φ*p n):ℂ):=by
  unfold wave
  rw [Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring
lemma wave_minus_cos_sin(φ:ℝ)(n:ℕ):
    wave (-φ) n=(Real.cos (2*φ*p n):ℂ)-I*(Real.sin (2*φ*p n):ℂ):=by
  rw [wave_cos_sin,show 2*(-φ)*p n=-(2*φ*p n) by ring,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma term_zero(φ:ℝ)(n:ℕ):
    term φ 0 n=(-2*I)*(Real.cos (2*φ*p n):ℂ)/(p n:ℂ):=by
  unfold term plusDen minusDen
  rw [wave_cos_sin,wave_minus_cos_sin]
  push_cast
  have P:((p n:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (p_pos n).ne'
  field_simp [P,Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_pow_three]
  ring

theorem term_taylor(φ u:ℝ)(n:ℕ):
    term φ u n=term φ 0 n+
      (u:ℂ)*(2*I*(Real.sin (2*φ*p n):ℂ)/(p n:ℂ)^2)+
      (u:ℂ)^2*(2*I*(Real.cos (2*φ*p n):ℂ)/(p n:ℂ)^3)+(u:ℂ)^3*rest φ u n:=by
  have A:=plus_ne u n
  have B:=minus_ne u n
  have P:((p n:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (p_pos n).ne'
  rw [term_zero]
  unfold term rest
  rw [wave_cos_sin,wave_minus_cos_sin]
  unfold plusDen at A ⊢
  unfold minusDen at B ⊢
  field_simp [P,Complex.I_ne_zero,A,B]
  ring_nf
  rw [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,
    show Complex.I^6= -1 by rw [show (6:ℕ)=2*3 by decide,pow_mul,Complex.I_sq];norm_num,Complex.I_sq]
  ring

lemma rest_bound(φ u:ℝ)(n:ℕ):‖rest φ u n‖≤2/(p n)^4:=by
  unfold rest
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_neg,wave_norm,norm_mul,norm_pow,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p_pos n)]
  have A:1/(p n^3*‖plusDen u n‖)≤1/p n^4:=by
    apply div_le_div_of_nonneg_left zero_le_one (pow_pos (p_pos n) _)
    calc
      _=p n^3*p n:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (plus_bound _ _) (by positivity [p_pos n])
  have B:1/(p n^3*‖minusDen u n‖)≤1/p n^4:=by
    apply div_le_div_of_nonneg_left zero_le_one (pow_pos (p_pos n) _)
    calc
      _=p n^3*p n:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (minus_bound _ _) (by positivity [p_pos n])
  exact (add_le_add A B).trans (le_of_eq (by ring))
def restSum(φ u:ℝ):ℂ:=∑'n:ℕ,rest φ u n
lemma rest_major:Summable (fun n:ℕ=>2/(p n)^4):=by
  have H:Summable (fun n:ℕ=>1/(p n)^4):=p_sum 4 (by decide)
  apply (H.mul_left 2).congr
  intro n;ring
lemma rest_cont(n:ℕ):Continuous (fun p:ℝ×ℝ=>rest p.1 p.2 n):=by
  unfold rest
  have U:Continuous (fun u:ℝ=>plusDen u n):=by unfold plusDen;fun_prop
  have V:Continuous (fun u:ℝ=>minusDen u n):=by unfold minusDen;fun_prop
  have P:∀u:ℝ,(I*(p n:ℂ))^3*plusDen u n≠0:=fun u=>mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (p_pos n).ne'))) (plus_ne _ _)
  have Q:∀u:ℝ,(-I*(p n:ℂ))^3*minusDen u n≠0:=fun u=>mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr (p_pos n).ne'))) (minus_ne _ _)
  have W:Continuous (fun p:ℝ×ℝ=>wave p.1 n):=by unfold wave;fun_prop
  have Z:Continuous (fun p:ℝ×ℝ=>wave (-p.1) n):=by unfold wave;fun_prop
  exact (W.neg.div (continuous_const.mul (U.comp continuous_snd)) (fun p=>P p.2)).add
    (Z.div (continuous_const.mul (V.comp continuous_snd)) (fun p=>Q p.2))

theorem actual_rest_cont:Continuous (fun p:ℝ×ℝ=>restSum p.1 p.2):=by
  apply continuousOn_univ.mp
  apply continuousOn_tsum (fun n=>(rest_cont n).continuousOn) rest_major
    (fun n p _=>rest_bound p.1 p.2 n)

#print axioms term_taylor
#print axioms actual_rest_cont
end AdS5CFT4.Localization.CurvatureTiltKernel
