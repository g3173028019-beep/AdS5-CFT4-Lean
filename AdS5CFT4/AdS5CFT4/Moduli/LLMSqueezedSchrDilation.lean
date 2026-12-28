import AdS5CFT4.Moduli.LLMSqueezedSchrMoments
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Independent quantum dilation on Lebesgue-normalized oscillator
states. x=√2 q, p=−i√2 ∂x. q is stretched by k and p compressed by
1/k. This uses actual wave function derivatives and a change of measure,
not a guessed identification with the LLM area density. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Squeezed
open MeasureTheory Real

def dilatedWave(k:ℝ)(n:ℕ)(x:ℝ):ℝ:=(sqrt k)⁻¹*wave n (x/k)

theorem integral_scaled {k:ℝ}(kp:0<k)(f:ℝ→ℝ):
    (∫x:ℝ,f (x/k))=k*(∫x:ℝ,f x):=by
  simpa only [abs_of_pos kp,smul_eq_mul] using Measure.integral_comp_div f k

theorem dilated_jet(k:ℝ)(n:ℕ)(x:ℝ):
    HasDerivAt (dilatedWave k n) ((sqrt k)⁻¹*(dwave n (x/k)/k)) x:=by
  have J:=((wave_jet n (x/k)).comp x ((hasDerivAt_id x).div_const k)).const_mul (sqrt k)⁻¹
  unfold dilatedWave
  simpa only [Function.comp_def,div_eq_mul_inv,one_mul,id_eq] using J

theorem scale_square {k:ℝ}(kp:0<k):((sqrt k)⁻¹)^2=k⁻¹:=by
  rw [inv_pow,sq_sqrt kp.le]

theorem dilated_gram {k:ℝ}(kp:0<k)(n m:ℕ):
    (∫x:ℝ,dilatedWave k n x*dilatedWave k m x)=if n=m then 1 else 0:=by
  have E:(fun x:ℝ=>dilatedWave k n x*dilatedWave k m x)=
      fun x=>k⁻¹*(wave n (x/k)*wave m (x/k)):=by
    funext x;unfold dilatedWave
    calc _=((sqrt k)⁻¹)^2*(wave n (x/k)*wave m (x/k)):=by ring
         _=_:=by rw [scale_square kp]
  rw [E,integral_const_mul,integral_scaled kp (fun x=>wave n x*wave m x),wave_gram]
  rw [←mul_assoc,inv_mul_cancel₀ kp.ne',one_mul]

theorem dilated_pair_int {k:ℝ}(kp:0<k)(n m:ℕ):
    Integrable (fun x:ℝ=>dilatedWave k n x*dilatedWave k m x) volume:=by
  have E:(fun x:ℝ=>dilatedWave k n x*dilatedWave k m x)=
      fun x=>k⁻¹*(wave n (x/k)*wave m (x/k)):=by
    funext x;unfold dilatedWave
    calc _=((sqrt k)⁻¹)^2*(wave n (x/k)*wave m (x/k)):=by ring
         _=_:=by rw [scale_square kp]
  rw [E]
  exact ((wave_pair_int n m).comp_div kp.ne').const_mul _

theorem dilated_position {k:ℝ}(kp:0<k)(n:ℕ):
    (∫x:ℝ,(x*dilatedWave k n x)^2)=k^2*(2*(n:ℝ)+1):=by
  have E:(fun x:ℝ=>(x*dilatedWave k n x)^2)=
      fun x=>k*((x/k)*wave n (x/k))^2:=by
    funext x;unfold dilatedWave
    calc _=((sqrt k)⁻¹)^2*(x*wave n (x/k))^2:=by ring
         _=_:=by rw [scale_square kp];field_simp [kp.ne'] <;> ring
  rw [E,integral_const_mul,integral_scaled kp (fun x=>(x*wave n x)^2),position_moment]
  ring

theorem dilated_derivative {k:ℝ}(kp:0<k)(n:ℕ):
    (∫x:ℝ,(deriv (dilatedWave k n) x)^2)=k⁻¹^2*(2*(n:ℝ)+1)/4:=by
  have E:(fun x:ℝ=>(deriv (dilatedWave k n) x)^2)=
      fun x=>k⁻¹^3*(dwave n (x/k))^2:=by
    funext x;rw [(dilated_jet k n x).deriv,mul_pow,scale_square kp,div_eq_mul_inv]
    ring
  rw [E,integral_const_mul,integral_scaled kp (fun x=>(dwave n x)^2),derivative_moment]
  field_simp [kp.ne'] <;>ring

theorem dilated_norm_int {k:ℝ}(kp:0<k)(n:ℕ):
    Integrable (fun x:ℝ=>(x*dilatedWave k n x)^2) volume ∧
    Integrable (fun x:ℝ=>(deriv (dilatedWave k n) x)^2) volume:=by
  constructor
  · by_contra h
    have G:=dilated_position kp n
    rw [integral_undef h] at G
    exact (ne_of_gt (show 0<k^2*(2*(n:ℝ)+1) by positivity)) G.symm
  · by_contra h
    have G:=dilated_derivative kp n
    rw [integral_undef h] at G
    exact (ne_of_gt (show 0<k⁻¹^2*(2*(n:ℝ)+1)/4 by positivity)) G.symm

def dilatedQ(k:ℝ)(n:ℕ):ℝ:=(∫x:ℝ,(x*dilatedWave k n x)^2)/2
def dilatedP(k:ℝ)(n:ℕ):ℝ:=2*(∫x:ℝ,(deriv (dilatedWave k n) x)^2)

theorem true_dilation_moments {k:ℝ}(kp:0<k)(n:ℕ):
    dilatedQ k n=k^2*((n:ℝ)+1/2) ∧ dilatedP k n=k⁻¹^2*((n:ℝ)+1/2):=by
  rw [dilatedQ,dilatedP,dilated_position kp,dilated_derivative kp]
  constructor <;>ring

#print axioms dilated_jet
#print axioms dilated_gram
#print axioms dilated_pair_int
#print axioms dilated_norm_int
#print axioms true_dilation_moments
end AdS5CFT4.Moduli.LLM.Squeezed
