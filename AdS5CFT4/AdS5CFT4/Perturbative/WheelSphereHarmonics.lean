import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # Real S³ angular harmonic composition for the four-spoke scalar graph

With one polar axis and a second focus at angle a, the normalized S³
two-focus integral is (2/π)sin²b db · du/2, −1<u<1. The dot product
with the second focus is cos a cos b+sin a sin b u. We prove the actual
Gegenbauer angular convolution, rather than assume its spectral factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Interval
set_option linter.unusedSimpArgs false

def wave (n:ℕ) (x:ℝ) :=(U ℝ n).eval x
def dot (a b u:ℝ) :=cos a*cos b+sin a*sin b*u
def axial (f:ℝ→ℝ) (a b:ℝ) :=(∫u in (-1:ℝ)..1,f (dot a b u))/2
def compose (f g:ℝ→ℝ) (a:ℝ) :=(2/π)*∫ b in (0:ℝ)..π,
  sin b^2*f (cos b)*axial g a b

theorem sine_wave (n:ℕ) (a:ℝ) : wave n (cos a)*sin a=sin (((n:ℝ)+1)*a):=by
  simpa only [wave,Int.cast_natCast] using U_real_cos a (n:ℤ)
theorem wave_one (n:ℕ) : wave n 1=(n:ℝ)+1:=by simp [wave,U_eval_one]
theorem wave_cont (n:ℕ) : Continuous (wave n):=(U ℝ n).continuous
theorem axial_wave (n:ℕ) {a b:ℝ} (A:sin a≠0) (B:sin b≠0) :
    axial (wave n) a b=wave n (cos a)*wave n (cos b)/((n:ℝ)+1):=by
  let k:ℝ:=(n:ℝ)+1
  let scale:=k*sin a*sin b
  let F:=fun u:ℝ=>(T ℝ ((n:ℤ)+1)).eval (dot a b u)
  have G (u:ℝ):HasDerivAt F (scale*wave n (dot a b u)) u:=by
    apply (((T ℝ ((n:ℤ)+1)).hasDerivAt (dot a b u)).comp u
      (((hasDerivAt_id u).const_mul (sin a*sin b)).const_add (cos a*cos b))).congr_deriv
    simp [T_derivative_eq_U,wave,scale,k];ring
  have C:Continuous (fun u=>scale*wave n (dot a b u)):=continuous_const.mul ((wave_cont n).comp (by unfold dot;fun_prop))
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (fun u _=>G u) (C.intervalIntegrable _ _)
  have M : dot a b 1=cos (a-b):=by simp [dot,cos_sub]
  have P : dot a b (-1)=cos (a+b):=by simp [dot,cos_add];ring
  unfold F at J;rw [intervalIntegral.integral_const_mul,M,P,T_real_cos,T_real_cos] at J
  push_cast at J
  rw [mul_sub,mul_add,cos_sub,cos_add,←sine_wave n a,←sine_wave n b] at J
  have N:k≠0:=by dsimp [k];positivity
  unfold axial;change _=wave n (cos a)*wave n (cos b)/k
  apply (eq_div_iff N).mpr
  apply mul_right_cancel₀ (mul_ne_zero A B)
  dsimp [scale] at J;linear_combination (1/2)*J

theorem cos_period (m:ℤ) : (∫ t in (0:ℝ)..π,cos ((m:ℝ)*t))=if m=0 then π else 0:=by
  by_cases H:m=0
  · subst m;simp
  have N:(m:ℝ)≠0:=by exact_mod_cast H
  have D (t:ℝ):HasDerivAt (fun y:ℝ=>sin (m*y)/m) (cos (m*t)) t:=by
    apply (((hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (m:ℝ))).div_const _).congr_deriv
    simp;field_simp [N]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (by apply Continuous.intervalIntegrable;fun_prop),if_neg H]
  simp [sin_int_mul_pi]
theorem sine_ortho (m n:ℕ) : (∫t in (0:ℝ)..π,sin (((m:ℝ)+1)*t)*sin (((n:ℝ)+1)*t))=if m=n then π/2 else 0:=by
  have E (t:ℝ) : 2*(sin (((m:ℝ)+1)*t)*sin (((n:ℝ)+1)*t))=
      cos (((m:ℤ)-(n:ℤ):ℤ)*t)-cos ((((m:ℤ)+n)+2:ℤ)*t):=by
    push_cast
    rw [show ((m:ℝ)-n)*t=((m:ℝ)+1)*t-((n:ℝ)+1)*t by ring,
      show ((m:ℝ)+n+2)*t=((m:ℝ)+1)*t+((n:ℝ)+1)*t by ring,cos_sub,cos_add];ring
  have H:=intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=π) (fun t _=>E t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    cos_period,cos_period,if_neg (show (m:ℤ)+n+2≠0 by omega)] at H
  by_cases M:m=n
  · subst n;simp at H ⊢;linarith
  · rw [if_neg M];rw [if_neg (show (m:ℤ)-n≠0 by omega)] at H;linarith

theorem convolution (m n:ℕ) {a:ℝ} (A:sin a≠0) :
    compose (wave m) (wave n) a=if m=n then wave n (cos a)/((n:ℝ)+1) else 0:=by
  unfold compose
  have E : (∫ b in (0:ℝ)..π,sin b^2*wave m (cos b)*axial (wave n) a b) =
      (wave n (cos a)/((n:ℝ)+1))*(∫b in (0:ℝ)..π,sin (((m:ℝ)+1)*b)*sin (((n:ℝ)+1)*b)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
    intro b h;dsimp only;rw [axial_wave n A (sin_pos_of_pos_of_lt_pi h.1 h.2).ne',←sine_wave m b,←sine_wave n b];ring
  rw [E,sine_ortho];split_ifs <;>field_simp [pi_ne_zero] <;>ring

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.convolution
