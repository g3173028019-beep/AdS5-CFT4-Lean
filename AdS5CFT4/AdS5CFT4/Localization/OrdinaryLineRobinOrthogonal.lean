import AdS5CFT4.Localization.OrdinaryLineRobinMode
/-! The real disk mode pairs are genuinely orthogonal in the
circle boundary form and actual kinetic form. This checks the
diagonality behind the finite independent Gaussian determinant
rather than assigning it as an unverified spectrum. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.OrdinaryLine.Robin

def cϕ(k:ℤ)(t:ℝ):ℝ:=cos ((k:ℝ)*t)
def sϕ(k:ℤ)(t:ℝ):ℝ:=sin ((k:ℝ)*t)
theorem c_int(k:ℤ):IntervalIntegrable (cϕ k) volume 0 (2*π):=
  (show Continuous (cϕ k) by unfold cϕ;fun_prop).intervalIntegrable _ _
theorem s_int(k:ℤ):IntervalIntegrable (sϕ k) volume 0 (2*π):=
  (show Continuous (sϕ k) by unfold sϕ;fun_prop).intervalIntegrable _ _

theorem c_fourier(k:ℤ):(∫t in (0:ℝ)..2*π,cϕ k t)=if k=0 then 2*π else 0:=by
  by_cases H:k=0
  · subst k;simp [cϕ]
  · have N:(k:ℝ)≠0:=by exact_mod_cast H
    unfold cϕ
    rw [intervalIntegral.integral_comp_mul_left (f:=cos) N,integral_cos,mul_zero,sin_zero,
      show sin ((k:ℝ)*(2*π))=0 by
        rw [show (k:ℝ)*(2*π)=((2*k:ℤ):ℝ)*π by push_cast;ring,sin_int_mul_pi]]
    simp [H]
theorem s_fourier(k:ℤ):(∫t in (0:ℝ)..2*π,sϕ k t)=0:=by
  by_cases H:k=0
  · subst k;simp [sϕ]
  · have N:(k:ℝ)≠0:=by exact_mod_cast H
    unfold sϕ
    rw [intervalIntegral.integral_comp_mul_left (f:=sin) N,integral_sin,mul_zero,cos_zero,cos_int_mul_two_pi]
    simp

theorem cos_prod(n m:ℕ)(t:ℝ):trig false n t*trig false m t=
    (cϕ ((n:ℤ)-(m:ℤ)) t+cϕ ((n:ℤ)+(m:ℤ)) t)/2:=by
  simp [trig,cϕ,show ((n:ℝ)-(m:ℝ))*t=(n:ℝ)*t-(m:ℝ)*t by ring,
    show ((n:ℝ)+(m:ℝ))*t=(n:ℝ)*t+(m:ℝ)*t by ring,cos_add,cos_sub]
theorem sin_prod(n m:ℕ)(t:ℝ):trig true n t*trig true m t=
    (cϕ ((n:ℤ)-(m:ℤ)) t-cϕ ((n:ℤ)+(m:ℤ)) t)/2:=by
  simp [trig,cϕ,show ((n:ℝ)-(m:ℝ))*t=(n:ℝ)*t-(m:ℝ)*t by ring,
    show ((n:ℝ)+(m:ℝ))*t=(n:ℝ)*t+(m:ℝ)*t by ring,cos_add,cos_sub]
theorem sincos_prod(n m:ℕ)(t:ℝ):trig true n t*trig false m t=
    (sϕ ((n:ℤ)+(m:ℤ)) t+sϕ ((n:ℤ)-(m:ℤ)) t)/2:=by
  simp [trig,sϕ,show ((n:ℝ)-(m:ℝ))*t=(n:ℝ)*t-(m:ℝ)*t by ring,
    show ((n:ℝ)+(m:ℝ))*t=(n:ℝ)*t+(m:ℝ)*t by ring,sin_add,sin_sub]

theorem actual_overlap(b c:Bool){n m:ℕ}(N : 0 < n) (M : 0 < m) (D : b ≠ c ∨ n ≠ m):
    (∫t in (0:ℝ)..2*π,trig b n t*trig c m t)=0:=by
  have A:(n:ℤ)+(m:ℤ)≠0:=by omega
  cases b <;> cases c
  · have H:n≠m:=by simpa using D
    have B:(n:ℤ)-(m:ℤ)≠0:=by omega
    simp_rw [cos_prod]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (c_int _) (c_int _),
      c_fourier,c_fourier,if_neg A,if_neg B]
    simp
  · simp_rw [mul_comm (trig false n _),sincos_prod]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (s_int _) (s_int _),s_fourier,s_fourier]
    simp
  · simp_rw [sincos_prod]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (s_int _) (s_int _),s_fourier,s_fourier]
    simp
  · have H:n≠m:=by simpa using D
    have B:(n:ℤ)-(m:ℤ)≠0:=by omega
    simp_rw [sin_prod]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (c_int _) (c_int _),
      c_fourier,c_fourier,if_neg A,if_neg B]
    simp

theorem mode_cross(b c:Bool){n m:ℕ}(N : 0 < n) (M : 0 < m) (D : b ≠ c ∨ n ≠ m)(A B z:ℝ):
    (∫t in (0:ℝ)..2*π,mode b n A z t*mode c m B z t)=0:=by
  have E(t:ℝ):mode b n A z t*mode c m B z t=
      (A*B*exp (-(n:ℝ)*z)*exp (-(m:ℝ)*z))*(trig b n t*trig c m t):=by unfold mode;ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,actual_overlap b c N M D,mul_zero]

theorem kinetic_cross(b c:Bool){n m:ℕ}(N : 0 < n) (M : 0 < m) (D : b ≠ c ∨ n ≠ m)(A B z:ℝ):
    (∫t in (0:ℝ)..2*π,
      deriv (fun s=>mode b n A s t) z * deriv (fun s=>mode c m B s t) z +
      deriv (fun s=>mode b n A z s) t * deriv (fun s=>mode c m B z s) t)=0:=by
  have D':(!b)≠(!c) ∨ n≠m:=by cases b <;> cases c <;> simpa using D
  simp_rw [(modeZ b n A z _).deriv,(modeZ c m B z _).deriv,
    (modeT b n A z _).deriv,(modeT c m B z _).deriv]
  have E(t:ℝ):
      (-(n:ℝ)*mode b n A z t)*(-(m:ℝ)*mode c m B z t)+
      (sign b*(n:ℝ)*mode (!b) n A z t)*(sign c*(m:ℝ)*mode (!c) m B z t)=
      ((n:ℝ)*(m:ℝ))*(mode b n A z t*mode c m B z t)+
        (sign b*sign c*(n:ℝ)*(m:ℝ))*(mode (!b) n A z t*mode (!c) m B z t):=by ring
  simp_rw [E]
  have CI(b c:Bool):Continuous (fun t:ℝ=>mode b n A z t*mode c m B z t):=by
    cases b <;> cases c <;> simp [mode,trig] <;>fun_prop
  have B1:=((CI b c).const_mul ((n:ℝ)*(m:ℝ))).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  have B2:=((CI (!b) (!c)).const_mul (sign b*sign c*(n:ℝ)*(m:ℝ))).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  rw [intervalIntegral.integral_add B1 B2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,mode_cross b c N M D,mode_cross (!b) (!c) N M D']
  ring

#print axioms actual_overlap
#print axioms kinetic_cross
end AdS5CFT4.Localization.OrdinaryLine.Robin
