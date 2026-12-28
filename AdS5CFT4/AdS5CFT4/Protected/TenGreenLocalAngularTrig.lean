import AdS5CFT4.Protected.TenGreenLocalAngularAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! The original order-two Gegenbauer harmonic on the physical
sphere, now in an exact finite trigonometric formula. The actual
coincident value is separately evaluated by finite polynomial sums. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open AdS5CFT4.Moduli.Multipoles Complex

def phase(t:ℝ):ℂ:=cexp ((t:ℂ)*I)
lemma phase_read(t:ℝ):phase t=(Real.cos t:ℂ)+(Real.sin t:ℂ)*I:=by
 rw [phase,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
lemma phase_add(t:ℝ):phase t+phase (-t)=2*(Real.cos t:ℂ):=by
 rw [phase_read,phase_read];simp;ring
lemma phase_sub(t:ℝ):phase (-t)-phase t= -2*I*(Real.sin t:ℂ):=by
 rw [phase_read,phase_read];simp;ring
lemma phase_prod(t:ℝ):phase t*phase (-t)=1:=by
 rw [phase,phase,←Complex.exp_add]
 simp [←add_mul]
lemma phase_pow(t:ℝ)(m:ℕ):phase t^m=phase ((m:ℝ)*t):=by
 rw [phase,phase,←Complex.exp_natCast_mul]
 push_cast;ring
lemma w_pow(t:ℝ)(m:ℕ):phase (-t)^m=phase (-((m:ℝ)*t)):=by rw [phase_pow,mul_neg]

lemma one_diag(k:ℕ):oneWeighted k 1 1=((k:ℂ)+1)*(k+2)/2:=by
 induction k with
 | zero=>norm_num [oneWeighted]
 | succ k ih=>rw [one_step,ih];simp;ring

theorem gegen_diag(k:ℕ):
 gegen k (1:ℂ) 1=((k:ℂ)+1)*(k+2)*(k+3)/6:=by
 rw [actual_gegen_roots k 1 1 1 (by norm_num) (by norm_num)]
 induction k with
 | zero=>norm_num [twoWeighted]
 | succ k ih=>rw [two_step,ih,one_diag];simp;ring

theorem actual_trig(k:ℕ){t:ℝ}(h:Real.sin t≠0):
 gegen k (Real.cos t:ℂ) 1=
 ((Real.sin (((k:ℝ)+2)*t):ℂ)*(Real.cos t:ℂ)-
   ((k:ℂ)+2)*(Real.cos (((k:ℝ)+2)*t):ℂ)*(Real.sin t:ℂ))/(2*(Real.sin t:ℂ)^3):=by
 let z:=phase t
 let w:=phase (-t)
 have H:=two_closed k z w
 rw [←actual_gegen_roots k z w (Real.cos t) (phase_add t) (phase_prod t)] at H
 have E:((k:ℂ)+1)*w^(k+3)-((k:ℂ)+3)*z*w^(k+2)+
  ((k:ℂ)+3)*w*z^(k+2)-((k:ℂ)+1)*z^(k+3)=
  ((k:ℂ)+2)*(w^(k+2)+z^(k+2))*(w-z)-(w+z)*(w^(k+2)-z^(k+2)):=by
    rw [show k+3=k+2+1 by omega,pow_succ w (k+2),pow_succ z (k+2)];ring
 rw [E] at H
 have A:z+w=2*(Real.cos t:ℂ):=phase_add t
 have B:w-z= -2*I*(Real.sin t:ℂ):=phase_sub t
 have C:w^(k+2)+z^(k+2)=2*(Real.cos (((k:ℝ)+2)*t):ℂ):=by
   unfold w z
   rw [w_pow,phase_pow,add_comm]
   exact (by simpa only [Nat.cast_add,Nat.cast_ofNat] using phase_add (((k:ℝ)+2)*t))
 have D:w^(k+2)-z^(k+2)= -2*I*(Real.sin (((k:ℝ)+2)*t):ℂ):=by
   unfold w z
   rw [w_pow,phase_pow]
   exact (by simpa only [Nat.cast_add,Nat.cast_ofNat] using phase_sub (((k:ℝ)+2)*t))
 rw [B,C,D,add_comm w z,A] at H
 have hs:(Real.sin t:ℂ)≠0:=by exact_mod_cast h
 have I3:I^3= -I:=by rw [pow_succ,I_sq];ring
 have M:(-2*I*(Real.sin t:ℂ))^3=8*I*(Real.sin t:ℂ)^3:=by
   rw [mul_pow,mul_pow,I3];ring
 rw [M] at H
 -- Exact division by the now explicitly nonzero separated angular root.
 apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hs))).2
 apply mul_left_cancel₀ (show (4*I:ℂ)≠0 by exact mul_ne_zero (by norm_num) I_ne_zero)
 linear_combination (norm:=ring_nf) H

#print axioms gegen_diag
#print axioms actual_trig
end AdS5CFT4.Protected.TenGreen.Local
