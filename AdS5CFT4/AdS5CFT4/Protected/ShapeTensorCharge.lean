import AdS5CFT4.Protected.ShapeTensorSpectrum
/-! Actual two-plane angular charge of the internal TT tensor.
Rotate both base point and tangent arguments by the same SO(6)
plane rotation. The tensor's charges (q+2,2,0) differ from the
single scalar harmonics' charges (k,0,0); no claim of the
complete interacting field-theory superdescendant. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Real
def rot(p q r s:ℝ)(x:V):V:=fun i=>if i=0 then p*x 0-q*x 1 else if i=1 then q*x 0+p*x 1 else
 if i=2 then r*x 2-s*x 3 else if i=3 then s*x 2+r*x 3 else x i
def phase(p q:ℝ):ℂ:=(p:ℂ)+Complex.I*(q:ℂ)
lemma original_rotation_norm(p q r s:ℝ)(hp:p^2+q^2=1)(hr:r^2+s^2=1)(x y:V):
 realDot (rot p q r s x) (rot p q r s y)=realDot x y:=by
 unfold realDot rot;norm_num [Fin.sum_univ_six]
 linear_combination (x 0*y 0+x 1*y 1)*hp+(x 2*y 2+x 3*y 3)*hr
lemma phase_Y(p q r s:ℝ)(x:V):Y (rot p q r s x)=phase p q*Y x:=by
 unfold Y pair rot phase
 norm_num [u,Fin.sum_univ_six,Complex.I_sq] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma phase_Z(p q r s:ℝ)(x:V):pair v (rot p q r s x)=phase r s*pair v x:=by
 unfold pair rot phase
 norm_num [v,Fin.sum_univ_six,Complex.I_sq] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma phase_W(p q r s:ℝ)(x a:V):
 W (rot p q r s x) (rot p q r s a)=phase p q*phase r s*W x a:=by
 simp_rw [W_read,phase_Y,phase_Z];ring
theorem actual_tensor_charge(n:ℕ)(p q r s:ℝ)(x a b:V):
 tensor n (rot p q r s x) (rot p q r s a) (rot p q r s b)=
 (phase p q)^(n+2)*(phase r s)^2*tensor n x a b:=by
 simp_rw [tensor,phase_Y,phase_W,mul_pow,pow_add];ring
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.original_rotation_norm
#print axioms AdS5CFT4.Protected.ShapeTensor.actual_tensor_charge
