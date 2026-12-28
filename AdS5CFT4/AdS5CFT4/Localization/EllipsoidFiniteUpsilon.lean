import AdS5CFT4.Localization.EllipsoidModeCancellation
import Mathlib.Analysis.Complex.Basic
/-! # Actual complex finite Upsilon product before pair cancellation
For the ordinary Upsilon double-lattice factor
(x+mb+n/b)(Q−x+mb+n/b), form the true truncated complex
determinants at ±iz and b±iz. Their unsimplified quotient
is exactly the earlier real corner-cancelling product. The
imaginary mass tuning follows from Q/2+im=b, not a tuned
Gaussian postulated as the original determinant.
-/
open Complex Finset
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidFiniteUpsilon
open EllipsoidModeCancellation

def Q(b:ℝ):ℝ:=b+1/b
def factor(b:ℝ)(x:ℂ)(m n:ℕ):ℂ:=
  ((level b m n:ℂ)+x)*((level b m n+Q b:ℝ)-x)
def upsilon(b:ℝ)(M K:ℕ)(x:ℂ):ℂ:=∏m∈range M,∏n∈range K,factor b x m n

def mass(b:ℝ):ℂ:= -Complex.I*((b-1/b:ℝ):ℂ)/2
theorem tuned(b:ℝ):(Q b:ℂ)/2+Complex.I*mass b=(b:ℂ):=by
  unfold mass Q
  push_cast
  linear_combination -((b:ℂ)-1/(b:ℂ))/2*Complex.I_sq

theorem vector_factor(b z:ℝ)(m n:ℕ):
    factor b (Complex.I*(z:ℂ)) m n*factor b (-Complex.I*(z:ℂ)) m n=
      ((mode b z m n*mode b z (m+1) (n+1):ℝ):ℂ):=by
  unfold factor mode Q
  rw [(mode_shifts b m n).2.2]
  push_cast
  have E:(Complex.I*(z:ℂ))^2= -(z:ℂ)^2:=by rw [mul_pow,Complex.I_sq];ring
  calc
    _=(((level b m n:ℂ))^2-(Complex.I*(z:ℂ))^2)*
      (((level b m n:ℂ)+(b:ℂ)+1/(b:ℂ))^2-(Complex.I*(z:ℂ))^2):=by ring
    _=_:=by rw [E];ring

theorem hyper_factor(b z:ℝ)(m n:ℕ):
    factor b ((b:ℂ)+Complex.I*(z:ℂ)) m n*factor b ((b:ℂ)-Complex.I*(z:ℂ)) m n=
      ((mode b z (m+1) n*mode b z m (n+1):ℝ):ℂ):=by
  unfold factor mode Q
  rw [(mode_shifts b m n).1,(mode_shifts b m n).2.1]
  push_cast
  have E:(Complex.I*(z:ℂ))^2= -(z:ℂ)^2:=by rw [mul_pow,Complex.I_sq];ring
  calc
    _=(((level b m n:ℂ)+(b:ℂ))^2-(Complex.I*(z:ℂ))^2)*
      (((level b m n:ℂ)+1/(b:ℂ))^2-(Complex.I*(z:ℂ))^2):=by ring
    _=_:=by rw [E];ring

def originalPair(b z:ℝ)(M K:ℕ):ℂ:=
  upsilon b M K (Complex.I*(z:ℂ))*upsilon b M K (-Complex.I*(z:ℂ))/
    (upsilon b M K ((Q b:ℂ)/2+Complex.I*mass b+Complex.I*(z:ℂ))*
     upsilon b M K ((Q b:ℂ)/2+Complex.I*mass b-Complex.I*(z:ℂ)))

theorem actual_pair(b z:ℝ)(M K:ℕ):originalPair b z M K=(detPair b z M K:ℂ):=by
  unfold originalPair
  simp only [tuned,upsilon,←prod_mul_distrib,←prod_div_distrib,vector_factor,hyper_factor]
  unfold detPair
  push_cast
  rfl

#print axioms actual_pair
end AdS5CFT4.Localization.EllipsoidFiniteUpsilon
