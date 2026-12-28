import AdS5CFT4.Localization.SphereGaussianPair
import Mathlib.Probability.Moments.ComplexMGF
/-! # Actual positive Gaussian realization of the complex two-matrix contractions
The local variable is complex, since self-contractions must vanish.
On the genuine product of two standard *real* Gaussians U,V, take
X=a U and Y=b(i U+V). The holomorphic bilinear moments have
YY=0 and XY=i ab, rather than an impossible positive Hermitian
covariance with a zero diagonal and nonzero cross. We evaluate the
whole complex two-source Laplace transform by real Gaussian
integrals. This is a legitimate probabilistic realization of
the analytic contractions of Giombi–Pestun Eq.4.3–4.5, not a
positive measure for the formal indefinite two-matrix action.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereComplexGaussian
open SphereGaussianPair (μ)

def X(a:ℝ)(p:ℝ×ℝ):ℂ:=(a:ℂ)*(p.1:ℂ)
def Y(b:ℝ)(p:ℝ×ℝ):ℂ:=(b:ℂ)*(Complex.I*(p.1:ℂ)+(p.2:ℂ))
def atom(z:ℂ):ℂ:=complexMGF id stdGaussian z

theorem atom_value(z:ℂ):atom z=Complex.exp (z^2/2):=by
  simpa [atom,stdGaussian] using (complexMGF_id_gaussianReal (μ:=0) (v:=1) z)

theorem atom_smooth(n:ℕ):ContDiff ℂ n atom:=by
  have H:atom=fun z ↦Complex.exp (z^2/2):=funext atom_value
  rw [H]
  fun_prop

def joint(a b:ℝ)(r s:ℂ):ℂ:=∫p:ℝ×ℝ,Complex.exp (r*X a p+s*Y b p) ∂μ

theorem factored(a b:ℝ)(r s:ℂ):
    joint a b r s=atom (r*(a:ℂ)+s*(b:ℂ)*Complex.I)*atom (s*(b:ℂ)):=by
  unfold joint
  have H(p:ℝ×ℝ):Complex.exp (r*X a p+s*Y b p)=
      Complex.exp ((r*(a:ℂ)+s*(b:ℂ)*Complex.I)*(p.1:ℂ))*Complex.exp ((s*(b:ℂ))*(p.2:ℂ)):=by
    rw [←Complex.exp_add]
    congr 1
    unfold X Y
    ring
  simp_rw [H]
  rw [integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian)
    (fun u:ℝ ↦Complex.exp ((r*(a:ℂ)+s*(b:ℂ)*Complex.I)*(u:ℂ)))
    (fun v:ℝ ↦Complex.exp ((s*(b:ℂ))*(v:ℂ)))]
  rfl

theorem exponent_reduce(a b:ℝ)(r s:ℂ):
    (r*(a:ℂ)+s*(b:ℂ)*Complex.I)^2/2+(s*(b:ℂ))^2/2=
    (r*(a:ℂ))^2/2+Complex.I*(a:ℂ)*(b:ℂ)*r*s:=by
  linear_combination ((s*(b:ℂ))^2/2)*Complex.I_sq

theorem true_joint(a b:ℝ)(r s:ℂ):
    joint a b r s=Complex.exp ((r*(a:ℂ))^2/2+Complex.I*(a:ℂ)*(b:ℂ)*r*s):=by
  rw [factored,atom_value,atom_value,←Complex.exp_add,exponent_reduce]

theorem pure_local(a b:ℝ)(s:ℂ):joint a b 0 s=1:=by simp [true_joint]

theorem atom_i(z:ℂ)(n:ℕ):Integrable (fun u:ℝ ↦(u:ℂ)^n*Complex.exp (z*(u:ℂ))) stdGaussian:=by
  have H:z.re∈interior (integrableExpSet (id:ℝ→ℝ) stdGaussian):=by simp
  simpa only [id_eq] using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet H n
theorem atom_deriv(z:ℂ)(n:ℕ):
    iteratedDeriv n atom z=∫u:ℝ,(u:ℂ)^n*Complex.exp (z*(u:ℂ)) ∂stdGaussian:=by
  have H:z.re∈interior (integrableExpSet (id:ℝ→ℝ) stdGaussian):=by simp
  exact iteratedDeriv_complexMGF H n

#print axioms factored
#print axioms true_joint
#print axioms atom_deriv
end AdS5CFT4.Localization.SphereComplexGaussian
