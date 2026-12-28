import AdS5CFT4.Localization.ClassicalMagneticNorm
import AdS5CFT4.Localization.CartanCameronMartin
/-! Start from the original real classical magnetic Gaussian, including
the theta tilt and two conjugate complex Weyl factors. Complete the
whole finite-dimensional Gaussian integral, then compare with the
independently measured real exponential Wilson character. -/
open Real Finset MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic
open SelectedMagnetic SelectedHermiteIntegral

def h{N:ℕ}(B:cartan N)(z:ℂ):cartan N:=fun i↦z.re*B i
def rho{N:ℕ}(e:ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℝ:=
  exp ((∑i,(z.im*B i)^2/2)+(∑i,h B z i*x i))*
    Complex.normSq (A (ν e N) B ((z.im:ℂ)*Complex.I) x)
def raw{N:ℕ}(e:ℕ)(B:cartan N)(z:ℂ):ℝ:=
  ∫x,rho e B z x ∂gaussianCartan N
lemma translated_root{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ)(x:cartan N):
    A (ν e N) B ((z.im:ℂ)*Complex.I) (x+h B z)=A (ν e N) B z x:=by
  unfold ν
  rw [shifted_root e E,shifted_root e E]
  apply congrArg (rootCplx e);funext i
  simp only [Pi.add_apply,h,Complex.ofReal_add,Complex.ofReal_mul]
  conv_rhs=>rw [←Complex.re_add_im z]
  ring
lemma complete{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ):
    raw e B z=exp (∑i,‖z‖^2*(B i)^2/2)*shiftedWeight e B z:=by
  unfold raw;simp only [rho,exp_add,mul_assoc]
  rw [integral_const_mul,CartanCameronMartin.translate (h B z)]
  simp_rw [translated_root e E];unfold shiftedWeight
  rw [←mul_assoc,←exp_add,←sum_add_distrib];congr 2
  apply sum_congr rfl;intro i _
  unfold h
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
lemma source_completed{N:ℕ}(e:ℕ)(b:cartan N):
    sourceI (ν e N) b=exp (∑i,b i^2/2)*translated e b:=by
  unfold sourceI translated
  have H:(fun x↦sourceW (ν e N) b x)=(fun x↦exp (∑i,b i*x i)*weight (ν e N) x):=by
    funext x;unfold sourceW
    rw [exp_sum,mul_comm]
  rw [H,CartanCameronMartin.translate]
theorem measured{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ):
    raw e B z=sourceI (ν e N) (fun i↦‖z‖*B i):=by
  rw [complete e E,radial_weight e E,source_completed]
  simp only [mul_pow]
lemma occupation_injective(e N:ℕ):Function.Injective (ν e N):=by
  intro i j H
  unfold ν OrientifoldHermiteParity.occupation at H
  apply Fin.ext
  omega
lemma positive_source{N:ℕ}(e:ℕ)(b:cartan N):0<sourceI (ν e N) b:=by
  have NN(h:cartan N)(x:cartan N):0≤sourceW (ν e N) h x:=by unfold sourceW weight;positivity
  have S:Function.support (sourceW (ν e N) b)=Function.support (sourceW (ν e N) 0):=by
    ext x
    simp only [Function.mem_support,sourceW,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
    have E (h:cartan N):∀a∈(univ:Finset (Fin N)),exp (h a*x a)≠0:=fun a _↦Real.exp_ne_zero _
    rw [and_iff_left (E b),and_iff_left (E 0)]
  unfold sourceI
  rw [integral_pos_iff_support_of_nonneg (NN _) (source_integrable _ _),S]
  exact (integral_pos_iff_support_of_nonneg (NN _) (source_integrable _ _)).mp
    (part_positive (ν e N) (occupation_injective e N))
theorem raw_integrable{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ):
    Integrable (rho e B z) (gaussianCartan N):=by
  by_contra H
  have Q:raw e B z=0:=integral_undef H
  rw [measured e E] at Q
  exact (positive_source e _).ne' Q
theorem normalizer{N:ℕ}(e:ℕ):
    part (ν e N)=(N.factorial:ℝ)*∏i:Fin N,((2*i.val+e).factorial:ℝ):=by
  rw [part_exact _ (occupation_injective e N)]
  rfl
#print axioms measured
#print axioms raw_integrable
#print axioms normalizer
end AdS5CFT4.Localization.ClassicalMagnetic
