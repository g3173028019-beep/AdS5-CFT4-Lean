import AdS5CFT4.Moduli.LLMDisplacementGaussian
import AdS5CFT4.Moduli.LLMComplexSlaterGram
import Mathlib.LinearAlgebra.Vandermonde
/-! The actual filled N-body Slater determinant is a Vandermonde,
hence invariant under a common translation of its complex arguments.
The displaced determinant's remaining Gaussian-coherent factor is
precisely the normalized trace/center oscillator, not a relative
SU(N) excitation. No interacting state completion assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Displacement
open Matrix Real Complex Finset
open scoped ComplexConjugate

def groundSea {N:ℕ}(x:Fin N→ℂ):ℂ:=Ginibre.slater (fun i:Fin N=>i.val) x
def displacedSea {N:ℕ}(a:ℂ)(x:Fin N→ℂ):ℂ:=
    (Matrix.of fun i j:Fin N=>shift a (fun z=>z^i.val) (x j)).det
def center {N:ℕ}(x:Fin N→ℂ):ℂ:=(∑j,x j)/(Real.sqrt (N:ℝ):ℂ)

theorem sea_vandermonde {N:ℕ}(x:Fin N→ℂ):
    groundSea x=(Matrix.vandermonde x).det:=by
  unfold groundSea Ginibre.slater
  rw [←Matrix.det_transpose]
  rfl

theorem filled_sea_translate {N:ℕ}(a:ℂ)(x:Fin N→ℂ):
    groundSea (fun j=>x j-a)=groundSea x:=by
  rw [sea_vandermonde,sea_vandermonde]
  rw [show (fun j=>x j-a)=(fun j=>x j+(-a)) by funext j;simp [sub_eq_add_neg]]
  exact Matrix.det_vandermonde_add x (-a)

theorem displacement_factor {N:ℕ}(a:ℂ)(x:Fin N→ℂ):
    displacedSea a x=(∏j,multiplier a (x j))*groundSea x:=by
  unfold displacedSea
  have E:(Matrix.of fun i j:Fin N=>shift a (fun z=>z^i.val) (x j))=
      (Matrix.of fun i j:Fin N=>(x j-a)^i.val)*Matrix.diagonal (fun j=>multiplier a (x j)):=by
    ext i j
    simp [shift,Matrix.mul_diagonal,mul_comm]
  rw [E,Matrix.det_mul,Matrix.det_diagonal]
  change groundSea (fun j=>x j-a)*(∏j,multiplier a (x j))=_
  rw [filled_sea_translate,mul_comm]

theorem multiplier_product {N:ℕ}(a:ℂ)(x:Fin N→ℂ):
    (∏j,multiplier a (x j))=
      Complex.exp (conj a*(∑j,x j)-N*(‖a‖^2/2:ℝ)):=by
  unfold multiplier
  rw [←Complex.exp_sum]
  congr 1
  unfold exponent
  rw [sum_sub_distrib,←mul_sum]
  simp

theorem center_coherent_factor {N:ℕ}(Np:0<N)(a:ℂ)(x:Fin N→ℂ):
    multiplier ((Real.sqrt (N:ℝ):ℂ)*a) (center x)=
      Complex.exp (conj a*(∑j,x j)-N*(‖a‖^2/2:ℝ)):=by
  have sp:0<Real.sqrt (N:ℝ):=sqrt_pos.mpr (by exact_mod_cast Np)
  have S:(Real.sqrt (N:ℝ):ℂ)≠0:=by exact_mod_cast sp.ne'
  unfold multiplier exponent center
  congr 1
  rw [map_mul,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg sp.le,mul_pow,sq_sqrt (by positivity:(0:ℝ)≤N)]
  push_cast
  field_simp [S]

theorem shifted_filled_center {N:ℕ}(Np:0<N)(a:ℂ)(x:Fin N→ℂ):
    displacedSea a x=multiplier ((Real.sqrt (N:ℝ):ℂ)*a) (center x)*groundSea x:=by
  rw [displacement_factor,multiplier_product,center_coherent_factor Np]

theorem tracefree_relative_unchanged {N:ℕ}(a:ℂ)(x:Fin N→ℂ)(hx:(∑j,x j)=0):
    displacedSea a x=Complex.exp (-(N*(‖a‖^2/2:ℝ)))*groundSea x:=by
  rw [displacement_factor,multiplier_product,hx,mul_zero,zero_sub]

#print axioms filled_sea_translate
#print axioms shifted_filled_center
#print axioms tracefree_relative_unchanged
end AdS5CFT4.Moduli.LLM.Displacement
