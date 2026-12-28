import AdS5CFT4.Perturbative.O6HoleChannelFactors
import AdS5CFT4.Perturbative.O6HoleStrongGamma
import AdS5CFT4.Perturbative.SO6RMatrixAction
/-! Combine the actual vector flavor tensor with the
strong-coupling O(6) scalar phase. Real rapidity unitarity
is genuine operator inversion; selected real-to-crossed
matrix crossing interchanges the permutation and trace
coefficients as required for a self-conjugate vector. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Holes
open Complex SO6R

def coeffA(z:ℂ):ℂ:=strongScalar z*z/(z-I)
def coeffB(z:ℂ):ℂ:=strongScalar z*(-I)/(z-I)
def coeffC(z:ℂ):ℂ:=strongScalar z*I*z/((z-I)*(z-2*I))

theorem matrix_coeff_cross(z:ℝ)(Z:z≠0):
    coeffA (2*I-z)=coeffA z ∧ coeffB (2*I-z)=coeffC z ∧ coeffC (2*I-z)=coeffB z:=by
  have A:((z:ℂ)-I)≠0:=by simpa using den_ne z 1 (by norm_num)
  have B:((z:ℂ)-2*I)≠0:=by simpa using den_ne z 2 (by norm_num)
  have C:(z:ℂ)≠0:=by exact_mod_cast Z
  have D:2*I-(z:ℂ)-I≠0:=by
    intro H;have E:=congrArg Complex.im H;norm_num at E
  have E:2*I-(z:ℂ)-2*I≠0:=by
    intro H;apply C;linear_combination -H
  unfold coeffA coeffB coeffC
  rw [strong_crossing z]
  refine ⟨?_,?_,?_⟩ <;>
    field_simp [A,B,C,D,E] <;> ring

def scalarMatrix(z:ℝ)(f:Pair ℂ):Pair ℂ:=(strongScalar z) • rationalMatrix z f

def normDen(z:ℝ):ℂ:=(I*(z:ℂ)+1)*(I*(z:ℂ)+2)

theorem normDen_ne(z:ℝ):normDen z≠0:=by
  apply mul_ne_zero
  · intro H;have E:=congrArg Complex.re H;norm_num [Complex.mul_re] at E
  · intro H;have E:=congrArg Complex.re H;norm_num [Complex.mul_re] at E

theorem scalarMatrix_read(z:ℝ)(f:Pair ℂ):
    scalarMatrix z f=(strongScalar z/normDen z) • R (I*(z:ℂ)) f:=by
  funext a b
  simp only [scalarMatrix,Pi.smul_apply,smul_eq_mul,rational_from_R,normDen]
  ring

theorem normDen_pair(z:ℝ):normDen z*normDen (-z)=(1-(I*(z:ℂ))^2)*(4-(I*(z:ℂ))^2):=by
  unfold normDen
  push_cast
  ring

theorem actual_matrix_unitarity(z:ℝ)(f:Pair ℂ):scalarMatrix z (scalarMatrix (-z) f)=f:=by
  rw [scalarMatrix_read,scalarMatrix_read]
  have H: R (I*(z:ℂ)) ((strongScalar (-z:ℝ)/normDen (-z)) • R (I*((-z:ℝ):ℂ)) f)=
      (strongScalar (-z:ℝ)/normDen (-z)) • R (I*(z:ℂ)) (R (I*((-z:ℝ):ℂ)) f):=
    (pairLinear (I*(z:ℂ))).map_smul _ _
  rw [H,smul_smul]
  rw [show I*((-z:ℝ):ℂ)= -(I*(z:ℂ)) by push_cast;ring,SO6R.inversion]
  have J:(strongScalar z/normDen z)*(strongScalar (-z:ℝ)/normDen (-z))=
      1/(normDen z*normDen (-z)):=by
    rw [div_mul_div_comm,Complex.ofReal_neg,strong_unitarity]
  rw [J,normDen_pair]
  funext a b
  simp only [Pi.smul_apply,smul_eq_mul]
  have P: (1-(I*(z:ℂ))^2)*(4-(I*(z:ℂ))^2)≠0:=by
    rw [←normDen_pair]
    exact mul_ne_zero (normDen_ne z) (normDen_ne (-z))
  rw [one_div]
  exact inv_mul_cancel_left₀ P _

#print axioms matrix_coeff_cross
#print axioms actual_matrix_unitarity
end AdS5CFT4.Perturbative.O6Holes
