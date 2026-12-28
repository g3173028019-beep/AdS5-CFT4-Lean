import AdS5CFT4.Localization.OneBoxResidue
import AdS5CFT4.Localization.OneBoxCutoff
/-! Actual rational identity on the real line: no singularities from
colliding real eigenvalues in the common product; for distinct entries
it is exactly the original complex fixed-point sum's real pole shape. -/
noncomputable section
open MeasureTheory Finset Polynomial Complex
namespace AdS5CFT4.Localization.OneBox

theorem common_denominator{N:ℕ}(a:Fin N→ℝ)(x:ℝ):
    (Lagrange.nodal univ (pole a)).eval (x:ℂ)=∏i:Fin N,((1+(x-a i)^2:ℝ):ℂ):=by
  rw [Lagrange.eval_nodal,Fintype.prod_sum_type,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [pole]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem real_rational{N:ℕ}(a:Fin N→ℝ)(x:ℝ):
    (numerator a).eval (x:ℂ)/(Lagrange.nodal univ (pole a)).eval (x:ℂ)=(positiveKernel a x:ℂ):=by
  have D:(∏i:Fin N,((1+(x-a i)^2:ℝ):ℂ))≠0:=by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (show 1+(x-a i)^2≠0 by positivity)
  rw [numerator,eval_sub,common_denominator,sub_div,div_self D]
  simp only [eval_prod,eval_pow,eval_sub,eval_X,eval_C]
  rw [←prod_div_distrib]
  unfold positiveKernel profile
  push_cast
  rfl

theorem inv_twoI:(2*Complex.I)⁻¹= -Complex.I/2:=by
  rw [mul_inv_rev,Complex.inv_I]
  ring

theorem pole_pair(d:ℝ)(c:ℂ):
    (((2*Complex.I)⁻¹*star c/((d:ℂ)-Complex.I))+
     ((-(2*Complex.I))⁻¹*c/((d:ℂ)+Complex.I))).re=
      c.re*(1+d^2)⁻¹-c.im*(d/(1+d^2)):=by
  rw [inv_neg,inv_twoI]
  simp [Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.div_im]
  ring

theorem real_partialFractions{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(x:ℝ):
    positiveKernel a x=∑i:Fin N,((colourTerm a i).re*(1+(x-a i)^2)⁻¹ -
       (colourTerm a i).im*oddPole (a i) x):=by
  have E:=actual_partialFractions a A x
  rw [real_rational,Fintype.sum_sum_type,←sum_add_distrib] at E
  have R:=congrArg Complex.re E
  rw [Complex.ofReal_re,Complex.re_sum] at R
  rw [R]
  apply sum_congr rfl
  intro i _
  rw [residue_upper,residue_lower]
  simp only [pole]
  rw [show (x:ℂ)-((a i:ℂ)+Complex.I)=((x-a i:ℝ):ℂ)-Complex.I by push_cast;ring,
      show (x:ℂ)-((a i:ℂ)-Complex.I)=((x-a i:ℝ):ℂ)+Complex.I by push_cast;ring]
  exact pole_pair (x-a i) (colourTerm a i)

#print axioms real_partialFractions
end AdS5CFT4.Localization.OneBox
