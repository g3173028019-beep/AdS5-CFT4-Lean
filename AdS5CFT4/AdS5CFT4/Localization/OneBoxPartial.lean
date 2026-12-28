import AdS5CFT4.Localization.OneBoxMass
import Mathlib.LinearAlgebra.Lagrange

/-! # The collision-sensitive one-box colour sum as true finite residues
The rational real kernel is the difference of the common denominator and
the product of squared shifted numerators. Both polynomials are monic,
so their difference has lower degree. Its partial fractions therefore
follow from actual Lagrange interpolation, without a complex contour
or an assertion about large circles. -/
noncomputable section
open Complex Finset Polynomial
namespace AdS5CFT4.Localization.OneBox

def pole{N:ℕ}(a:Fin N→ℝ):Sum (Fin N) (Fin N)→ℂ
| .inl i=>(a i:ℂ)+Complex.I
| .inr i=>(a i:ℂ)-Complex.I

def numerator{N:ℕ}(a:Fin N→ℝ):ℂ[X]:=
  Lagrange.nodal univ (pole a) - ∏i:Fin N,(X-C (a i:ℂ))^2

def residue{N:ℕ}(a:Fin N→ℝ)(i:Sum (Fin N) (Fin N)):ℂ:=
  (numerator a).eval (pole a i)*Lagrange.nodalWeight univ (pole a) i

theorem pole_injective{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):Function.Injective (pole a):=by
  intro i j E
  rcases i with i|i <;> rcases j with j|j
  · have H:=congrArg Complex.re E
    simp [pole] at H
    exact congrArg Sum.inl (A H)
  · have H:=congrArg Complex.im E
    norm_num [pole] at H
  · have H:=congrArg Complex.im E
    norm_num [pole] at H
  · have H:=congrArg Complex.re E
    simp [pole] at H
    exact congrArg Sum.inr (A H)

theorem not_pole{N:ℕ}(a:Fin N→ℝ)(x:ℝ)(i:Sum (Fin N) (Fin N)):(x:ℂ)≠pole a i:=by
  intro E
  have H:=congrArg Complex.im E
  cases i <;> norm_num [pole] at H

theorem numerator_degree{N:ℕ}(a:Fin N→ℝ):(numerator a).degree<(univ:Finset (Sum (Fin N) (Fin N))).card:=by
  have M:(∏i:Fin N,(X-C (a i:ℂ))^2).Monic:=
    monic_prod_of_monic _ _ (fun i _↦(monic_X_sub_C (a i:ℂ)).pow 2)
  have E:(∏i:Fin N,(X-C (a i:ℂ))^2).natDegree=2*N:=by
    rw [natDegree_prod_of_monic _ _ (fun i _↦(monic_X_sub_C (a i:ℂ)).pow 2)]
    simp [natDegree_pow]
    omega
  have F:(Lagrange.nodal univ (pole a)).Monic:=Lagrange.nodal_monic
  have G:(Lagrange.nodal univ (pole a)).degree=(∏i:Fin N,(X-C (a i:ℂ))^2).degree:=by
    rw [Lagrange.degree_nodal,degree_eq_natDegree M.ne_zero,E]
    simp [mul_two,two_mul]
  unfold numerator
  rw [←Lagrange.degree_nodal (s:=univ) (v:=pole a)]
  exact degree_sub_lt_left G F.ne_zero (F.trans M.symm)

theorem numerator_eval{N:ℕ}(a:Fin N→ℝ)(i:Sum (Fin N) (Fin N)):
    (numerator a).eval (pole a i)= -(∏j:Fin N,(pole a i-(a j:ℂ))^2):=by
  simp [numerator,Lagrange.eval_nodal_at_node (mem_univ i),eval_prod]

theorem actual_partialFractions{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(x:ℝ):
    (numerator a).eval (x:ℂ)/(Lagrange.nodal univ (pole a)).eval (x:ℂ)=
      ∑i:Sum (Fin N) (Fin N),residue a i/((x:ℂ)-pole a i):=by
  have H:=Lagrange.eq_interpolate (s:=univ) (v:=pole a) (f:=numerator a)
    (pole_injective a A).injOn (numerator_degree a)
  have E:=Lagrange.eval_interpolate_not_at_node (s:=univ) (v:=pole a)
    (x:=(x:ℂ)) (fun i↦(numerator a).eval (pole a i)) (fun i _↦not_pole a x i)
  rw [←H] at E
  rw [E,mul_comm,mul_div_cancel_right₀ _ (Lagrange.eval_nodal_not_at_node (fun i _↦not_pole a x i))]
  apply sum_congr rfl
  intro i _
  unfold residue
  ring

#print axioms actual_partialFractions
end AdS5CFT4.Localization.OneBox
