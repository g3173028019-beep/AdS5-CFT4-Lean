import Mathlib
import Mathlib.LinearAlgebra.Lagrange
/-! Finite Lorentz product of arbitrary positive width and independent
real strength. Generalizes the previously checked OneBoxPartial
polynomial interpolation; no original one-box physical mass relation
(1+m²) is assumed. -/
noncomputable section
open Complex Polynomial Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
def pole{N:ℕ}(A:ℝ)(a:Fin N→ℝ):Sum (Fin N) (Fin N)→ℂ
| .inl i=>(a i:ℂ)+I*(A:ℂ)
| .inr i=>(a i:ℂ)-I*(A:ℂ)
def quad (A B a:ℝ):ℂ[X]:=(X-C (a:ℂ))^2-C ((B-A^2:ℝ):ℂ)
theorem quad_monic(A B a:ℝ):(quad A B a).Monic:=by
  unfold quad
  apply ((monic_X_sub_C (a:ℂ)).pow 2).sub_of_left
  have D:((X-C (a:ℂ))^2).degree=2:=by rw [degree_pow,degree_X_sub_C];norm_num
  rw [D]
  exact degree_C_le.trans_lt (by norm_num)
theorem quad_degree(A B a:ℝ):(quad A B a).natDegree=2:=by
  unfold quad
  have H:(Polynomial.C ((B-A^2:ℝ):ℂ)).natDegree<((X-C (a:ℂ))^2).natDegree:=by
    rw [natDegree_C,natDegree_pow,natDegree_X_sub_C] <;>decide
  rw [natDegree_sub_eq_left_of_natDegree_lt H,natDegree_pow,natDegree_X_sub_C]
def numerator{N:ℕ}(A B:ℝ)(a:Fin N→ℝ):ℂ[X]:=
  ∏i:Fin N,quad A B (a i)-Lagrange.nodal univ (pole A a)
def residue{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(i:Sum (Fin N) (Fin N)):ℂ:=
  (numerator A B a).eval (pole A a i)*Lagrange.nodalWeight univ (pole A a) i
theorem pole_injective{N:ℕ}{A:ℝ}(A0:0<A)(a:Fin N→ℝ)(H:Function.Injective a):
    Function.Injective (pole A a):=by
  intro i j E
  rcases i with i|i <;> rcases j with j|j
  · have J:=congrArg Complex.re E
    simp [pole,mul_re] at J
    exact congrArg Sum.inl (H J)
  · have J:=congrArg Complex.im E
    simp [pole,mul_im] at J
    linarith
  · have J:=congrArg Complex.im E
    simp [pole,mul_im] at J
    linarith
  · have J:=congrArg Complex.re E
    simp [pole,mul_re] at J
    exact congrArg Sum.inr (H J)
theorem not_pole{N:ℕ}{A:ℝ}(A0:0<A)(a:Fin N→ℝ)(x:ℝ)(i:Sum (Fin N) (Fin N)):
    (x:ℂ)≠pole A a i:=by
  intro E
  have H:=congrArg Complex.im E
  cases i <;> simp [pole,mul_im] at H <;> linarith
theorem numerator_degree{N:ℕ}(A B:ℝ)(a:Fin N→ℝ):
    (numerator A B a).degree<(univ:Finset (Sum (Fin N) (Fin N))).card:=by
  have M:(∏i:Fin N,quad A B (a i)).Monic:=monic_prod_of_monic _ _ (fun i _↦quad_monic A B (a i))
  have E:(∏i:Fin N,quad A B (a i)).natDegree=2*N:=by
    rw [natDegree_prod_of_monic _ _ (fun i _↦quad_monic A B (a i))]
    simp [quad_degree,mul_comm]
  have F:(Lagrange.nodal univ (pole A a)).Monic:=Lagrange.nodal_monic
  have G:(∏i:Fin N,quad A B (a i)).degree=(Lagrange.nodal univ (pole A a)).degree:=by
    rw [Lagrange.degree_nodal,degree_eq_natDegree M.ne_zero,E]
    simp [mul_two,two_mul]
  unfold numerator
  rw [←Lagrange.degree_nodal (s:=univ) (v:=pole A a),←G]
  exact degree_sub_lt_left G M.ne_zero (M.trans F.symm)
theorem actual_partial {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a)(x:ℝ):
    (numerator A B a).eval (x:ℂ)/(Lagrange.nodal univ (pole A a)).eval (x:ℂ)=
      ∑i:Sum (Fin N) (Fin N),residue A B a i/((x:ℂ)-pole A a i):=by
  have J:=Lagrange.eq_interpolate (s:=univ) (v:=pole A a) (f:=numerator A B a)
    (pole_injective A0 a H).injOn (numerator_degree A B a)
  have E:=Lagrange.eval_interpolate_not_at_node (s:=univ) (v:=pole A a) (x:=(x:ℂ))
    (fun i↦(numerator A B a).eval (pole A a i)) (fun i _↦not_pole A0 a x i)
  rw [←J] at E
  rw [E,mul_comm,mul_div_cancel_right₀ _ (Lagrange.eval_nodal_not_at_node (fun i _↦not_pole A0 a x i))]
  apply sum_congr rfl;intro i _
  unfold residue
  ring
theorem common_denominator{N:ℕ}(A:ℝ)(a:Fin N→ℝ)(x:ℝ):
    (Lagrange.nodal univ (pole A a)).eval (x:ℂ)=∏i:Fin N,(((x-a i)^2+A^2:ℝ):ℂ):=by
  rw [Lagrange.eval_nodal,Fintype.prod_sum_type,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  simp only [pole]
  push_cast
  ring_nf
  rw [I_sq]
  ring
def productKernel{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(x:ℝ):ℝ:=
  (∏i:Fin N,(1-B/((x-a i)^2+A^2)))-1
theorem actual_rational {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(x:ℝ):
    (numerator A B a).eval (x:ℂ)/(Lagrange.nodal univ (pole A a)).eval (x:ℂ)=productKernel A B a x:=by
  have D:(∏i:Fin N,(((x-a i)^2+A^2:ℝ):ℂ))≠0:=by
    apply prod_ne_zero_iff.mpr;intro i _;exact_mod_cast (show (x-a i)^2+A^2≠0 by positivity)
  rw [numerator,eval_sub,common_denominator,sub_div,div_self D]
  simp only [eval_prod,quad,eval_sub,eval_pow,eval_X,eval_C]
  rw [←prod_div_distrib]
  unfold productKernel
  push_cast
  congr 1
  apply prod_congr rfl;intro i _
  have J:(((x-a i)^2+A^2:ℝ):ℂ)≠0:=by exact_mod_cast (show (x-a i)^2+A^2≠0 by positivity)
  push_cast at J
  field_simp [J] <;>ring
#print axioms actual_partial
#print axioms actual_rational
end AdS5CFT4.Localization.RectangleMidpoint
