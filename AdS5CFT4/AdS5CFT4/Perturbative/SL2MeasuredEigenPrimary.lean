import AdS5CFT4.Perturbative.SL2RaiseMatrix
import AdS5CFT4.Perturbative.SL2TraceJets
import Mathlib.Algebra.Polynomial.Roots
/-! Link the original functional primary eigenvalue to the
literal finite occupation matrix at every total degree.
Coefficient injectivity uses real polynomial evaluation,
not extrapolation from small spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix
open scoped Interval Polynomial

def shape(n:ℕ)(v:Fin (n+1)→ℝ)(x y:ℝ):ℝ:=
  ∑ i:Fin (n+1),v i*mon i.val (n-i.val) x y

theorem line_linear(n:ℕ)(v:Fin (n+1)→ℝ)(x y:ℝ):
    lineKernel (shape n v) x y=shape n (occupation n *ᵥ v) x y:=by
  have E:(fun a:ℝ=> (2*shape n v x y-shape n v ((1-a)*x+a*y) y-
    shape n v x ((1-a)*y+a*x))/a)=fun a=>∑ j:Fin (n+1),v j*
      (shiftLeg j.val (n-j.val) x y a+shiftLeg (n-j.val) j.val y x a):=by
    funext a
    unfold shape shiftLeg mon
    simp_rw [mul_sum,←sum_sub_distrib,sum_div]
    apply sum_congr rfl;intro j _;ring
  unfold lineKernel
  rw [E,intervalIntegral.integral_finsetSum (f:=fun j a=>v j*
      (shiftLeg j.val (n-j.val) x y a+shiftLeg (n-j.val) j.val y x a))]
  · have H(j:Fin (n+1)):(∫ a in 0..1,
      v j*(shiftLeg j.val (n-j.val) x y a+shiftLeg (n-j.val) j.val y x a))=
      v j*∑ i:Fin (n+1),h n i.val j.val*mon i.val (n-i.val) x y:=by
      rw [intervalIntegral.integral_const_mul,
        Fin.sum_univ_eq_sum_range (fun i=>h n i j.val*mon i (n-i) x y) (n+1),←measured_column n j.val (by omega)]
      unfold lineKernel
      congr 1;apply intervalIntegral.integral_congr
      intro a _;unfold shiftLeg mon;ring
    rw [sum_congr rfl (fun j _=>H j)]
    unfold shape Matrix.mulVec dotProduct occupation
    simp_rw [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  · intro j _
    exact ((shiftLeg_integrable j.val (n-j.val) x y).add
      (shiftLeg_integrable (n-j.val) j.val y x)).const_mul (v j)

def primaryVec(n:ℕ)(i:Fin (n+1)):ℝ:=weight n i.val

theorem primary_shape(n:ℕ)(x y:ℝ):shape n (primaryVec n) x y=primary n x y:=by
  unfold shape primaryVec mon
  rw [Fin.sum_univ_eq_sum_range (fun i=>weight n i*(x^i*y^(n-i))) (n+1),primary_coeffs]
  apply sum_congr rfl;intro j _;ring

def shapePoly(n:ℕ)(v:Fin (n+1)→ℝ):ℝ[X]:=
  ∑ i:Fin (n+1),Polynomial.monomial i.val (v i)

theorem shapePoly_coeff(n:ℕ)(v:Fin (n+1)→ℝ)(i:Fin (n+1)):
    (shapePoly n v).coeff i.val=v i:=by
  unfold shapePoly
  rw [show (∑j:Fin (n+1),Polynomial.monomial j.val (v j)).coeff i.val=
      ∑j:Fin (n+1),(Polynomial.monomial j.val (v j)).coeff i.val by
      exact map_sum (Polynomial.lcoeff ℝ i.val) _ _]
  rw [sum_eq_single i]
  · simp
  · intro j _ J
    simp [Polynomial.coeff_monomial,show j.val≠i.val from fun e=>J (Fin.ext e)]
  · simp

theorem shapePoly_eval(n:ℕ)(v:Fin (n+1)→ℝ)(x:ℝ):(shapePoly n v).eval x=shape n v x 1:=by
  simp [shapePoly,shape,mon,Polynomial.eval_finsetSum]

theorem shape_injective(n:ℕ):Function.Injective (shape n):=by
  intro u v E
  have P:shapePoly n u=shapePoly n v:=by
    apply Polynomial.funext
    intro x;rw [shapePoly_eval,shapePoly_eval,E]
  funext i
  have H:=congrArg (fun p:ℝ[X]=>p.coeff i.val) P
  simpa [shapePoly_coeff] using H

theorem primary_matrix_eigen(n:ℕ):
    occupation n *ᵥ primaryVec n=(2*(harmonic n:ℝ)) • primaryVec n:=by
  apply shape_injective n
  funext x y
  rw [←line_linear,show shape n (primaryVec n)=primary n by funext a b;exact primary_shape n a b,
    measured_line]
  rw [←primary_shape n x y]
  unfold shape
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum] 

theorem primary_matrix_nonzero(n:ℕ):primaryVec n≠0:=by
  intro E
  have H:=congrArg (fun v:Fin (n+1)→ℝ=>v (Fin.last n)) E
  simp [primaryVec,weight] at H

#print axioms line_linear
#print axioms primary_matrix_eigen
end AdS5CFT4.Perturbative.SL2
