import AdS5CFT4.Moduli.CoulombWZEuler

/-! Actual coordinate derivative of finite exterior monomials.
Since a local coefficient expansion is a finite linear combination
of such monomials, this is the real Leibniz calculation behind the
selected Cartan representative, not an additional gauge-theory
hypothesis. The wedge products are in Mathlib's genuine exterior
algebra and coordinate derivatives are HasDerivAt-certified. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open ExteriorAlgebra Finset
open scoped BigOperators

def wordForm {k:ℕ}(w:Fin k→Ix):Form:=
  ExteriorAlgebra.ιMulti ℝ k (fun j=>covector (w j))
def basisForm(i:Ix):Form:=oneForm (covector i)
def coordPartial (f:Chart→ℝ)(z:Chart)(i:Ix):ℝ:=
  deriv (fun t=>f (Function.update z i t)) (z i)
def mono {k:ℕ}(f:Chart→ℝ)(w:Fin k→Ix)(z:Chart):Form:=f z • wordForm w
def dMono {k:ℕ}(f:Chart→ℝ)(w:Fin k→Ix)(z:Chart):Form:=
  ∑i:Ix,coordPartial f z i • (basisForm i*wordForm w)

theorem word_append {k l:ℕ}(w:Fin k→Ix)(v:Fin l→Ix):
    wordForm (Fin.append w v)=wordForm w*wordForm v:=by
  unfold wordForm
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro t <;>simp

theorem partial_mul (f g:Chart→ℝ)(z:Chart)
    (df:∀i:Ix,DifferentiableAt ℝ (fun t=>f (Function.update z i t)) (z i))
    (dg:∀i:Ix,DifferentiableAt ℝ (fun t=>g (Function.update z i t)) (z i))
    (i:Ix):
    coordPartial (fun z=>f z*g z) z i=coordPartial f z i*g z+f z*coordPartial g z i:=by
  unfold coordPartial
  have H:=(df i).hasDerivAt.fun_mul (dg i).hasDerivAt
  rw [Function.update_eq_self] at H
  exact H.deriv

theorem word_shift_one(w:Fin 1→Ix)(i:Ix):
    basisForm i*wordForm w=(-1:ℝ) • (wordForm w*basisForm i):=by
  unfold basisForm wordForm oneForm
  have H:=ExteriorAlgebra.ι_mul_ιMulti_anticomm ℝ (covector i)
    (fun j:Fin 1=>covector (w j))
  simpa using H

theorem word_shift_two(w:Fin 2→Ix)(i:Ix):
    basisForm i*wordForm w=(1:ℝ) • (wordForm w*basisForm i):=by
  unfold basisForm wordForm oneForm
  have H:=ExteriorAlgebra.ι_mul_ιMulti_anticomm ℝ (covector i)
    (fun j:Fin 2=>covector (w j))
  simpa using H

theorem dMono_product {k l:ℕ}(f g:Chart→ℝ)(w:Fin k→Ix)(v:Fin l→Ix)(z:Chart)
    (df:∀i:Ix,DifferentiableAt ℝ (fun t=>f (Function.update z i t)) (z i))
    (dg:∀i:Ix,DifferentiableAt ℝ (fun t=>g (Function.update z i t)) (z i))
    (s:ℝ)(hs:∀i:Ix,basisForm i*wordForm w=s • (wordForm w*basisForm i)):
    dMono (fun z=>f z*g z) (Fin.append w v) z=
      dMono f w z*mono g v z+s • (mono f w z*dMono g v z):=by
  unfold dMono mono
  simp only [word_append,partial_mul f g z df dg,add_smul,sum_add_distrib,sum_mul,mul_sum,smul_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
    congr 1
    ring
  · apply sum_congr rfl
    intro i _
    rw [←mul_assoc (basisForm i),hs i]
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
    congr 1
    ring

theorem dMono_add {k:ℕ}(f g:Chart→ℝ)(w:Fin k→Ix)(z:Chart)
    (df:∀i:Ix,DifferentiableAt ℝ (fun t=>f (Function.update z i t)) (z i))
    (dg:∀i:Ix,DifferentiableAt ℝ (fun t=>g (Function.update z i t)) (z i)):
    dMono (fun z=>f z+g z) w z=dMono f w z+dMono g w z:=by
  unfold dMono
  have H(i:Ix):coordPartial (fun z=>f z+g z) z i=coordPartial f z i+coordPartial g z i:=
    ((df i).hasDerivAt.fun_add (dg i).hasDerivAt).deriv
  simp_rw [H,add_smul,sum_add_distrib]

/-- The actual mixed coordPartial cancellation of a local scalar coefficient
in the double exterior derivative, with equality of mixed partials as
the precise calculus hypothesis. -/
theorem dSquared_coefficient {k:ℕ}(f:Chart→ℝ)(w:Fin k→Ix)(z:Chart)
    (mixed:∀i j:Ix,coordPartial (fun y=>coordPartial f y j) z i=
      coordPartial (fun y=>coordPartial f y i) z j):
    (∑i:Ix,∑j:Ix,coordPartial (fun y=>coordPartial f y j) z i •
      (basisForm i*basisForm j*wordForm w))=0:=by
  let T:Form:=∑i:Ix,∑j:Ix,coordPartial (fun y=>coordPartial f y j) z i •
      (basisForm i*basisForm j*wordForm w)
  have E:T= -T:=by
    calc
      T=∑i:Ix,∑j:Ix,coordPartial (fun y=>coordPartial f y i) z j •
        (basisForm j*basisForm i*wordForm w):=by unfold T;exact sum_comm
      _=∑i:Ix,∑j:Ix,-(coordPartial (fun y=>coordPartial f y j) z i •
        (basisForm i*basisForm j*wordForm w)):=by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [mixed j i]
        have H:basisForm j*basisForm i= -(basisForm i*basisForm j):=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℝ) (covector j) (covector i))
        rw [H,neg_mul,smul_neg]
      _= -T:=by unfold T;simp only [sum_neg_distrib]
  have F:(2:ℝ) • T=0:=by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp E
  exact (smul_eq_zero.mp F).resolve_left (by norm_num)

#print axioms partial_mul
#print axioms dMono_product
#print axioms dMono_add
#print axioms dSquared_coefficient
end AdS5CFT4.Moduli.CoulombWZ.Angular
