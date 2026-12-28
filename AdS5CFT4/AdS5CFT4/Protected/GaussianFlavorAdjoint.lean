import AdS5CFT4.Protected.BargmannLinearAdjoint

/-! Literal Gaussian flavor summation is adjoint to erasing the flavor
index for all polynomials, including polynomials involving linearly
projected color coordinates. No trace or degree assumption is needed. -/
noncomputable section
namespace AdS5CFT4.Protected.FlavorWick
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows creation measured_lift_adjoint lift_X)
open scoped Classical ComplexConjugate
variable {E κ:Type*}[Fintype E][Fintype κ]

def flavorRows(e:E)(j:κ×E):ℂ:=if j.2=e then 1 else 0
def sumFlavors: MvPolynomial E ℂ→ₐ[ℂ]MvPolynomial (κ×E) ℂ:=lift flavorRows
def eraseFlavors: MvPolynomial (κ×E) ℂ→ₐ[ℂ]MvPolynomial E ℂ:=rename Prod.snd

lemma sum_X(e:E):sumFlavors (κ:=κ) (X e)=∑k:κ,X (k,e):=by
 rw [sumFlavors,lift_X,creation,Fintype.sum_prod_type]
 apply sum_congr rfl;intro k hk
 rw [sum_eq_single e]
 · simp [flavorRows]
 · intro j hj hne;simp [flavorRows,hne]
 · simp
lemma erase_X(j:κ×E):eraseFlavors (X j)=X j.2:=by simp [eraseFlavors]
lemma adjoint_eq:lift (adjointRows (flavorRows (E:=E) (κ:=κ)))=eraseFlavors:=by
 ext j
 rw [lift_X,creation,erase_X]
 rw [sum_eq_single j.2]
 · simp [adjointRows,flavorRows]
 · intro e he hn;simp [adjointRows,flavorRows,Ne.symm hn]
 · simp

theorem actual_sum_erase(p:MvPolynomial E ℂ)(q:MvPolynomial (κ×E) ℂ):
 Gaussian.inner (sumFlavors p) q=Gaussian.inner p (eraseFlavors q):=by
 rw [sumFlavors,measured_lift_adjoint,adjoint_eq]

lemma eval_sum(p:MvPolynomial E ℂ)(z:κ×E→ℂ):
 eval z (sumFlavors p)=eval (fun e=>∑k:κ,z (k,e)) p:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [sumFlavors,lift]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p e hp=>simp [map_mul,hp,sum_X]
lemma eval_erase(p:MvPolynomial (κ×E) ℂ)(z:E→ℂ):
 eval z (eraseFlavors p)=eval (fun j=>z j.2) p:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [eraseFlavors]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p e hp=>simp [map_mul,hp,erase_X]

#print axioms actual_sum_erase
end AdS5CFT4.Protected.FlavorWick
