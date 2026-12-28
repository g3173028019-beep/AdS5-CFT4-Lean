import AdS5CFT4.Protected.S5FlavorMeasuredGram

/-! Literal flavor lift on each independent Gaussian edge with different
polarization at its two ends. Eliminating the flavor copies with the
actual Gaussian adjoint gives ordinary per-edge rescaling. No source
rank or color topology is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame
open scoped Classical ComplexConjugate
variable {E I K:Type*}[Fintype E][Fintype I][Fintype K]
abbrev P (E:Type*):=MvPolynomial E ℂ

def edgeRows(a:K→I→ℂ)(e:K×E)(j:I×(K×E)):ℂ:=if j.2=e then a e.1 j.1 else 0
def edgeLift(a:K→I→ℂ):P (K×E)→ₐ[ℂ]P (I×(K×E)):=lift (edgeRows a)
def edgeBack(a:K→I→ℂ):P (I×(K×E))→ₐ[ℂ]P (K×E):=lift (adjointRows (edgeRows a))
def scaleSlots(c:K→ℂ):P (K×E)→ₐ[ℂ]P (K×E):=aeval (fun e=>C (c e.1)*X e)
def flavorMetric(a b:K→I→ℂ)(k:K):ℂ:=pairing (a k) (b k)

lemma edge_X(a:K→I→ℂ)(e:K×E):edgeLift a (X e)=∑i:I,C (a e.1 i)*X (i,e):=by
 rw [edgeLift,lift_X,creation,Fintype.sum_prod_type]
 apply sum_congr rfl;intro i hi
 rw [sum_eq_single e]
 · simp [edgeRows]
 · intro j hj hne;simp [edgeRows,hne]
 · simp
lemma back_X(a:K→I→ℂ)(i:I)(e:K×E):edgeBack a (X (i,e))=C (conj (a e.1 i))*X e:=by
 rw [edgeBack,lift_X,creation,sum_eq_single e]
 · simp [adjointRows,edgeRows]
 · intro j hj hne;simp [adjointRows,edgeRows,Ne.symm hne]
 · simp
lemma physical_composition(a b:K→I→ℂ):
 (edgeBack a:P (I×(K×E))→ₐ[ℂ]P (K×E)).comp (edgeLift b)=scaleSlots (flavorMetric a b):=by
 ext e
 simp only [AlgHom.comp_apply,edge_X,map_sum,map_mul,aeval_X,scaleSlots,back_X]
 have H(c:ℂ):edgeBack a (C c:P (I×(K×E)))=C c:=by simp [edgeBack,lift]
 simp_rw [H,←mul_assoc,←C_mul,←Finset.sum_mul,←map_sum]
 unfold flavorMetric pairing;simp_rw [mul_comm (b e.1 _) (conj (a e.1 _))]

theorem exact_edge_Gaussian(a b:K→I→ℂ)(F G:P (K×E)):
 Gaussian.inner (edgeLift a F) (edgeLift b G)=Gaussian.inner F (scaleSlots (flavorMetric a b) G):=by
 rw [edgeLift,measured_lift_adjoint]
 change Gaussian.inner F ((edgeBack a:P (I×(K×E))→ₐ[ℂ]P (K×E)).comp (edgeLift b) G)=_
 rw [physical_composition]

lemma physical_edge_eval(a:K→I→ℂ)(F:P (K×E))(z:I×(K×E)→ℂ):
 eval z (edgeLift a F)=eval (fun e=>∑i:I,a e.1 i*z (i,e)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [edgeLift,lift]
 | add F G HF HG=>simp only [map_add,HF,HG]
 | mul_X F e H=>simp [map_mul,edge_X,H]

#print axioms exact_edge_Gaussian
#print axioms physical_edge_eval
end AdS5CFT4.Protected.ThreeEdgeAngular
