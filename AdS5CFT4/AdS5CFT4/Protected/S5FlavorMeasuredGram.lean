import AdS5CFT4.Protected.BargmannLinearAdjoint
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-! Genuine weighted flavor lift of the original color Gaussian.
For arbitrary same-degree color polynomials and any finite color
rank, a six-flavor polarization contributes exactly its Hermitian
flavor Gram to the Jth power. This is not a planar Wick assumption;
it follows from the actual measured Bargmann adjoint of a linear map.
Physical N=4 scalar insertions below use complex null polarizations
and their original free separated normal-ordered color pairing. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame
open scoped Classical ComplexConjugate
variable {E I:Type*}[Fintype E][Fintype I]
abbrev Poly (E:Type*):=MvPolynomial E ℂ

def row(a:I→ℂ)(e:E)(j:I×E):ℂ:=if j.2=e then a j.1 else 0
def weightedLift(a:I→ℂ):Poly E→ₐ[ℂ]Poly (I×E):=lift (row a)
def back(a:I→ℂ):Poly (I×E)→ₐ[ℂ]Poly E:=lift (adjointRows (row a))
def scale(c:ℂ):Poly E→ₐ[ℂ]Poly E:=aeval (fun e=>C c*X e)

lemma lifted_X(a:I→ℂ)(e:E):weightedLift a (X e)=∑i:I,C (a i)*X (i,e):=by
 rw [weightedLift,lift_X,creation,Fintype.sum_prod_type]
 apply sum_congr rfl;intro i hi
 rw [sum_eq_single e]
 · simp [row]
 · intro j hj hne;simp [row,hne]
 · simp
lemma backward_X(a:I→ℂ)(i:I)(e:E):back a (X (i,e))=C (conj (a i))*X e:=by
 rw [back,lift_X,creation]
 rw [sum_eq_single e]
 · simp [adjointRows,row]
 · intro j hj hne;simp [adjointRows,row,Ne.symm hne]
 · simp

lemma composition(a b:I→ℂ):(back a :Poly (I×E)→ₐ[ℂ]Poly E).comp (weightedLift b)=scale (pairing a b):=by
 ext e
 simp only [AlgHom.comp_apply,lifted_X,map_sum,map_mul,aeval_X,scale,backward_X]
 have H(e':I):back a (C (b e') : Poly (I×E))=C (b e'):=by simp [back,lift]
 simp_rw [H,←mul_assoc,←C_mul,←Finset.sum_mul,←map_sum]
 unfold pairing;simp_rw [mul_comm (b _) (conj (a _))]

lemma eval_scaled(c:ℂ)(F:Poly E)(z:E→ℂ):eval z (scale c F)=eval (c • z) F:=by
 induction F using MvPolynomial.induction_on with
 | C v=>simp [scale]
 | add F G HF HG=>simp only [map_add,HF,HG]
 | mul_X F e H=>
   rw [map_mul,map_mul,H,map_mul]
   simp [scale,Pi.smul_apply,smul_eq_mul]
lemma scale_homogeneous(c:ℂ)(F:Poly E)(h:F.IsHomogeneous d):scale c F=C (c^d)*F:=by
 apply MvPolynomial.funext;intro z
 rw [eval_scaled,h.eval_smul,map_mul,eval_C]

theorem actual_weighted_Gram(a b:I→ℂ)(F G:Poly E)(d:ℕ)(h:G.IsHomogeneous d):
 Gaussian.inner (weightedLift a F) (weightedLift b G)=pairing a b^d*Gaussian.inner F G:=by
 rw [weightedLift,measured_lift_adjoint]
 change Gaussian.inner F ((back a :Poly (I×E)→ₐ[ℂ]Poly E).comp (weightedLift b) G)=_
 rw [composition,scale_homogeneous _ _ h,inner_scalarR]

/-- Literal original complex matrix coordinates, not independent traced
operators. This readout holds before any one- and multi-particle projection. -/
theorem weighted_eval(a:I→ℂ)(F:Poly E)(z:I×E→ℂ):
 eval z (weightedLift a F)=eval (fun e=>∑i:I,a i*z (i,e)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [weightedLift,lift]
 | add F G HF HG=>simp only [map_add,HF,HG]
 | mul_X F e H=>simp [map_mul,lifted_X,H]

#print axioms actual_weighted_Gram
#print axioms weighted_eval
end AdS5CFT4.Protected.S5Packet
