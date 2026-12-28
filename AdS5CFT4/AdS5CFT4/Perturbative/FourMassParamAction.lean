import AdS5CFT4.Perturbative.FourMassCutDiscriminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Real/complex Feynman-parameter polynomial of the
actual four massless propagators. Complete the true
Lorentz square at unit total alpha, and derive its
gradient independently. No assertion of a branch point
on a chosen physical contour from this polynomial alone. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]

def weight(α:V K):K:=∑ i,α i
def center(x:Fin 4→V K)(α:V K):V K:=fun μ=>∑ i,α i*x i μ
def Fbox(x:Fin 4→V K)(α:V K):K:=(1/2)*∑ i:Fin 4,∑ j:Fin 4,α i*D x i j*α j

theorem Fbox_actual_completion(x:Fin 4→V K)(l α:V K)(W:weight α=1):
    (∑ i:Fin 4,α i*sq (l-x i))=sq (l-center x α)+Fbox x α:=by
  have E:(∑ i:Fin 4,α i*sq (l-x i))-(sq (l-center x α)+Fbox x α)=
      (weight α-1)*(sq l-(∑ i:Fin 4,α i*sq (x i))):=by
    simp [Fbox,weight,center,D,dist,sq,dot,sign,Fin.sum_univ_four]
    ring
  rw [W,sub_self,zero_mul] at E
  exact sub_eq_zero.mp E

def gradParam(x:Fin 4→V K)(α:V K):V K:=D x *ᵥ α
def pairing(a b:V K):K:=∑ i:Fin 4,a i*b i
def variation(α v:V K)(ε:K):V K:=fun i=>α i+ε*v i

theorem param_euler(x:Fin 4→V K)(α:V K):
    pairing α (gradParam x α)=2*Fbox x α:=by
  unfold pairing gradParam Fbox
  simp_rw [Matrix.mulVec, dotProduct, mul_sum]
  simp only [mul_assoc]
  ring

theorem param_exact_expand(x:Fin 4→V K)(α dir:V K)(ε:K):
    Fbox x (variation α dir ε)=Fbox x α+ε*pairing dir (gradParam x α)+ε^2*Fbox x dir:=by
  simp [Fbox,variation,pairing,gradParam,Matrix.mulVec,dotProduct,actual_box_matrix,boxMatrix,Fin.sum_univ_four]
  ring

#print axioms Fbox_actual_completion
#print axioms param_exact_expand
end AdS5CFT4.Perturbative.FourMass
