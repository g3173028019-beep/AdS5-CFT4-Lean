import AdS5CFT4.Perturbative.FourMassCutDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Derive all rows of the actual four-propagator
Jacobian through independent ordinary line derivatives.
The preceding determinant theorem thereby becomes the
physical maximal cut Jacobian, not merely an arbitrary
Gram discriminant matrix. Works over ℝ or ℂ (the cut
is complexified for leading singularity calculations). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [NontriviallyNormedField K] [CharZero K]

def loopVar(l w:V K)(ε:K):V K:=fun μ=>l μ+ε*w μ

theorem actual_cut_line_poly(x:Fin 4→V K)(l w:V K)(i:Fin 4)(ε:K):
    sq (loopVar l w ε-x i)=sq (l-x i)+ε*(J x l *ᵥ w) i+ε^2*sq w:=by
  simp [sq,dot,loopVar,J,Y,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem physical_cut_direction(x:Fin 4→V K)(l w:V K)(i:Fin 4):
    HasDerivAt (fun ε:K=>sq (loopVar l w ε-x i)) ((J x l *ᵥ w) i) 0:=by
  simp_rw [actual_cut_line_poly]
  have H:=((hasDerivAt_const (0:K) (sq (l-x i))).add
    ((hasDerivAt_id (0:K)).mul_const ((J x l *ᵥ w) i))).add
    (((hasDerivAt_id (0:K)).pow 2).mul_const (sq w))
  convert H using 1 <;> first | rfl | simp [id]

theorem physical_cut_partial(x:Fin 4→V K)(l:V K)(i μ:Fin 4):
    HasDerivAt (fun ε:K=>sq (loopVar l (Pi.single μ 1) ε-x i)) (J x l i μ) 0:=by
  simpa [Matrix.mulVec_single] using physical_cut_direction x l (Pi.single μ 1) i

#print axioms physical_cut_direction
#print axioms physical_cut_partial
end AdS5CFT4.Perturbative.FourMass
