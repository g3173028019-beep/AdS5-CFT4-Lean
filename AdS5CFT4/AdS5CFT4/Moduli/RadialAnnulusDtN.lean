import AdS5CFT4.Moduli.RadialAnnulusSchur
import AdS5CFT4.Moduli.RadialAnnulusBFGlue
/-! Literal 2×2 finite-wall Dirichlet-to-Neumann matrices of the
actual subtracted field (not a single-wall response inferred
from an asymptotic normalizable mode). Physical conjugate flux
is L³ times these entries in the log field normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Matrix
open scoped Matrix

def responseMat(a b:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,-b;-b,a]
def hyperMat(nu l:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=responseMat (admittance nu l) (transfer nu l)
def bfMat(l:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=responseMat (1/l) (1/l)

theorem actual_matrix_flux(a b A B:ℝ):
    responseMat a b *ᵥ ![A,B]=![a*A-b*B,a*B-b*A]:=by
  ext i
  fin_cases i <;> simp [responseMat,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring

theorem actual_hyper_DtN(nu a b A B:ℝ):
    hyperMat nu (b-a) *ᵥ ![A,B]=![-hd nu a b A B a, hd nu a b A B b]:=by
  unfold hyperMat
  rw [actual_matrix_flux]
  obtain ⟨h1,h2⟩:=exact_hyper_flux nu a b A B
  rw [h1,h2]

theorem actual_BF_DtN(a b A B:ℝ):
    bfMat (b-a) *ᵥ ![A,B]=![-affineD a b A B,affineD a b A B]:=by
  unfold bfMat
  rw [actual_matrix_flux]
  ext i
  fin_cases i <;> simp [affineD] <;>ring

theorem actual_DtN_determinant {nu l:ℝ}(np:0<nu)(lp:0<l):
    (hyperMat nu l).det=nu^2:=by
  have sp:=sinh_pos_iff.mpr (mul_pos np lp)
  unfold hyperMat responseMat admittance transfer
  rw [Matrix.det_fin_two]
  simp
  field_simp [sp.ne']
  linear_combination Real.cosh_sq_sub_sinh_sq (nu*l)

theorem bf_DtN_determinant(l:ℝ):(bfMat l).det=0:=by
  simp [bfMat,responseMat,Matrix.det_fin_two]

theorem actual_response_energy(a b A B:ℝ):
    ![A,B] ⬝ᵥ (responseMat a b *ᵥ ![A,B])=responseQuad a b A B:=by
  rw [actual_matrix_flux]
  simp [dotProduct,Fin.sum_univ_two,responseQuad]
  ring

theorem actual_hyper_matrix_action {nu a b:ℝ}(np:0<nu)(ab:a<b)(A B:ℝ):
    subtractedAction nu 0 a b (hyperSolution nu a b A B).toProfile=
      ![A,B] ⬝ᵥ (hyperMat nu (b-a) *ᵥ ![A,B]):=by
  rw [hyper_action np ab]
  unfold hyperMat
  rw [actual_response_energy]
  rfl

theorem actual_BF_matrix_action {a b:ℝ}(ab:a<b)(A B:ℝ):
    subtractedAction 0 0 a b (bfSolution a b A B).toProfile=
      ![A,B] ⬝ᵥ (bfMat (b-a) *ᵥ ![A,B]):=by
  rw [bf_action ab]
  unfold bfMat
  rw [actual_response_energy]
  unfold responseQuad
  ring

#print axioms actual_hyper_DtN
#print axioms actual_BF_DtN
#print axioms actual_DtN_determinant
#print axioms actual_hyper_matrix_action
end AdS5CFT4.Moduli.RadialAnnulus
