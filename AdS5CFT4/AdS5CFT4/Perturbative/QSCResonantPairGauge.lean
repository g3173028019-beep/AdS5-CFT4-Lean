import AdS5CFT4.Perturbative.QSCAdaptivePairGlobalShape
import Mathlib.LinearAlgebra.Matrix.Block

/-! The only possible even-Δ resonance pairing is removed by one
literal lower-weight column shear, not by changing the physical P
source. Its determinant is one and the already normalized other
physical pair entries remain untouched. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def pairShear(t:ℂ):Mat4:=!![1,0,0,0;0,1,0,0;t,0,1,0;0,0,0,1]

theorem pairShear_zero:pairShear 0=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [pairShear,Matrix.one_apply]

theorem pairShear_det(t:ℂ):det (pairShear t)=1:=by
  have H:(pairShear t).IsLowerTriangular:=by
    intro i j L
    change i<j at L
    fin_cases i <;>fin_cases j <;>simp_all [pairShear]
  rw [det_of_isLowerTriangular _ H,Fin.prod_univ_four]
  simp [pairShear]

theorem pairShear_entry(t:ℂ)(M:Mat4)(a i:Fin 4):
    (M*pairShear t) a i=M a i+(if i=0 then t*M a 2 else 0):=by
  fin_cases i <;>simp [pairShear,Matrix.mul_apply,Fin.sum_univ_four] <;>ring

theorem resonant_pair_two_ne(p0:Vec4)(d:ℝ)(e:ℂ)(M:Mat4)(N:det M≠0)
    (H:sympPair M=resonantPhysicalPair p0 d e):
    sympPair (kinLeading p0 d) 0 3≠0 ∧ sympPair (kinLeading p0 d) 1 2≠0:=by
  have C:=sympPair_det_ne M N
  rw [H] at C
  constructor
  · intro E
    exact C (det_eq_zero_of_row_eq_zero (3:Fin 4) (fun j=>by fin_cases j <;>simp [resonantPhysicalPair,E]))
  · intro E
    exact C (det_eq_zero_of_row_eq_zero (2:Fin 4) (fun j=>by fin_cases j <;>simp [resonantPhysicalPair,E]))

theorem pairShear_congruence(M:Mat4)(t:ℂ):
    sympPair (M*pairShear t)=(pairShear t)ᵀ*sympPair M*pairShear t:=by
  unfold sympPair
  rw [transpose_mul]
  noncomm_ring

theorem resonant_pair_gauge(p0:Vec4)(d:ℝ)(e:ℂ)(M:Mat4)(N:det M≠0)
    (H:sympPair M=resonantPhysicalPair p0 d e):
    sympPair (M*pairShear (e/(sympPair (kinLeading p0 d) 1 2)))=physicalPair p0 d:=by
  have B:=(resonant_pair_two_ne p0 d e M N H).2
  rw [pairShear_congruence,H]
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [physicalPair,resonantPhysicalPair,pairShear,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_four] <;>field_simp [B] <;>ring

#print axioms pairShear_det
#print axioms resonant_pair_gauge
end AdS5CFT4.Perturbative.QSC.MixedQ
