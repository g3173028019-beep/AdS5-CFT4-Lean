import AdS5CFT4.Gauge.STUGrandZeroThermo
import AdS5CFT4.Moduli.STUStabilityCriterion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! True grandcanonical source Jacobian kernel equals the
already independently checked full STU Hessian Schur nullspace.
Use the actual prior determinant theorem, not new thermo ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Matrix
open scoped BigOperators
theorem actual_kernel(x z:Charge)(i:Fin 3):
    ((AdS5CFT4.Moduli.STU.schurMat x)*ᵥz) i=2*B x z i:=by
  fin_cases i <;>simp [mulVec,dotProduct,Fin.sum_univ_three,AdS5CFT4.Moduli.STU.schurMat,
    AdS5CFT4.Moduli.STU.va,AdS5CFT4.Moduli.STU.vb,AdS5CFT4.Moduli.STU.vc,
    AdS5CFT4.Moduli.STU.vd,AdS5CFT4.Moduli.STU.ve,AdS5CFT4.Moduli.STU.vf,B,S] <;>ring
theorem nonzero_kernel_iff(x:Charge):
    (∃z:Charge,z≠0∧∀i,B x z i=0)↔
      2-x 0^2-x 1^2-x 2^2+x 0^2*x 1^2*x 2^2=0:=by
  have K: (∃z:Charge,z≠0∧∀i,B x z i=0)↔
      ∃z:Charge,z≠0∧(AdS5CFT4.Moduli.STU.schurMat x)*ᵥz=0:=by
    constructor
    · rintro ⟨z,N,H⟩
      refine ⟨z,N,?_⟩
      funext i;rw [actual_kernel,H i,mul_zero];rfl
    · rintro ⟨z,N,H⟩
      refine ⟨z,N,?_⟩
      intro i
      have E:=congrFun H i
      rw [actual_kernel] at E
      change 2*B x z i=0 at E
      linarith
  rw [K,Matrix.exists_mulVec_eq_zero_iff,AdS5CFT4.Moduli.STU.actual_matrix_det]
  unfold AdS5CFT4.Moduli.STU.detPolynomial
  constructor <;> intro H <;> linarith
theorem nonzero_physical_charge {K:ℝ}(hK:0<K)(x:Charge)(T:0<D x)
    (critical:2-x 0^2-x 1^2-x 2^2+x 0^2*x 1^2*x 2^2=0):
    ∃z:Charge,z≠0∧(∀i,deriv (fun t=>mu K (path x z t) i) 0=0)∧
      deriv (fun t=>twoPiT K (path x z t)) 0=0∧
      ∃i,deriv (fun t=>charge K (path x z t) i) 0≠0:=by
  obtain ⟨z,N,H⟩:=(nonzero_kernel_iff x).mpr critical
  obtain ⟨M,Temp⟩:=(actual_fixed_intensive hK x z).mp H
  refine ⟨z,N,M,Temp,?_⟩
  by_contra E
  push_neg at E
  exact N (charge_tangent_injective hK T E)
def equalX:Charge:=fun _=>1
theorem equal_critical_T: D equalX=1/2:=by norm_num [equalX,D,den]
theorem equal_kernel(z:Charge):
    (∀i,B equalX z i=0)↔z 0+z 1+z 2=0:=by
  constructor
  · intro H;have E:=H 0;simp [B,equalX,S] at E;linarith
  · intro H i;simp [B,equalX,S,H]
def equalPlane(p q:ℝ):Charge:=![p,q,-p-q]
theorem equal_plane_param(z:Charge):(∀i,B equalX z i=0)↔
    ∃p q:ℝ,z=equalPlane p q:=by
  rw [equal_kernel]
  constructor
  · intro H;refine ⟨z 0,z 1,?_⟩
    funext i;fin_cases i <;>simp [equalPlane] <;>linarith
  · rintro ⟨p,q,rfl⟩;simp [equalPlane] <;>ring
theorem equal_plane_injective:Function.Injective (fun p:ℝ×ℝ=>equalPlane p.1 p.2):=by
  intro x y H
  exact Prod.ext (by simpa [equalPlane] using congrFun H 0) (by simpa [equalPlane] using congrFun H 1)
#print axioms nonzero_kernel_iff
#print axioms nonzero_physical_charge
#print axioms equal_plane_param
end AdS5CFT4.Gauge.STUGrandZero
