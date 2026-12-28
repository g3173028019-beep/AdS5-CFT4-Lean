import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Dimension-independent cofactor of an orthogonal conjugate
of a determinant-one inverse. No finite determinant expansion.
In the S5 application n=5 and the first frame column is Y.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix

theorem actual_conjugate_minor {n:ℕ}(Ts O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hT:Ts.det=1)(hO:Oᵀ*O=1):
    (((Oᵀ*Ts⁻¹*O).submatrix Fin.succ Fin.succ).det)=(Oᵀ*Ts*O) 0 0:=by
  let M:=Oᵀ*Ts⁻¹*O
  let C:=Oᵀ*Ts*O
  have TO:Ts⁻¹*Ts=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hT];norm_num))
  have OO:O*Oᵀ=1:=mul_eq_one_comm.mp hO
  have MC:M*C=1:=by
    unfold M C
    calc _=Oᵀ*Ts⁻¹*(O*Oᵀ)*Ts*O:=by noncomm_ring
         _=Oᵀ*(Ts⁻¹*Ts)*O:=by rw [OO,mul_one];noncomm_ring
         _=1:=by rw [TO,mul_one,hO]
  have dT:(Ts⁻¹).det=1:=by
    have H:=congrArg Matrix.det TO
    rw [Matrix.det_mul,hT,mul_one,Matrix.det_one] at H
    exact H
  have dO:(Oᵀ).det*O.det=1:=by
    have H:=congrArg Matrix.det hO
    rw [Matrix.det_mul,Matrix.det_one] at H
    exact H
  have dM:M.det=1:=by
    unfold M
    rw [Matrix.det_mul,Matrix.det_mul,dT,mul_one,dO]
  have MA:M*M.adjugate=1:=by rw [Matrix.mul_adjugate,dM,one_smul]
  have AC:M.adjugate=C:=(Matrix.inv_eq_right_inv MA).symm.trans (Matrix.inv_eq_right_inv MC)
  have A:=Matrix.adjugate_fin_succ_eq_det_submatrix M (0:Fin (n+1)) 0
  simp only [Fin.val_zero,zero_add,pow_zero,one_mul,Fin.succAbove_zero,AC] at A
  exact A.symm
#print axioms actual_conjugate_minor
end AdS5CFT4.Gauge.KKNonAbelian
