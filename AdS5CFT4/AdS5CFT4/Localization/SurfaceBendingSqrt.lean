import Mathlib
/-! Exact local area Hessian for a quartic positive determinant
polynomial; no differentiation of a formal expansion. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBending
def quartic(c h q r s e:ℝ):ℝ:=c^2+h*e+q*e^2+r*e^3+s*e^4
def quarticD(h q r s e:ℝ):ℝ:=h+2*q*e+3*r*e^2+4*s*e^3
theorem quartic_deriv(c h q r s e:ℝ):
    HasDerivAt (quartic c h q r s) (quarticD h q r s e) e:=by
  have H:=hasDerivAt_id e
  convert ((((H.const_mul h).const_add (c^2)).fun_add ((H.pow 2).const_mul q)).fun_add
      ((H.pow 3).const_mul r)).fun_add ((H.pow 4).const_mul s) using 1
  · funext t;simp [quartic] <;>ring
  · norm_num [quarticD] <;>ring
theorem quarticD_deriv(h q r s:ℝ):
    HasDerivAt (quarticD h q r s) (2*q) 0:=by
  have H:=hasDerivAt_id (0:ℝ)
  convert ((((H.const_mul (2*q)).const_add h).fun_add ((H.pow 2).const_mul (3*r))).fun_add
    ((H.pow 3).const_mul (4*s))) using 1
  · funext t;simp [quarticD] <;>ring
  · norm_num [id_eq]
theorem area_Hessian {c:ℝ}(C:0<c)(h q r s:ℝ):
    HasDerivAt (deriv (fun e↦sqrt (quartic c h q r s e)))
      (q/c-h^2/(4*c^3)) 0:=by
  have P:quartic c h q r s 0=c^2:=by simp [quartic]
  have Q:0<quartic c h q r s 0:=P ▸ (by positivity)
  have D:HasDerivAt (quartic c h q r s) h 0:=by
    simpa [quarticD] using quartic_deriv c h q r s 0
  have V:HasDerivAt (fun e↦sqrt (quartic c h q r s e)) (h/(2*c)) 0:=by
    convert D.sqrt Q.ne' using 1
    rw [P,sqrt_sq C.le]
  have H:HasDerivAt (fun e↦quarticD h q r s e/(2*sqrt (quartic c h q r s e)))
      (q/c-h^2/(4*c^3)) 0:=by
    have B:2*sqrt (quartic c h q r s 0)≠0:=by rw [P,sqrt_sq C.le];positivity
    convert (quarticD_deriv h q r s).fun_div (V.const_mul 2) B using 1
    rw [P,sqrt_sq C.le]
    simp [quarticD]
    field_simp [C.ne'];ring
  apply H.congr_of_eventuallyEq
  filter_upwards [(D.continuousAt.eventually (lt_mem_nhds Q))] with e E
  exact ((quartic_deriv c h q r s e).sqrt E.ne').deriv
#print axioms area_Hessian
end AdS5CFT4.Localization.SurfaceBending
