import AdS5CFT4.Localization.SurfaceBendingGram
import AdS5CFT4.Localization.SurfaceBendingSqrt
/-! True DBI and C4 pullback Hessian about the winding D3 at arbitrary
κ. The radial/angle determinant in C4 uses oriented Cartesian
components; rotating the spatial 2-plane has determinant +1. -/
noncomputable section
open Real Matrix Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBending
def h(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=c κ*(a κ p+d κ p)
def q(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=c κ*normgrad p+a κ p*d κ p-(b κ p)^2
def r(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=a κ p*q11 p+d κ p*q00 p-2*b κ p*q01 p
def q4(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=q00 p*q11 p-(q01 p)^2
theorem polynomial(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    radial κ ε p=quartic (c κ) (h κ p) (q κ p) (r κ p) (q4 p) ε:=by
  rw [det_exact,quartic,h,q,r,q4,normgrad_eq]
  ring
def area(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=sqrt (radial κ ε p)
def wedge(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=p 0 2*p 1 3-p 1 2*p 0 3
def pullC(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=
  jac κ ε p 0 2*jac κ ε p 1 3-jac κ ε p 1 2*jac κ ε p 0 3
def action(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=area κ ε p-pullC κ ε p
theorem C_exact(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    pullC κ ε p=κ^2+ε*κ*(p 0 2+p 1 3)+ε^2*wedge p:=by
  simp [pullC,jac,wedge]
  ring
theorem actual_C(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0):
    (rawGrad κ ε v P 2 2*rawGrad κ ε v P 3 3-
      rawGrad κ ε v P 2 3*rawGrad κ ε v P 3 2)/(v 2)^2=
      pullC κ ε (fluct (v 2) (v 3) P):=by
  let U:=fun (i:Fin 4)(b:Fin 2)↦rawGrad κ ε v P i (if b=0 then 2 else 3)/(v 2)
  have H:=rotate_det (v 3) (U 2) (U 3)
  change rotate (v 3) (U 2) 0*rotate (v 3) (U 3) 1-
      rotate (v 3) (U 2) 1*rotate (v 3) (U 3) 0 = _ at H
  dsimp [U] at H
  rw [rotate_jac κ ε v P Z 2 0,rotate_jac κ ε v P Z 3 1,
      rotate_jac κ ε v P Z 2 1,rotate_jac κ ε v P Z 3 0] at H
  unfold pullC
  rw [H]
  norm_num
  ring
theorem first_area(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (fun e↦area κ e p) (κ*(p 0 2+p 1 3)) 0:=by
  have F:(fun e↦area κ e p)=fun e↦sqrt (quartic (c κ) (h κ p) (q κ p) (r κ p) (q4 p) e):=by
    funext e;rw [area,polynomial]
  rw [F]
  have C:0<c κ:=by unfold c;positivity
  have V:quartic (c κ) (h κ p) (q κ p) (r κ p) (q4 p) 0=(c κ)^2:=by simp [quartic]
  have D:=quartic_deriv (c κ) (h κ p) (q κ p) (r κ p) (q4 p) 0
  convert D.sqrt (by rw [V];positivity : quartic (c κ) (h κ p) (q κ p) (r κ p) (q4 p) 0≠0) using 1
  rw [V,sqrt_sq C.le]
  unfold h quarticD a d
  field_simp [C.ne'];ring
theorem C_deriv(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (fun e↦pullC κ e p) (κ*(p 0 2+p 1 3)+2*ε*wedge p) ε:=by
  have F:(fun e↦pullC κ e p)=fun e↦κ^2+e*κ*(p 0 2+p 1 3)+e^2*wedge p:=funext fun e↦C_exact κ e p
  rw [F]
  have H:=hasDerivAt_id ε
  convert (((H.mul_const κ).mul_const (p 0 2+p 1 3)).const_add (κ^2)).fun_add ((H.pow 2).mul_const (wedge p)) using 1
  · funext t;simp [Pi.pow_apply] <;>ring
  · norm_num <;>ring
theorem C_Hessian(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (deriv (fun e↦pullC κ e p)) (2*wedge p) 0:=by
  rw [show deriv (fun e↦pullC κ e p)=fun e↦κ*(p 0 2+p 1 3)+2*e*wedge p by
    funext e;exact (C_deriv κ e p).deriv]
  convert (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (wedge p)).const_add (κ*(p 0 2+p 1 3)) using 1
  · funext t;simp <;>ring
  · norm_num
theorem stationarity(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (fun e↦action κ e p) 0 0:=by
  convert (first_area κ p).fun_sub (C_deriv κ 0 p) using 1 <;>simp [action]
theorem actual_area_hessian(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (deriv (fun e↦area κ e p)) (q κ p/c κ-(h κ p)^2/(4*(c κ)^3)) 0:=by
  have F:(fun e↦area κ e p)=fun e↦sqrt (quartic (c κ) (h κ p) (q κ p) (r κ p) (q4 p) e):=by
    funext e;rw [area,polynomial]
  rw [F]
  exact area_Hessian (by unfold c;positivity) _ _ _ _
theorem actual_action_hessian(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (deriv (fun e↦action κ e p))
      (dotcol p 0+dotcol p 1+(dotcol p 2+dotcol p 3-2*wedge p)/c κ) 0:=by
  have C:0<c κ:=by unfold c;positivity
  have D:ContinuousAt (fun e↦radial κ e p) 0:=by
    simp_rw [polynomial]
    unfold quartic
    fun_prop
  have Q:0<radial κ 0 p:=by rw [polynomial];simp [quartic];exact sq_pos_of_pos C
  have E:(deriv (fun e↦action κ e p))=ᶠ[𝓝 0]
      (fun e↦deriv (fun t↦area κ t p) e-deriv (fun t↦pullC κ t p) e):=by
    filter_upwards [D.eventually (lt_mem_nhds Q)] with e He
    have R:HasDerivAt (fun t↦radial κ t p) (quarticD (h κ p) (q κ p) (r κ p) (q4 p) e) e:=by
      simp_rw [polynomial];exact quartic_deriv _ _ _ _ _ _
    have S: DifferentiableAt ℝ (fun t↦area κ t p) e:=(R.sqrt He.ne').differentiableAt
    exact deriv_sub S (C_deriv κ e p).differentiableAt
  apply ((actual_area_hessian κ p).fun_sub (C_Hessian κ p)).congr_of_eventuallyEq E |>.congr_deriv
  unfold h q dotcol normgrad wedge a d b
  rw [Fin.sum_univ_four]
  unfold dotcol
  field_simp [C.ne']
  unfold c
  ring
#print axioms actual_C
#print axioms stationarity
#print axioms actual_action_hessian
end AdS5CFT4.Localization.SurfaceBending
