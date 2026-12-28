import AdS5CFT4.Localization.PilchWarnerFlow
/-! # Actual second proper-coordinate derivatives of the PW flow
The original canonical V=|∇U|²/2−U²/3 and proper radial chart were
defined independently. Differentiate the actual gradients along
the original c solution, using genuine chain derivatives, then use
neighborhood equality to differentiate the actual first radial
derivatives. Verify both scalar Euler equations and both reduced
Einstein equations in this nondegenerate chart. No arbitrary
superpotential ansatz or independent PDE-existence claim is made.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerSecondOrder
open PilchWarnerFlow PilchWarnerPotential

def second(L:ℝ)(f:ℝ→ℝ)(c:ℝ):ℝ:=derivative L (derivative L f) c
def kinetic(L c:ℝ):ℝ:=derivative L x c^2+derivative L y c^2

theorem R_path {c:ℝ}(C:1<c):
    HasDerivAt (fun t ↦R (x t)) (R (x c)/sqrt 6*deriv x c) c:=by
  have H:HasDerivAt x (deriv x c) c:=by rw [(x_jet C).deriv];exact x_jet C
  exact (R_jet (x c)).comp c H

theorem cosh_path {c:ℝ}(C:1<c):
    HasDerivAt (fun t ↦cosh (y t/sqrt 2)) (sinh (y c/sqrt 2)*(deriv y c/sqrt 2)) c:=by
  have H:HasDerivAt y (deriv y c) c:=by rw [(y_jet C).deriv];exact y_jet C
  exact (hasDerivAt_cosh (y c/sqrt 2)).comp c (H.div_const (sqrt 2))

theorem sinh_path {c:ℝ}(C:1<c):
    HasDerivAt (fun t ↦sinh (y t/sqrt 2)) (cosh (y c/sqrt 2)*(deriv y c/sqrt 2)) c:=by
  have H:HasDerivAt y (deriv y c) c:=by rw [(y_jet C).deriv];exact y_jet C
  exact (hasDerivAt_sinh (y c/sqrt 2)).comp c (H.div_const (sqrt 2))

theorem U_path {L c:ℝ}(L0:0<L)(C:1<c):
    HasDerivAt (fun t ↦U L (x t) (y t)) (Ux L (x c) (y c)*deriv x c+Uy L (x c) (y c)*deriv y c) c:=by
  have R0:=R_pos (x c)
  have A:HasDerivAt (fun t ↦-4/R (x t)) (-(-4)*(R (x c)/sqrt 6*deriv x c)/(R (x c))^2) c:=by
    apply ((hasDerivAt_const c (-4:ℝ)).fun_div (R_path C) R0.ne').congr_deriv
    ring
  have B:=(((R_path C).pow 2).const_mul 2).fun_mul (cosh_path C)
  simp only [Pi.pow_apply] at B
  unfold U
  apply ((A.fun_sub B).div_const L).congr_deriv
  try simp only [Pi.pow_apply]
  unfold Ux Uy
  field_simp [R0.ne',L0.ne',show sqrt (6:ℝ)≠0 by positivity,show sqrt (2:ℝ)≠0 by positivity] <;>ring

theorem Ux_path {L c:ℝ}(L0:0<L)(C:1<c):
    HasDerivAt (fun t ↦Ux L (x t) (y t)) (Uxx L (x c) (y c)*deriv x c+Uxy L (x c) (y c)*deriv y c) c:=by
  have R0:=R_pos (x c)
  have A:HasDerivAt (fun t ↦1/R (x t)) (-(R (x c)/sqrt 6*deriv x c)/(R (x c))^2) c:=by
    apply ((hasDerivAt_const c (1:ℝ)).fun_div (R_path C) R0.ne').congr_deriv
    ring
  have B:=((R_path C).pow 2).fun_mul (cosh_path C)
  unfold Ux
  apply ((A.fun_sub B).const_mul (4/(L*sqrt 6))).congr_deriv
  try simp only [Pi.pow_apply]
  unfold Uxx Uxy
  field_simp [R0.ne',L0.ne',show sqrt (6:ℝ)≠0 by positivity,show sqrt (2:ℝ)≠0 by positivity]
  ring_nf
  rw [sq_sqrt (by norm_num:0≤(6:ℝ))]
  ring

theorem Uy_path {L c:ℝ}(L0:0<L)(C:1<c):
    HasDerivAt (fun t ↦Uy L (x t) (y t)) (Uxy L (x c) (y c)*deriv x c+Uyy L (x c) (y c)*deriv y c) c:=by
  have B:=(((R_path C).pow 2).const_mul (-2/(L*sqrt 2))).fun_mul (sinh_path C)
  simp only [Pi.pow_apply] at B
  unfold Uy
  apply B.congr_deriv
  try simp only [Pi.pow_apply]
  unfold Uxy Uyy
  field_simp [L0.ne',show sqrt (6:ℝ)≠0 by positivity,show sqrt (2:ℝ)≠0 by positivity]
  ring_nf
  try rw [sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring

theorem actual_second_x {L c:ℝ}(L0:0<L)(C:1<c):
    second L x c=Uxx L (x c) (y c)*derivative L x c+Uxy L (x c) (y c)*derivative L y c:=by
  have E:derivative L x=ᶠ[𝓝 c](fun t ↦Ux L (x t) (y t)):=by
    filter_upwards [lt_mem_nhds C] with t T;exact flow_x L0 T
  rw [second,original_derivative L0 C,E.deriv_eq,(Ux_path L0 C).deriv,
    original_derivative L0 C x,original_derivative L0 C y]
  ring

theorem actual_second_y {L c:ℝ}(L0:0<L)(C:1<c):
    second L y c=Uxy L (x c) (y c)*derivative L x c+Uyy L (x c) (y c)*derivative L y c:=by
  have E:derivative L y=ᶠ[𝓝 c](fun t ↦Uy L (x t) (y t)):=by
    filter_upwards [lt_mem_nhds C] with t T;exact flow_y L0 T
  rw [second,original_derivative L0 C,E.deriv_eq,(Uy_path L0 C).deriv,
    original_derivative L0 C x,original_derivative L0 C y]
  ring

theorem actual_second_warp {L c:ℝ}(L0:0<L)(C:1<c)(M:ℝ):
    second L (warp M) c= -kinetic L c/6:=by
  have E:derivative L (warp M)=ᶠ[𝓝 c](fun t ↦ -U L (x t) (y t)/6):=by
    filter_upwards [lt_mem_nhds C] with t T;exact flow_warp L0 T M
  have J:HasDerivAt (fun t ↦ -U L (x t) (y t)/6)
    (-(Ux L (x c) (y c)*deriv x c+Uy L (x c) (y c)*deriv y c)/6) c:=by
    simpa only [Pi.neg_apply] using (U_path L0 C).neg.div_const 6
  rw [second,original_derivative L0 C,E.deriv_eq,J.deriv]
  unfold kinetic
  have A:=flow_x L0 C
  have B:=flow_y L0 C
  rw [original_derivative L0 C x] at A
  rw [original_derivative L0 C y] at B
  rw [←A,←B,original_derivative L0 C x,original_derivative L0 C y]
  ring

theorem physical_reduced_Einstein {L c:ℝ}(L0:0<L)(C:1<c)(M:ℝ):
    second L (warp M) c= -kinetic L c/6 ∧
    derivative L (warp M) c^2=kinetic L c/24-V L (x c) (y c)/12:=by
  refine ⟨actual_second_warp L0 C M,?_⟩
  rw [flow_warp L0 C M,kinetic,flow_x L0 C,flow_y L0 C]
  unfold V;ring

theorem physical_scalar_Euler {L c:ℝ}(L0:0<L)(C:1<c)(M:ℝ):
    second L x c+4*derivative L (warp M) c*derivative L x c=Vx L (x c) (y c) ∧
    second L y c+4*derivative L (warp M) c*derivative L y c=Vy L (x c) (y c):=by
  rw [actual_second_x L0 C,actual_second_y L0 C,flow_warp L0 C M,flow_x L0 C,flow_y L0 C]
  unfold Vx Vy
  constructor <;>ring

#print axioms actual_second_x
#print axioms actual_second_y
#print axioms actual_second_warp
#print axioms physical_reduced_Einstein
#print axioms physical_scalar_Euler
end AdS5CFT4.Localization.PilchWarnerSecondOrder
