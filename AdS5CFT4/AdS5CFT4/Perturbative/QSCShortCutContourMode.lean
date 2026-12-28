import AdS5CFT4.Perturbative.QSCShortCutExterior
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Exact finite-coupling linear short-cut resolvent on each actual
exterior Zhukovsky mode. The contour is the positively oriented unit
circle in the spectral plane; it does not solve nonlinear Pμ gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def cutMode(g:ℝ)(u:ℂ)(k:ℕ)(w:ℂ):ℂ:=
  w^k*(w^2-1)/(w*(u-rapidity g w))

theorem cut_factor{g:ℝ}{u x w:ℂ}(X:x≠0)(W:w≠0)(U:rapidity g x=u):
    w*(u-rapidity g w)= -(g:ℂ)*(w-x)*(w-x⁻¹):=by
  rw [←U]
  unfold rapidity
  field_simp [X,W]
  ring

def cutAnalytic(g:ℝ)(x:ℂ)(k:ℕ)(w:ℂ):ℂ:=
  -(w^k*(w^2-1))/((g:ℂ)*(w-x))

theorem cutAnalytic_differentiable(g:ℝ)(G:0<g){x:ℂ}(X:1<‖x‖)(k:ℕ):
    DifferentiableOn ℂ (cutAnalytic g x k) (closedBall 0 1):=by
  have P:Differentiable ℂ (fun w:ℂ=> -(w^k*(w^2-1))):=by fun_prop
  have D:Differentiable ℂ (fun w:ℂ=>(g:ℂ)*(w-x)):=by fun_prop
  unfold cutAnalytic
  exact P.differentiableOn.div D.differentiableOn (fun w H=>by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr G.ne')
    intro Z
    have W:‖w‖≤1:=by simpa [Metric.mem_closedBall,dist_zero_right] using H
    exact (not_le.mpr X) ((sub_eq_zero.mp Z) ▸ W))

theorem cutAnalytic_at_inner(g:ℝ)(G:0<g){x:ℂ}(X:1<‖x‖)(k:ℕ):
    cutAnalytic g x k x⁻¹= -(x⁻¹)^(k+1)/(g:ℂ):=by
  have X0:x≠0:=norm_pos_iff.mp (by linarith)
  have Z:x⁻¹-x≠0:=by
    intro H
    have E:‖x‖⁻¹=‖x‖:=by simpa only [norm_inv] using congrArg norm (sub_eq_zero.mp H)
    exact (ne_of_lt ((inv_lt_one₀ (by linarith)).mpr X |>.trans X)) E
  have U:(x⁻¹)^2-1=x⁻¹*(x⁻¹-x):=by field_simp [X0]
  unfold cutAnalytic
  rw [U,pow_succ]
  apply (div_eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr G.ne') Z) (Complex.ofReal_ne_zero.mpr G.ne')).mpr
  ring

theorem actual_short_cut_mode_contour(g:ℝ)(G:0<g){u:ℂ}(U:u∈slit g)(k:ℕ):
    (∮ w in C(0,1),cutMode g u k w)=
      -(2*Real.pi*I:ℂ)*(exterior g u)⁻¹^(k+1)/(g:ℂ):=by
  let x:=exterior g u
  let a:=x⁻¹
  have X:1<‖x‖:=(exterior_spec g u G U).1
  have X0:x≠0:=exterior_ne g u G U
  have V:rapidity g x=u:=(exterior_spec g u G U).2
  have A:‖a‖<1:=by rw [show a=x⁻¹ by rfl,norm_inv];exact (inv_lt_one₀ (by linarith)).mpr X
  have AB:a∈ball (0:ℂ) 1:=by simpa [Metric.mem_ball,dist_zero_right] using A
  have J: (∮ w in C(0,1),(w-a)⁻¹ • cutAnalytic g x k w)=
      (2*Real.pi*I:ℂ) • cutAnalytic g x k a:=
    (cutAnalytic_differentiable g G X k).circleIntegral_sub_inv_smul AB
  have F:(∮ w in C(0,1),cutMode g u k w)=
      (∮ w in C(0,1),(w-a)⁻¹ • cutAnalytic g x k w):=by
    apply circleIntegral.integral_congr zero_le_one
    intro w W
    have W1:‖w‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using W
    have W0:w≠0:=norm_pos_iff.mp (by linarith)
    have N:w-x≠0:=by intro E;rw [sub_eq_zero.mp E] at W1;linarith
    have M:w-a≠0:=by intro E;rw [sub_eq_zero.mp E] at W1;linarith
    unfold cutMode cutAnalytic
    rw [cut_factor X0 W0 V]
    change w^k*(w^2-1)/(-(g:ℂ)*(w-x)*(w-a))=(w-a)⁻¹ • (-(w^k*(w^2-1))/((g:ℂ)*(w-x)))
    rw [smul_eq_mul]
    field_simp [N,M,Complex.ofReal_ne_zero.mpr G.ne']
    <;>ring
  rw [F,J,smul_eq_mul,show a=x⁻¹ by rfl,cutAnalytic_at_inner g G X k]
  change _= -(2*Real.pi*I:ℂ)*a^(k+1)/(g:ℂ)
  ring

#print axioms actual_short_cut_mode_contour
end AdS5CFT4.Perturbative.QSC.ShortCut
