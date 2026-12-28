import AdS5CFT4.Perturbative.QSCShortCutSourceSeries

/-! Full linear short-cut inversion for an actual ℓ¹ sequence of source
modes: integrate the full boundary function itself by Cauchy's theorem.
This does not replace the coupled QSC gluing equations or impose them. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def sourceContour(g:ℝ)(u:ℂ)(c:ℕ→ℂ):ℂ:=
  -(g:ℂ)/(2*Real.pi*I)*
    (∮ w in C(0,1),sourceSeries c w*(w^2-1)/(w*(u-rapidity g w)))

def sourceAnalytic(g:ℝ)(x:ℂ)(c:ℕ→ℂ)(w:ℂ):ℂ:=
  sourceSeries c w*cutAnalytic g x 0 w

theorem sourceAnalytic_disk(g:ℝ)(G:0<g){x:ℂ}(X:1<‖x‖)(c:ℕ→ℂ)
    (C:Summable (fun k=>‖c k‖)):DiffContOnCl ℂ (sourceAnalytic g x c) (ball 0 1):=by
  have A:=cutAnalytic_differentiable g G X 0
  constructor
  · unfold sourceAnalytic
    exact (source_series_holomorphic c C).mul (A.mono ball_subset_closedBall)
  · rw [closure_ball _ (by norm_num:(1:ℝ)≠0)]
    unfold sourceAnalytic
    exact (source_series_continuous c C).mul A.continuousOn

theorem actual_source_inverse(g:ℝ)(G:0<g){u:ℂ}(U:u∈slit g)(c:ℕ→ℂ)
    (C:Summable (fun k=>‖c k‖)):
    sourceContour g u c=(exterior g u)⁻¹*sourceSeries c (exterior g u)⁻¹:=by
  let x:=exterior g u
  let a:=x⁻¹
  have X:1<‖x‖:=(exterior_spec g u G U).1
  have X0:x≠0:=exterior_ne g u G U
  have V:rapidity g x=u:=(exterior_spec g u G U).2
  have A:‖a‖<1:=by rw [show a=x⁻¹ by rfl,norm_inv];exact (inv_lt_one₀ (by linarith)).mpr X
  have AB:a∈ball (0:ℂ) 1:=by simpa [Metric.mem_ball,dist_zero_right] using A
  have J: (∮ w in C(0,1),(w-a)⁻¹ • sourceAnalytic g x c w)=
      (2*Real.pi*I:ℂ) • sourceAnalytic g x c a:=
    (sourceAnalytic_disk g G X c C).circleIntegral_sub_inv_smul AB
  have F:(∮ w in C(0,1),sourceSeries c w*(w^2-1)/(w*(u-rapidity g w)))=
      (∮ w in C(0,1),(w-a)⁻¹ • sourceAnalytic g x c w):=by
    apply circleIntegral.integral_congr zero_le_one
    intro w W
    have W1:‖w‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using W
    have W0:w≠0:=norm_pos_iff.mp (by linarith)
    have N:w-x≠0:=by intro E;rw [sub_eq_zero.mp E] at W1;linarith
    have M:w-a≠0:=by intro E;rw [sub_eq_zero.mp E] at W1;linarith
    change sourceSeries c w*(w^2-1)/(w*(u-rapidity g w))=(w-a)⁻¹ • sourceAnalytic g x c w
    unfold sourceAnalytic cutAnalytic
    rw [cut_factor X0 W0 V,smul_eq_mul,pow_zero,one_mul]
    change sourceSeries c w*(w^2-1)/(-(g:ℂ)*(w-x)*(w-a))=
      (w-a)⁻¹*(sourceSeries c w*(-(w^2-1)/((g:ℂ)*(w-x))))
    field_simp [N,M,Complex.ofReal_ne_zero.mpr G.ne']
    <;>ring
  unfold sourceContour
  rw [F,J,smul_eq_mul]
  change -(g:ℂ)/(2*Real.pi*I)*((2*Real.pi*I:ℂ)*(sourceSeries c a*cutAnalytic g x 0 a))=a*sourceSeries c a
  rw [show a=x⁻¹ by rfl,cutAnalytic_at_inner g G X 0]
  simp only [Nat.zero_add,pow_one]
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero]

theorem actual_source_inverse_bound(g:ℝ)(G:0<g){u:ℂ}(U:u∈slit g)(c:ℕ→ℂ)
    (C:Summable (fun k=>‖c k‖)):‖sourceContour g u c‖≤∑'k,‖c k‖:=by
  have W:‖(exterior g u)⁻¹‖≤1:=by
    rw [norm_inv];exact ((inv_lt_one₀ (by linarith [(exterior_spec g u G U).1])).mpr (exterior_spec g u G U).1).le
  rw [actual_source_inverse g G U c C,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) W).trans (actual_source_bound c C W)

#print axioms actual_source_inverse
#print axioms actual_source_inverse_bound
end AdS5CFT4.Perturbative.QSC.ShortCut
