import AdS5CFT4.Perturbative.QSCShortCutExterior
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Global holomorphic exterior inverse on the actual full short-cut
complement, from the measured quantitative inverse difference. This
constructs the complex sheet derivative, not a formal branch ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_inverse_lipschitz(g:ℝ){u v:ℂ}(G:0<g)(U:u∈slit g)(V:v∈slit g):
    g*(1-‖exterior g u‖⁻¹)*‖exterior g u-exterior g v‖≤‖u-v‖:=by
  let x:=exterior g u
  let y:=exterior g v
  have X:1<‖x‖:=(exterior_spec g u G U).1
  have Y:1<‖y‖:=(exterior_spec g v G V).1
  have A:=short_difference g (exterior_ne g u G U) (exterior_ne g v G V)
  rw [(exterior_spec g u G U).2,(exterior_spec g v G V).2] at A
  have J:=congrArg norm A
  change ‖u-v‖=‖(g:ℂ)*(x-y)*(1-x⁻¹*y⁻¹)‖ at J
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G] at J
  have B:1-‖x‖⁻¹≤‖1-x⁻¹*y⁻¹‖:=by
    have K:=norm_sub_norm_le (1:ℂ) (x⁻¹*y⁻¹)
    rw [norm_one,norm_mul,norm_inv,norm_inv] at K
    have R:=mul_le_of_le_one_right (by positivity:0≤‖x‖⁻¹)
      ((inv_lt_one₀ (show 0<‖y‖ by linarith)).mpr Y).le
    linarith
  change g*(1-‖x‖⁻¹)*‖x-y‖≤‖u-v‖
  rw [J,mul_right_comm]
  exact mul_le_mul_of_nonneg_left B (by positivity)

theorem exterior_continuousAt(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):ContinuousAt (exterior g) u:=by
  apply Metric.continuousAt_iff.mpr
  intro ε E
  let C:=g*(1-‖exterior g u‖⁻¹)
  have N:0<C:=mul_pos G (sub_pos.mpr ((inv_lt_one₀ (by linarith [(exterior_spec g u G U).1])).mpr (exterior_spec g u G U).1))
  obtain ⟨r,R,A⟩:=Metric.mem_nhds_iff.mp ((slit_open g).mem_nhds U)
  refine ⟨min r (C*ε),lt_min R (mul_pos N E),?_⟩
  intro v Q
  have B:v∈slit g:=A (Metric.mem_ball.mpr ((lt_min_iff.mp Q).1))
  have K:=actual_inverse_lipschitz g G U B
  rw [dist_eq_norm] at Q ⊢
  rw [norm_sub_rev v u] at Q
  have T:C*‖exterior g u-exterior g v‖<C*ε:=K.trans_lt ((lt_min_iff.mp Q).2)
  rw [norm_sub_rev]
  exact lt_of_mul_lt_mul_left T N.le

theorem exterior_derivative(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):
    HasDerivAt (exterior g) (((g:ℂ)*(1-(exterior g u)⁻¹*(exterior g u)⁻¹))⁻¹) u:=by
  have X:=exterior_continuousAt g G U
  have E:=exterior_spec g u G U
  have A:ContinuousAt (fun v=> (exterior g v)⁻¹) u:=X.inv₀ (exterior_ne g u G U)
  have B:ContinuousAt (fun v=>(g:ℂ)*(1-(exterior g v)⁻¹*(exterior g u)⁻¹)) u:=
    continuousAt_const.mul (continuousAt_const.sub (A.mul continuousAt_const))
  have F:ContinuousAt (fun v=>((g:ℂ)*(1-(exterior g v)⁻¹*(exterior g u)⁻¹))⁻¹) u:=
    B.inv₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr G.ne') (exterior_product_nonzero E.1 E.1))
  have T:=F.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] u≤𝓝 u)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply T.congr'
  have O:∀ᶠ v in 𝓝 u,v∈slit g:=(slit_open g).mem_nhds U
  filter_upwards [self_mem_nhdsWithin,O.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] u≤𝓝 u)] with v V Q
  have V0:v-u≠0:=sub_ne_zero.mpr V
  have W:=short_difference g (exterior_ne g v G Q) (exterior_ne g u G U)
  rw [(exterior_spec g v G Q).2,E.2] at W
  rw [slope_def_module,smul_eq_mul]
  let d:ℂ:=(g:ℂ)*(1-(exterior g v)⁻¹*(exterior g u)⁻¹)
  have DN:d≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr G.ne') (exterior_product_nonzero (exterior_spec g v G Q).1 E.1)
  have K:v-u=(exterior g v-exterior g u)*d:=by unfold d;linear_combination W
  change d⁻¹=(v-u)⁻¹*(exterior g v-exterior g u)
  apply mul_right_cancel₀ DN
  rw [inv_mul_cancel₀ DN,mul_assoc,←K,inv_mul_cancel₀ V0]

theorem actual_holomorphic_short_sheet(g:ℝ)(G:0<g):DifferentiableOn ℂ (exterior g) (slit g):=
  fun u U=>(exterior_derivative g G U).differentiableAt.differentiableWithinAt

#print axioms actual_inverse_lipschitz
#print axioms exterior_derivative
#print axioms actual_holomorphic_short_sheet
end AdS5CFT4.Perturbative.QSC.ShortCut
