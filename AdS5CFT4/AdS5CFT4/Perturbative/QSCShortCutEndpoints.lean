import AdS5CFT4.Perturbative.QSCShortCutBoundaryLimit

/-! The two genuine branch endpoints and reciprocal interior sheet.
The actual root approaches ±1 along arbitrary paths in the slit with
a local square-root bound. This is the elementary short-cut geometry
underlying QSC leading gluing, not a claim of all Pμ data. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem endpoint_factorization(g:ℝ){z u:ℂ}(G:0<g)(Z:z*z=1)(U:u∈slit g):
    ‖u-rapidity g z‖*‖exterior g u‖=g*‖exterior g u-z‖^2:=by
  let x:=exterior g u
  have ZN:z≠0:=by intro A;rw [A,mul_zero] at Z;norm_num at Z
  have ZI:z⁻¹=z:=by apply mul_right_cancel₀ ZN;rw [inv_mul_cancel₀ ZN,Z]
  have X:x≠0:=exterior_ne g u G U
  have H:=short_difference g X ZN
  rw [(exterior_spec g u G U).2,ZI] at H
  have T:(u-rapidity g z)*x=(g:ℂ)*(x-z)^2:=by
    calc
      _=((g:ℂ)*(x-z)*(1-x⁻¹*z))*x:=by rw [←H]
      _=_:=by field_simp [X]
  have R:=congrArg norm T
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G,norm_pow] using R

theorem actual_endpoint_limit(g:ℝ){z:ℂ}(G:0<g)(Z:z*z=1):
    Tendsto (exterior g) (𝓝[slit g] (rapidity g z)) (𝓝 z):=by
  let c:=rapidity g z
  let M:=1+(‖c‖+1)/g
  have M0:0<M:=by dsimp [M];positivity
  apply Metric.tendsto_nhds.mpr
  intro ε E
  have R:0<min 1 (g*ε^2/M):=lt_min zero_lt_one (div_pos (mul_pos G (sq_pos_of_pos E)) M0)
  have W0:∀ᶠ u in 𝓝 c,u∈Metric.ball c (min 1 (g*ε^2/M)):=Metric.ball_mem_nhds _ R
  have W:=W0.filter_mono (nhdsWithin_le_nhds:𝓝[slit g] c≤𝓝 c)
  filter_upwards [self_mem_nhdsWithin,W] with u U V
  have V':‖u-c‖<min 1 (g*ε^2/M):=by simpa [Metric.mem_ball,dist_eq_norm] using V
  have N:‖u‖≤‖c‖+1:=by
    calc
      _=‖u-c+c‖:=by rw [sub_add_cancel]
      _≤‖u-c‖+‖c‖:=norm_add_le _ _
      _≤_:=by linarith [(lt_min_iff.mp V').1]
  have B:‖exterior g u‖≤M:=(exterior_norm_bound g G U).trans
    (add_le_add_right (div_le_div_of_nonneg_right N G.le) 1)
  have A:=endpoint_factorization g G Z U
  have J:g*‖exterior g u-z‖^2<g*ε^2:=by
    calc
      _=‖u-c‖*‖exterior g u‖:=A.symm
      _≤‖u-c‖*M:=mul_le_mul_of_nonneg_left B (norm_nonneg _)
      _<g*ε^2:=(lt_div_iff₀ M0).mp (lt_min_iff.mp V').2
  rw [dist_eq_norm]
  have I:‖exterior g u-z‖^2<ε^2:=lt_of_mul_lt_mul_left J G.le
  nlinarith [norm_nonneg (exterior g u-z)]

theorem plus_endpoint(g:ℝ)(G:0<g):
    Tendsto (exterior g) (𝓝[slit g] ((2*g:ℝ):ℂ)) (𝓝 1):=by
  have T:=actual_endpoint_limit g (z:=1) G (by norm_num)
  convert T using 1
  unfold rapidity
  push_cast
  norm_num <;>ring

theorem minus_endpoint(g:ℝ)(G:0<g):
    Tendsto (exterior g) (𝓝[slit g] ((-2*g:ℝ):ℂ)) (𝓝 (-1)):=by
  have T:=actual_endpoint_limit g (z:=-1) G (by norm_num)
  convert T using 1
  unfold rapidity
  push_cast
  norm_num <;>ring

def interior(g:ℝ)(u:ℂ):ℂ:=(exterior g u)⁻¹

theorem actual_interior_sheet(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):
    0<‖interior g u‖ ∧ ‖interior g u‖<1 ∧ rapidity g (interior g u)=u:=by
  have E:=exterior_spec g u G U
  refine ⟨norm_pos_iff.mpr (inv_ne_zero (exterior_ne g u G U)),?_,?_⟩
  · unfold interior
    rw [norm_inv]
    exact (inv_lt_one₀ (by linarith)).mpr E.1
  · unfold interior rapidity
    rw [inv_inv,add_comm]
    exact E.2

theorem actual_interior_holomorphic(g:ℝ)(G:0<g):DifferentiableOn ℂ (interior g) (slit g):=by
  intro u U
  exact ((exterior_derivative g G U).differentiableAt.inv (exterior_ne g u G U)).differentiableWithinAt

#print axioms actual_endpoint_limit
#print axioms actual_interior_holomorphic
end AdS5CFT4.Perturbative.QSC.ShortCut
