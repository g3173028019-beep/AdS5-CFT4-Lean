import AdS5CFT4.Perturbative.QSCShortCutBoundaryRoot

/-! Genuine upper/lower lateral limits at every interior point of
the real short Zhukovsky cut, along arbitrary approaches in the
respective half-plane. Thus the two physical boundary branches
are reciprocal and the actual square-root jump is fixed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def upperSide:Set ℂ:={u|0<u.im}
def lowerSide:Set ℂ:={u|u.im<0}

theorem exterior_conj(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):
    exterior g (conj u)=conj (exterior g u):=by
  have V:conj u∈slit g:=by
    intro A
    apply U
    simpa [cut,Complex.conj_im,Complex.conj_re] using A
  have A:=exterior_spec g u G U
  have B:=exterior_spec g (conj u) G V
  apply exterior_unique g G B.1 (by simpa using A.1)
  rw [B.2]
  have K:=congrArg conj A.2
  unfold rapidity at K ⊢
  simpa [map_mul,map_add,map_inv₀,Complex.conj_ofReal] using K.symm

theorem actual_upper_limit(g c:ℝ)(G:0<g)(C:|c|<2*g):
    Tendsto (exterior g) (𝓝[upperSide] (c:ℂ)) (𝓝 (upperRoot g c)):=by
  let z:=upperRoot g c
  let M:=1+(|c|+1)/g
  let k:=g*z.im
  have M0:0<M:=by dsimp [M];positivity
  have k0:0<k:=mul_pos G (upperRoot_im_pos g c G C)
  apply Metric.tendsto_nhds.mpr
  intro ε ε0
  have R:0<min 1 (k*ε/M):=lt_min zero_lt_one (div_pos (mul_pos k0 ε0) M0)
  have W0:∀ᶠ u in 𝓝 (c:ℂ),u∈Metric.ball (c:ℂ) (min 1 (k*ε/M)):=Metric.ball_mem_nhds _ R
  have W:∀ᶠ u in 𝓝[upperSide] (c:ℂ),u∈Metric.ball (c:ℂ) (min 1 (k*ε/M)):=
    W0.filter_mono (nhdsWithin_le_nhds:𝓝[upperSide] (c:ℂ)≤𝓝 (c:ℂ))
  filter_upwards [self_mem_nhdsWithin,W] with u U V
  have U0:0<u.im:=U
  have S:u∈slit g:=fun A=>(ne_of_gt U0) A.1
  have V':‖u-(c:ℂ)‖<min 1 (k*ε/M):=by simpa [Metric.mem_ball,dist_eq_norm] using V
  have N:‖u‖≤|c|+1:=by
    calc
      _=‖u-(c:ℂ)+(c:ℂ)‖:=by rw [sub_add_cancel]
      _≤‖u-(c:ℂ)‖+‖(c:ℂ)‖:=norm_add_le _ _
      _≤_:=by rw [Complex.norm_real,Real.norm_eq_abs];linarith [(lt_min_iff.mp V').1]
  have B:‖exterior g u‖≤M:=(exterior_norm_bound g G S).trans
    (add_le_add_right (div_le_div_of_nonneg_right N G.le) 1)
  have A:=upper_boundary_bound g c G C U0
  have J:k*‖exterior g u-z‖<k*ε:=by
    calc
      _≤‖u-(c:ℂ)‖*‖exterior g u‖:=A
      _≤‖u-(c:ℂ)‖*M:=mul_le_mul_of_nonneg_left B (norm_nonneg _)
      _<k*ε:=(lt_div_iff₀ M0).mp (lt_min_iff.mp V').2
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left J k0.le

theorem actual_lower_limit(g c:ℝ)(G:0<g)(C:|c|<2*g):
    Tendsto (exterior g) (𝓝[lowerSide] (c:ℂ)) (𝓝 (conj (upperRoot g c))) :=by
  have T:Tendsto (fun u:ℂ=>conj u) (𝓝[lowerSide] (c:ℂ)) (𝓝[upperSide] (c:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Complex.conj_ofReal] using
        Complex.continuous_conj.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[lowerSide] (c:ℂ)≤𝓝 (c:ℂ))
    · filter_upwards [self_mem_nhdsWithin] with u U
      change 0<(conj u).im
      rw [Complex.conj_im]
      exact neg_pos.mpr U
  have H:= (actual_upper_limit g c G C).comp T
  have J: Tendsto (fun u:ℂ=>conj (exterior g (conj u))) (𝓝[lowerSide] (c:ℂ)) (𝓝 (conj (upperRoot g c))):=
    Complex.continuous_conj.continuousAt.tendsto.comp H
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  have A:u∈slit g:=fun B=>(ne_of_lt U) B.1
  rw [exterior_conj g G A,Complex.conj_conj]

theorem true_cut_jump(g c:ℝ)(G:0<g)(C:|c|<2*g):
    upperRoot g c-conj (upperRoot g c)=2*I*(√(1-(c/(2*g))^2):ℂ) ∧
      (upperRoot g c)⁻¹=conj (upperRoot g c):=by
  refine ⟨?_,Complex.inv_eq_conj (upperRoot_norm g c G C)⟩
  apply Complex.ext <;>simp [upperRoot,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;>ring

#print axioms actual_upper_limit
#print axioms actual_lower_limit
#print axioms true_cut_jump
end AdS5CFT4.Perturbative.QSC.ShortCut
