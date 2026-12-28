import AdS5CFT4.Perturbative.FluxTubeCollisionPhase

/-! The source BSV Eq.(8),(9) scalar two-body partial waves in the
Euler representation of its zero-balanced Gauss functions. The
finite collision remainder has already been proved independently;
here regularity uniquely selects the actual Gamma scattering
coefficient (Eq.(10)). The reduction of the microscopic
Hamiltonian to the transfer-matrix partial-wave equation is
separate physical input, not an assumed scattering phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real Filter Set
open scoped Topology
open AdS5CFT4.Perturbative.FluxTube.Heptagon

def collisionCoeff(u v:ℝ):ℂ:=prefactor (plus (u:ℂ)) (minus (v:ℂ))
def collisionWave(s:ℂ)(u v L:ℝ):ℂ:=
  wavePart u (plus (u:ℂ)) (minus (v:ℂ)) L+
    s*wavePart v (plus (v:ℂ)) (minus (u:ℂ)) L
def R(s:ℂ)(u v:ℝ):ℂ:=
  collisionCoeff u v*finiteRemainder (plus (u:ℂ)) (minus (v:ℂ))+
    s*collisionCoeff v u*finiteRemainder (plus (v:ℂ)) (minus (u:ℂ))

theorem realPlus_pos(u:ℝ):0<(plus (u:ℂ)).re:=by rw [plus_re,Complex.ofReal_im];norm_num
theorem realMinus_pos(u:ℝ):0<(minus (u:ℂ)).re:=by rw [minus_re,Complex.ofReal_im];norm_num

theorem C_nonzero(u v:ℝ):collisionCoeff u v≠0:=by
  unfold collisionCoeff prefactor
  apply div_ne_zero
  · apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re]
    exact add_pos (realPlus_pos u) (realMinus_pos v)
  · exact mul_ne_zero (plus_gamma_nonzero u) (minus_gamma_nonzero v)

theorem actual_log_cancel {u v:ℝ}(D:u≠v):
    collisionCoeff u v+scattering u v*collisionCoeff v u=0:=by
  have E:rapidityDiff u v≠0:=by
    intro H
    have V:=congrArg Complex.im H
    simp [rapidityDiff,Complex.mul_im,Complex.sub_re] at V
    exact D (sub_eq_zero.mp V)
  have F:rapidityDiff v u≠0:=by
    intro H
    have V:=congrArg Complex.im H
    simp [rapidityDiff,Complex.mul_im,Complex.sub_re] at V
    exact D.symm (sub_eq_zero.mp V)
  unfold collisionCoeff prefactor scattering
  rw [show plus (u:ℂ)+minus (v:ℂ)=rapidityDiff u v+1 by unfold plus minus rapidityDiff;ring,
    show plus (v:ℂ)+minus (u:ℂ)=rapidityDiff v u+1 by unfold plus minus rapidityDiff;ring,
    Complex.Gamma_add_one _ E,Complex.Gamma_add_one _ F]
  field_simp [plus_gamma_nonzero u,minus_gamma_nonzero v,plus_gamma_nonzero v,
    minus_gamma_nonzero u,diff_gamma_nonzero D,diff_gamma_nonzero D.symm]
  unfold rapidityDiff;ring

theorem actual_collision_remainder(s:ℂ)(u v:ℝ):
    Tendsto (fun L:ℝ=>collisionWave s u v L-(collisionCoeff u v+s*collisionCoeff v u)*(L:ℂ)) atTop (𝓝 (R s u v)):=by
  have A:=actual_phase_remainder (realPlus_pos u) (realMinus_pos v) u
  have B:=(actual_phase_remainder (realPlus_pos v) (realMinus_pos u) v).const_mul s
  have T:=A.add B
  unfold R collisionCoeff
  simp only [mul_assoc]
  apply T.congr'
  filter_upwards with L
  unfold collisionWave
  ring

theorem actual_collision_regular {u v:ℝ}(D:u≠v):
    Tendsto (collisionWave (scattering u v) u v) atTop (𝓝 (R (scattering u v) u v)):=by
  have E:=actual_collision_remainder (scattering u v) u v
  simpa only [actual_log_cancel D,zero_mul,sub_zero] using E

theorem actual_log_readout(s:ℂ)(u v:ℝ):
    Tendsto (fun L:ℝ=>collisionWave s u v L/(L:ℂ)) atTop (𝓝 (collisionCoeff u v+s*collisionCoeff v u)):=by
  have V:Tendsto (fun L:ℝ=>(L:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have E:=((actual_collision_remainder s u v).mul V).const_add (collisionCoeff u v+s*collisionCoeff v u)
  simp only [mul_zero,add_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  field_simp [Complex.ofReal_ne_zero.mpr H.ne'] <;>ring

theorem actual_collision_unique {u v:ℝ}(D:u≠v){s:ℂ}{M:ℝ}
    (B:∀ᶠ L:ℝ in atTop,‖collisionWave s u v L‖≤M):s=scattering u v:=by
  have T:Tendsto (fun L:ℝ=>collisionWave s u v L/(L:ℂ)) atTop (𝓝 0):=by
    have H:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul M
    rw [mul_zero] at H
    apply squeeze_zero_norm' _ H
    filter_upwards [B,eventually_gt_atTop (0:ℝ)] with L X P
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg P.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right X (inv_nonneg.mpr P.le)
  have E:=tendsto_nhds_unique (actual_log_readout s u v) T
  have F:=actual_log_cancel D
  apply mul_right_cancel₀ (C_nonzero v u)
  linear_combination E-F

#print axioms actual_collision_regular
#print axioms actual_collision_unique
end AdS5CFT4.Perturbative.FluxTube.Collision
