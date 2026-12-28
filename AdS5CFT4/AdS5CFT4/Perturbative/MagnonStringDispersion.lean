import AdS5CFT4.Perturbative.MagnonStringCharges
/-! # Exact fused energy from the original Zhukovsky constituent charges.
The fused marker has norm one, and the energy is real and positive.
Thus the measured sum of the elementary spectral energies is the
positive short-representation dispersion, at the actual fused momentum.
Here the real centre is outside the physical cut; it is not an assumed
solution of all finite-volume quantization or a stability proof. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex Finset
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
theorem inverse_im(z:ℂ):(z⁻¹).im= -z.im/normSq z:=Complex.inv_im _
theorem deltaNorm(z:ℂ)(Z:z≠0):
    normSq (1-z/conj z)=4*z.im^2/normSq z:=by
  have A:conj z≠0:=(map_ne_zero _).mpr Z
  rw [show 1-z/conj z=(conj z-z)/conj z by field_simp [A] <;>ring,map_div₀]
  have E:normSq (conj z-z)=4*z.im^2:=by
    rw [normSq_apply]
    simp [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [E,normSq_conj]
def realStringEnergy(g v:ℝ)(Q:ℕ):ℝ:=2*g*((xLink g v Q 0).im-((xLink g v Q 0)⁻¹).im)
theorem real_energy_actual(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    (∑ j∈range Q,physEnergy g (xLink g v Q j) (xLink g v Q (j+1)))=(realStringEnergy g v Q:ℂ):=by
  rw [energy_telescopes,physical_end_conj g v Q G V,(conjugate_quantum_numbers g _).2]
  rfl
theorem energy_positive(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v)(N:0<Q):
    0<realStringEnergy g v Q:=by
  let z:=xLink g v Q 0
  have Z:1<‖z‖:=(link_spec g v Q 0 G V).1
  have D:1<normSq z:=by rw [normSq_eq_norm_sq];nlinarith
  have E:=actual_end_charge g v Q G V
  change (Q:ℝ)=2*g*(z.im+(z⁻¹).im) at E
  rw [inverse_im] at E
  have A:0<z.im:=by
    by_contra! H
    have B:0≤ -z.im:=by linarith
    have C:-z.im/normSq z≤ -z.im:=div_le_self B D.le
    have F:0≤(Q:ℝ):=by positivity
    have J:0<(Q:ℝ):=by exact_mod_cast N
    nlinarith [mul_nonpos_of_nonneg_of_nonpos G.le (show z.im+(-z.im)/normSq z≤0 by linarith)]
  unfold realStringEnergy
  change 0<2*g*(z.im-(z⁻¹).im)
  rw [inverse_im]
  have J: -z.im/normSq z <0:=div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact mul_pos (by positivity) (by linarith)
theorem actual_dispersion(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v)(N:0<Q):
    realStringEnergy g v Q=Real.sqrt ((Q:ℝ)^2+4*g^2*normSq (1-∏ j∈range Q,marker g v Q j)):=by
  let z:=xLink g v Q 0
  have W:z≠0:=link_ne g v Q 0 G V
  have H:0<realStringEnergy g v Q:=energy_positive g v Q G V N
  have E:=actual_end_charge g v Q G V
  rw [marker_telescopes g v Q G V,physical_end_conj g v Q G V,deltaNorm z W]
  rw [←sq_eq_sq₀ H.le (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity [normSq_nonneg z])]
  change (2*g*(z.im-(z⁻¹).im))^2=(Q:ℝ)^2+4*g^2*(4*z.im^2/normSq z)
  rw [E,inverse_im]
  ring
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.actual_dispersion
