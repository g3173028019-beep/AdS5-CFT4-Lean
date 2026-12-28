import AdS5CFT4.Perturbative.MagnonPhysicalIntertwiner
import AdS5CFT4.Perturbative.MagnonIntertwinerReverse
/-! # Actual normalized physical two-excitation braid inverse.
A nonempty open physical momentum neighborhood has both required
normalization factors nonzero, verified from the positive short module.
Reverse scattering is algebraically the inverse there; it is not a
constraint on the remaining quantum dressing factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Real Filter
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
def normPhysical (g p q:ℝ):ℂ:=normFactor g (Up p) (Up q) (cp g p) (cp g q)
theorem normalized_gauge (g p q:ℝ) (w:Tensor):
    gauge (Ap g q) (Ap g p) (normalizedPhysical g p q w)=
      normScatter g (Up p) (Up q) (cp g p) (cp g q) (gauge (Ap g p) (Ap g q) w):=by
  unfold normalizedPhysical scalarIntertwiner normScatter cp
  exact gauge_readout _ _ _ _ _ _ _ _ (aNZ g p) (aNZ g q) _
theorem actual_physical_reverse (g p q:ℝ) (A:normPhysical g p q≠0) (B:normPhysical g q p≠0) (w:Tensor):
    normalizedPhysical g q p (normalizedPhysical g p q w)=w:=by
  apply gauge_inject (Ap g p) (Ap g q) (aNZ g p) (aNZ g q)
  rw [normalized_gauge,normalized_gauge]
  exact reverse_normalized _ _ _ _ _ A B
    (residual_zero _ _ _ _ _ (phys_params g p).2.2 (phys_params g q).2.2) _
theorem cp_zero (g:ℝ):cp g 0=0:=by simp [cp,Cp,Bp,bb,charge,phase]
theorem cp_pi_ne (g:ℝ) (G:g≠0):cp g π≠0:=by
  have Q:charge g π≠0:=by unfold charge;rw [phase_pi];exact mul_ne_zero (by exact_mod_cast G) (by norm_num)
  have B:Bp g π≠0:=div_ne_zero Q (aNZ g π)
  have C:Cp g π≠0:=by intro H;apply B;simpa [Cp] using congrArg conj H
  exact div_ne_zero C (aNZ g π)
theorem Up_zero : Up 0=1:=by simp [Up,phase]
theorem Up_pi_sq : Up π^2= -1:=by unfold Up;rw [marker,phase_pi]
theorem forward_nonzero (g:ℝ) (G:g≠0):normPhysical g π 0≠0:=by
  unfold normPhysical normFactor T W
  simp [Up_zero,Up_pi_sq,cp_zero,dpar,bpar,cp_pi_ne _ G]
theorem reverse_nonzero (g:ℝ) (G:g≠0):normPhysical g 0 π≠0:=by
  unfold normPhysical normFactor T W
  simp only [Up_zero,Up_pi_sq,cp_zero,pow_two,one_mul,mul_zero,zero_sub,neg_one_mul,sub_zero]
  have D:dpar g (Up π) (cp g π)≠0:=by
    rw [←(phys_params g π).2.1]
    exact mul_ne_zero (aNZ g π) (by intro H;apply aNZ g π;simpa [Dp] using congrArg conj H)
  exact mul_ne_zero (mul_ne_zero (uNZ π) (neg_ne_zero.mpr (cp_pi_ne _ G))) (mul_ne_zero (mul_ne_zero (uNZ π) (uNZ π)) D)
theorem continuous_ap (g:ℝ):Continuous (Ap g):=by unfold Ap aa energy;fun_prop
theorem continuous_bp (g:ℝ):Continuous (Bp g):=by
  change Continuous (fun p=>charge g p/Ap g p)
  apply Continuous.div _ (continuous_ap g) (aNZ g)
  unfold charge phase;fun_prop
theorem continuous_cp (g:ℝ):Continuous (cp g):=by
  unfold cp Cp
  exact ((Complex.continuous_conj).comp (continuous_bp g)).div (continuous_ap g) (aNZ g)
theorem continuous_Up:Continuous Up:=by unfold Up phase;fun_prop
theorem continuous_normPhysical_right (g p:ℝ):Continuous (normPhysical g p):=by
  have U:=continuous_Up
  have C:=continuous_cp g
  have H1:Continuous (fun q:ℝ=>bpar g (Up q)):=by
    unfold bpar;exact continuous_const.mul (continuous_const.sub (U.pow 2))
  have T1:Continuous (fun q:ℝ=>T (Up p) (cp g p) (cp g q)):=continuous_const.sub C
  have W1:Continuous (fun q:ℝ=>W g (Up q) (cp g p) (cp g q)):=by
    unfold W dpar;exact ((U.pow 2).mul (continuous_const.add (H1.mul C))).sub (H1.mul continuous_const)
  exact (U.mul T1).mul W1
theorem local_physical_domain (g:ℝ) (G:g≠0):
    ∀ᶠ q:ℝ in 𝓝 0,normPhysical g π q≠0 ∧ normPhysical g q π≠0:=by
  have F:Continuous (normPhysical g π):=continuous_normPhysical_right g π
  have H:Continuous (fun q=>normPhysical g q π):=by
    have C:=continuous_cp g;have U:=continuous_Up
    have T1:Continuous (fun q:ℝ=>T (Up q) (cp g q) (cp g π)):=((U.pow 2).mul C).sub continuous_const
    have W1:Continuous (fun q:ℝ=>W g (Up π) (cp g q) (cp g π)):=continuous_const.sub (continuous_const.mul C)
    exact (continuous_const.mul T1).mul W1
  have E1:∀ᶠ q:ℝ in 𝓝 0,normPhysical g π q≠0:=F.continuousAt.eventually (eventually_ne_nhds (forward_nonzero g G))
  have E2:∀ᶠ q:ℝ in 𝓝 0,normPhysical g q π≠0:=H.continuousAt.eventually (eventually_ne_nhds (reverse_nonzero g G))
  filter_upwards [E1,E2] with q A B
  exact ⟨A,B⟩
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_physical_reverse
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.local_physical_domain
