import AdS5CFT4.Perturbative.FluxTubePentagonBinding

/-! BSV arXiv:1306.2058 (10),(58),(66). Independent physical
leading scalar scattering phase and pentagon-transition formulas.
Verify their exact Watson compatibility and unitary real-rapidity
phase using the genuine Gamma function; no wavefunction collision
solution, finite-coupling continuation or multiparticle OPE. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open scoped ComplexConjugate

def rapidityDiff(u v:ℝ):ℂ:=Complex.I*((u:ℂ)-(v:ℂ))
def scattering(u v:ℝ):ℂ:=
    Complex.Gamma (minus (u:ℂ))*Complex.Gamma (plus (v:ℂ))*Complex.Gamma (rapidityDiff u v)/
      (Complex.Gamma (plus (u:ℂ))*Complex.Gamma (minus (v:ℂ))*Complex.Gamma (rapidityDiff v u))

theorem plus_gamma_nonzero(u:ℝ):Complex.Gamma (plus (u:ℂ))≠0:=by
  apply Complex.Gamma_ne_zero_of_re_pos;rw [plus_re,Complex.ofReal_im];norm_num

theorem minus_gamma_nonzero(u:ℝ):Complex.Gamma (minus (u:ℂ))≠0:=by
  apply Complex.Gamma_ne_zero_of_re_pos;rw [minus_re,Complex.ofReal_im];norm_num

theorem diff_gamma_nonzero {u v:ℝ}(D:u≠v):Complex.Gamma (rapidityDiff u v)≠0:=by
  apply Complex.Gamma_ne_zero
  intro n E
  have H:=congrArg Complex.im E
  simp [rapidityDiff,Complex.mul_im,Complex.sub_re] at H
  exact D (sub_eq_zero.mp H)

theorem actual_Watson {g u v:ℝ}(G:g≠0)(D:u≠v):
    P g (u:ℂ) (v:ℂ)=scattering u v*P g (v:ℂ) (u:ℂ):=by
  unfold P scattering
  change Complex.Gamma (rapidityDiff u v)/((g:ℂ)^2*Complex.Gamma (plus (u:ℂ))*Complex.Gamma (minus (v:ℂ)))=
    (Complex.Gamma (minus (u:ℂ))*Complex.Gamma (plus (v:ℂ))*Complex.Gamma (rapidityDiff u v)/
      (Complex.Gamma (plus (u:ℂ))*Complex.Gamma (minus (v:ℂ))*Complex.Gamma (rapidityDiff v u))) *
    (Complex.Gamma (rapidityDiff v u)/((g:ℂ)^2*Complex.Gamma (plus (v:ℂ))*Complex.Gamma (minus (u:ℂ))))
  field_simp [Complex.ofReal_ne_zero.mpr G,plus_gamma_nonzero u,plus_gamma_nonzero v,
    minus_gamma_nonzero u,minus_gamma_nonzero v,diff_gamma_nonzero D.symm]
  <;>ring

theorem actual_inverse {u v:ℝ}(D:u≠v):scattering u v*scattering v u=1:=by
  unfold scattering
  field_simp [plus_gamma_nonzero u,plus_gamma_nonzero v,minus_gamma_nonzero u,
    minus_gamma_nonzero v,diff_gamma_nonzero D,diff_gamma_nonzero D.symm]
  <;>ring

theorem reflect_plus(u:ℝ):conj (plus (u:ℂ))=minus (u:ℂ):=by
  have C:conj (1/2:ℂ)=(1/2:ℂ):=by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.conj_ofReal (1/2:ℝ)
  unfold plus minus;rw [map_add,C,map_mul,Complex.conj_I,Complex.conj_ofReal];ring

theorem reflect_minus(u:ℝ):conj (minus (u:ℂ))=plus (u:ℂ):=by
  have C:conj (1/2:ℂ)=(1/2:ℂ):=by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.conj_ofReal (1/2:ℝ)
  unfold plus minus;rw [map_sub,C,map_mul,Complex.conj_I,Complex.conj_ofReal];ring

theorem reflect_diff(u v:ℝ):conj (rapidityDiff u v)=rapidityDiff v u:=by
  unfold rapidityDiff;rw [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal];ring

theorem actual_hermitian(u v:ℝ):conj (scattering u v)=scattering v u:=by
  unfold scattering
  simp only [map_div₀,map_mul,←Complex.Gamma_conj,reflect_plus,reflect_minus,reflect_diff]
  ring

theorem actual_unitary_phase {u v:ℝ}(D:u≠v):‖scattering u v‖=1:=by
  have E:=congrArg norm (actual_inverse D)
  rw [←actual_hermitian u v,norm_mul,Complex.norm_conj,norm_one] at E
  nlinarith [norm_nonneg (scattering u v)]

#print axioms actual_Watson
#print axioms actual_unitary_phase
end AdS5CFT4.Perturbative.FluxTube.Heptagon
