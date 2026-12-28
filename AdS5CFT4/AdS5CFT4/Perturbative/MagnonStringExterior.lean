import AdS5CFT4.Perturbative.QSCSmallSpinExteriorRoot
/-! # All-sheet fibre and selected exterior roots for finite-coupling Bethe strings.
For fixed real g>0 and rapidities with real part >2g, choose the
unique exterior root of u=g(x+x^{-1}). This domain avoids the physical
cut, including all constituents of an arbitrarily long vertical string.
No actual existence of the full finite-volume Bethe string is assumed
or claimed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex QSC.SmallSpin
open scoped ComplexConjugate
theorem off_unit(g:ℝ)(u z:ℂ)(G:0<g)(U:2*g<u.re)(H:uniformU g z=u):‖z‖≠1:=by
  intro N
  have E:=norm_add_le z z⁻¹
  rw [norm_inv,N,inv_one] at E
  have A:‖u‖≤2*g:=by
    rw [←H,uniformU,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
    nlinarith [mul_le_mul_of_nonneg_left E G.le]
  exact (not_le_of_gt U) ((Complex.re_le_norm u).trans A)
theorem right_exists(g:ℝ)(u:ℂ)(G:0<g)(U:2*g<u.re):
    ∃z:ℂ,1<‖z‖ ∧ uniformU g z=u:=by
  obtain ⟨z,Z,H⟩:=root_exists g u G
  have Q:=off_unit g u z G U H
  by_cases N:1<‖z‖
  · exact ⟨z,N,H⟩
  · have M:‖z‖<1:=lt_of_le_of_ne (not_lt.mp N) Q
    refine ⟨z⁻¹,?_,by rw [xy_same_u,H]⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr Z)).mpr M
theorem right_unique(g:ℝ)(z w:ℂ)(G:0<g)(Z:1<‖z‖)(W:1<‖w‖)
    (H:uniformU g z=uniformU g w):z=w:=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have a:z≠0:=norm_pos_iff.mp (lt_trans zero_lt_one Z)
  have b:w≠0:=norm_pos_iff.mp (lt_trans zero_lt_one W)
  have A:z+z⁻¹=w+w⁻¹:=mul_left_cancel₀ N H
  have E:(w-z)*(w*z-1)=0:=by
    field_simp [a,b] at A
    linear_combination -A
  rcases mul_eq_zero.mp E with D|D
  · exact (sub_eq_zero.mp D).symm
  · have F:w*z=1:=sub_eq_zero.mp D
    have B:=congrArg norm F
    rw [norm_mul,norm_one] at B
    nlinarith [mul_pos (show 0<‖w‖-1 by linarith) (show 0<‖z‖-1 by linarith)]
def rightRoot(g:ℝ)(u:ℂ):ℂ:=if H:0<g ∧ 2*g<u.re then Classical.choose (right_exists g u H.1 H.2) else 1
theorem right_spec(g:ℝ)(u:ℂ)(G:0<g)(U:2*g<u.re):
    1<‖rightRoot g u‖ ∧ uniformU g (rightRoot g u)=u:=by
  unfold rightRoot
  rw [dif_pos ⟨G,U⟩]
  exact Classical.choose_spec (right_exists g u G U)
theorem root_conj(g:ℝ)(u:ℂ)(G:0<g)(U:2*g<u.re):
    rightRoot g (conj u)=conj (rightRoot g u):=by
  have V:2*g<(conj u).re:=by simpa using U
  have A:=right_spec g u G U
  have B:=right_spec g (conj u) G V
  apply right_unique g _ _ G B.1 (by simpa using A.1)
  rw [B.2,uniformU]
  have E:=congrArg conj A.2
  simpa [uniformU,map_mul,map_add,map_inv₀] using E.symm
/-- The j-th link of a Q-string. Every adjacent pair shares one exact
spectral point, including when Q is odd and a link is real. -/
def stringU(v:ℝ)(Q j:ℕ):ℂ:=(v:ℂ)+Complex.I*((Q:ℂ)/2-(j:ℂ))
def xLink(g v:ℝ)(Q j:ℕ):ℂ:=rightRoot g (stringU v Q j)
theorem link_spec(g v:ℝ)(Q j:ℕ)(G:0<g)(V:2*g<v):
    1<‖xLink g v Q j‖ ∧ uniformU g (xLink g v Q j)=stringU v Q j:=by
  apply right_spec _ _ G
  simpa [stringU,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.div_im] using V
theorem link_ne(g v:ℝ)(Q j:ℕ)(G:0<g)(V:2*g<v):xLink g v Q j≠0:=
  norm_pos_iff.mp (lt_trans zero_lt_one (link_spec g v Q j G V).1)
theorem string_spacing(v:ℝ)(Q j:ℕ):stringU v Q j-stringU v Q (j+1)=I:=by
  unfold stringU;push_cast;ring
theorem endpoint_conj(v:ℝ)(Q:ℕ):stringU v Q Q=conj (stringU v Q 0):=by
  have H:conj (2:ℂ)=2:=by apply Complex.ext <;> norm_num [Complex.conj_re,Complex.conj_im]
  simp [stringU,map_mul,map_sub,map_add,map_div₀,H]
  ring
theorem physical_end_conj(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    xLink g v Q Q=conj (xLink g v Q 0):=by
  unfold xLink
  rw [endpoint_conj]
  apply root_conj _ _ G
  simpa [stringU,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.div_im] using V
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.link_spec
#print axioms AdS5CFT4.Perturbative.MagnonString.physical_end_conj
