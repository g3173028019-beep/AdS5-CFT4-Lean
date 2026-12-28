import AdS5CFT4.Perturbative.QSCSmallSpinEvenGluing
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Actual exterior Zhukovsky root at every upper-half-plane
spectral point and a quantitative inverse-root majorant.
This selects the physical short-cut sheet for the first
spin-correction difference equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex

theorem root_exists(g:ℝ)(u:ℂ)(G:0<g):
    ∃z:ℂ,z≠0 ∧ uniformU g z=u:=by
  have Gn:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  let a:ℂ:=u/g
  obtain ⟨b,B⟩:=IsAlgClosed.exists_pow_nat_eq (a^2-4) (by decide:0<2)
  let z:ℂ:=(a+b)/2
  have Q:z^2-a*z+1=0:=by
    unfold z
    linear_combination B/4
  have Z:z≠0:=by intro E;rw [E] at Q;norm_num at Q
  refine ⟨z,Z,?_⟩
  have H:z+z⁻¹=a:=by
    field_simp [Z]
    linear_combination Q
  unfold uniformU a at *
  rw [H]
  field_simp [Gn]

theorem root_off_unit(g:ℝ)(u z:ℂ)(U:0<u.im)(H:uniformU g z=u):‖z‖≠1:=by
  intro N
  have E:=Complex.inv_eq_conj N
  unfold uniformU at H
  rw [E] at H
  rw [←H] at U
  simp [Complex.mul_im,Complex.add_im,Complex.conj_im] at U

theorem exterior_exists(g:ℝ)(u:ℂ)(G:0<g)(U:0<u.im):
    ∃z:ℂ,1<‖z‖ ∧ uniformU g z=u:=by
  obtain ⟨z,Z,H⟩:=root_exists g u G
  have Q:=root_off_unit g u z U H
  by_cases N:1<‖z‖
  · exact ⟨z,N,H⟩
  · have M:‖z‖<1:=(lt_of_le_of_ne (not_lt.mp N) Q)
    refine ⟨z⁻¹,?_,by rw [xy_same_u,H]⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr Z)).mpr M

def exterior(g:ℝ)(u:ℂ):ℂ:=if H:0<g ∧ 0<u.im then Classical.choose (exterior_exists g u H.1 H.2) else 1

theorem exterior_spec(g:ℝ)(u:ℂ)(G:0<g)(U:0<u.im):
    1<‖exterior g u‖ ∧ uniformU g (exterior g u)=u:=by
  unfold exterior
  rw [dif_pos ⟨G,U⟩]
  exact Classical.choose_spec (exterior_exists g u G U)

theorem exterior_inv_bound(g:ℝ)(u:ℂ)(G:0<g)(U:0<u.im):
    ‖(exterior g u)⁻¹‖≤2*g/u.im:=by
  obtain ⟨N,E⟩:=exterior_spec g u G U
  have Z:exterior g u≠0:=norm_pos_iff.mp (lt_trans zero_lt_one N)
  have B:‖(exterior g u)⁻¹‖≤‖exterior g u‖:=by
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ N.le).trans N.le
  have A:‖u‖≤2*g*‖exterior g u‖:=by
    calc
      ‖u‖=‖uniformU g (exterior g u)‖:=congrArg norm E.symm
      _=g*‖exterior g u+(exterior g u)⁻¹‖:=by
        rw [uniformU,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
      _≤g*(‖exterior g u‖+‖(exterior g u)⁻¹‖):=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) G.le
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left B G.le]
  have T:u.im≤‖u‖:=by
    simpa only [abs_of_pos U] using Complex.abs_im_le_norm u
  rw [norm_inv]
  apply (le_div_iff₀ U).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr Z)).mpr (T.trans A)

#print axioms exterior_spec
#print axioms exterior_inv_bound
end AdS5CFT4.Perturbative.QSC.SmallSpin
