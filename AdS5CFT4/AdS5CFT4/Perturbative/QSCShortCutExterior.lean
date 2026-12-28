import AdS5CFT4.Perturbative.QSCCurvatureSource
import AdS5CFT4.Perturbative.FermionFiniteGScatter
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The actual full physical short-cut Zhukovsky sheet at any positive
finite g, not merely the previously constructed real shifted upper
half-plane roots. Reuse the literal spectral map of the checked NLO
curvature source and its independently checked shell difference. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.BetheFiniteG (shell_difference)
open scoped ComplexConjugate Topology

def cut(g:ℝ):Set ℂ:={u|u.im=0 ∧ |u.re|≤2*g}
def slit(g:ℝ):Set ℂ:=(cut g)ᶜ

theorem cut_closed(g:ℝ):IsClosed (cut g):=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
theorem slit_open(g:ℝ):IsOpen (slit g):=(cut_closed g).isOpen_compl

theorem short_root_exists(g:ℝ)(u:ℂ)(G:0<g):
    ∃z:ℂ,z≠0 ∧ rapidity g z=u:=by
  let a:ℂ:=u/g
  obtain ⟨b,B⟩:=IsAlgClosed.exists_pow_nat_eq (a^2-4) (by decide:0<2)
  let z:ℂ:=(a+b)/2
  have Q:z^2-a*z+1=0:=by unfold z;linear_combination B/4
  have Z:z≠0:=by intro E;rw [E] at Q;norm_num at Q
  have J:z+z⁻¹=a:=by field_simp [Z];linear_combination Q
  refine ⟨z,Z,?_⟩
  unfold rapidity
  rw [J]
  unfold a
  field_simp [(Complex.ofReal_ne_zero.mpr G.ne')]

theorem unit_maps_cut(g:ℝ)(G:0<g){z:ℂ}(N:‖z‖=1):rapidity g z∈cut g:=by
  unfold rapidity
  rw [Complex.inv_eq_conj N]
  have A:=Complex.abs_re_le_norm z
  rw [N] at A
  change ((g:ℂ)*(z+conj z)).im=0 ∧ |((g:ℂ)*(z+conj z)).re|≤2*g
  constructor
  · simp [Complex.mul_im,Complex.add_im,Complex.conj_im]
  · simp [Complex.mul_re,Complex.add_re,Complex.conj_re,abs_mul,abs_of_pos G]
    have T:=mul_le_mul_of_nonneg_left A (show 0≤2*g by positivity)
    simpa [show z.re+z.re=2*z.re by ring,abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),mul_left_comm,mul_assoc] using T

theorem short_exterior_exists(g:ℝ)(u:ℂ)(G:0<g)(U:u∈slit g):
    ∃z:ℂ,1<‖z‖ ∧ rapidity g z=u:=by
  obtain ⟨z,Z,E⟩:=short_root_exists g u G
  have N:‖z‖≠1:=by intro V;exact U (E ▸ unit_maps_cut g G V)
  by_cases T:1<‖z‖
  · exact ⟨z,T,E⟩
  · have W:‖z‖<1:=lt_of_le_of_ne (not_lt.mp T) N
    refine ⟨z⁻¹,?_,?_⟩
    · rw [norm_inv];exact (one_lt_inv₀ (norm_pos_iff.mpr Z)).mpr W
    · unfold rapidity at *
      rw [inv_inv,add_comm,E]

theorem exterior_product_nonzero {x y:ℂ}(X:1<‖x‖)(Y:1<‖y‖):1-x⁻¹*y⁻¹≠0:=by
  have A:‖x‖⁻¹<1:=(inv_lt_one₀ (by linarith)).mpr X
  have B:‖y‖⁻¹<1:=(inv_lt_one₀ (by linarith)).mpr Y
  have N:‖x⁻¹*y⁻¹‖<1:=by
    rw [norm_mul,norm_inv,norm_inv]
    exact (mul_le_of_le_one_right (by positivity) B.le).trans_lt A
  intro E
  rw [←sub_eq_zero.mp E,norm_one] at N
  exact (lt_irrefl _ N)

theorem short_difference(g:ℝ){x y:ℂ}(X:x≠0)(Y:y≠0):
    rapidity g x-rapidity g y=(g:ℂ)*(x-y)*(1-x⁻¹*y⁻¹):=by
  unfold rapidity
  exact shell_difference (g:ℂ) x y X Y

theorem exterior_unique(g:ℝ)(G:0<g){x y:ℂ}(X:1<‖x‖)(Y:1<‖y‖)(E:rapidity g x=rapidity g y):x=y:=by
  have Z:x≠0:=norm_pos_iff.mp (by linarith)
  have W:y≠0:=norm_pos_iff.mp (by linarith)
  have J:=short_difference g Z W
  rw [E,sub_self] at J
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have T:(g:ℂ)*(x-y)=0:=(mul_eq_zero.mp J.symm).resolve_right (exterior_product_nonzero X Y)
  exact sub_eq_zero.mp ((mul_eq_zero.mp T).resolve_left N)

def exterior(g:ℝ)(u:ℂ):ℂ:=by
  classical
  exact if H:0<g ∧ u∈slit g then Classical.choose (short_exterior_exists g u H.1 H.2) else 1

theorem exterior_spec(g:ℝ)(u:ℂ)(G:0<g)(U:u∈slit g):1<‖exterior g u‖ ∧ rapidity g (exterior g u)=u:=by
  classical
  unfold exterior
  rw [dif_pos ⟨G,U⟩]
  exact Classical.choose_spec (short_exterior_exists g u G U)

theorem exterior_ne(g:ℝ)(u:ℂ)(G:0<g)(U:u∈slit g):exterior g u≠0:=
  norm_pos_iff.mp (lt_trans zero_lt_one (exterior_spec g u G U).1)

#print axioms exterior_spec
#print axioms exterior_unique
end AdS5CFT4.Perturbative.QSC.ShortCut
