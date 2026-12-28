import AdS5CFT4.Perturbative.QSCShortCutAnalytic

/-! Actual shifted exterior Zhukovsky variables of the proposed
finite-coupling Konishi bottom moment Eq.(7), arXiv:2611.21843v1.
The uniform separation from the unit circle follows from the
original imaginary part, not a postulated numerical cutoff. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex Filter Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def shiftedPlus(g:ℝ)(a:ℕ)(u:ℝ):ℂ:=exterior g ((u:ℂ)+Complex.I*(a:ℂ)/2)
def shiftedMinus(g:ℝ)(a:ℕ)(u:ℝ):ℂ:=conj (shiftedPlus g a u)
def shiftedRadius(g:ℝ)(a:ℕ)(u:ℝ):ℝ:=‖shiftedPlus g a u‖
def shiftFloor(g:ℝ):ℝ:=1+1/(4*g)

theorem shifted_spec{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    1<shiftedRadius g a u ∧ rapidity g (shiftedPlus g a u)=(u:ℂ)+Complex.I*(a:ℂ)/2:=by
  have A0:0<(a:ℝ):=Nat.cast_pos.mpr A
  unfold shiftedRadius shiftedPlus
  apply exterior_spec _ _ G
  intro H
  have T:((u:ℂ)+Complex.I*(a:ℂ)/2).im=0:=H.1
  simp [Complex.add_im,Complex.div_im,Complex.mul_im] at T
  linarith

theorem shifted_minus_spec{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    ‖shiftedMinus g a u‖=shiftedRadius g a u ∧
      rapidity g (shiftedMinus g a u)=(u:ℂ)-Complex.I*(a:ℂ)/2:=by
  have E:=congrArg conj (shifted_spec G A u).2
  refine ⟨by simp [shiftedMinus,shiftedRadius],?_⟩
  have Z:conj (2:ℂ)=2:=by apply Complex.ext <;> norm_num [Complex.conj_re,Complex.conj_im]
  simpa [rapidity,shiftedMinus,map_add,map_mul,map_inv₀,map_div₀,sub_eq_add_neg,neg_div,Z] using E

theorem shifted_im_gap{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    (a:ℝ)/2≤g*(shiftedRadius g a u-(shiftedRadius g a u)⁻¹):=by
  let z:=shiftedPlus g a u
  let r:=shiftedRadius g a u
  have R:1<r:=(shifted_spec G A u).1
  have P:0<r:=by linarith
  have H:=congrArg Complex.im (shifted_spec G A u).2
  unfold rapidity at H
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.inv_im,
    Complex.normSq_eq_norm_sq,zero_mul,mul_zero,add_zero,zero_add] at H
  have T:(a:ℝ)/2=g*(z.im-z.im/r^2):=by
    have K:(Complex.I*(a:ℂ)/2).im=(a:ℝ)/2:=by simp [Complex.mul_im,Complex.div_im]
    change g*(z.im+-z.im/r^2)=(Complex.I*(a:ℂ)/2).im at H
    rw [K] at H
    simpa [sub_eq_add_neg,neg_div] using H.symm
  have C:0≤1-1/r^2:=by
    apply sub_nonneg.mpr
    exact (div_le_one (sq_pos_of_pos P)).mpr (by nlinarith)
  have M:z.im≤r:=(le_abs_self _).trans (abs_im_le_norm z)
  have E:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right M C) G.le
  have Z:r*(1-1/r^2)=r-r⁻¹:=by field_simp [P.ne'] <;> ring
  rw [Z] at E
  rw [T]
  convert E using 1
  field_simp [P.ne'] <;>ring

theorem shifted_floor_bound{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    shiftFloor g≤shiftedRadius g a u:=by
  let r:=shiftedRadius g a u
  have R:1<r:=(shifted_spec G A u).1
  have P:0<r:=by linarith
  have J:r-r⁻¹≤2*(r-1):=by
    field_simp [P.ne']
    nlinarith [sq_nonneg (r-1)]
  have T:=shifted_im_gap G A u
  change (a:ℝ)/2≤g*(r-r⁻¹) at T
  have D:=T.trans (mul_le_mul_of_nonneg_left J G.le)
  have a0:1≤(a:ℝ):=by exact_mod_cast (show 1≤a by omega)
  unfold shiftFloor
  change 1+1/(4*g)≤r
  have Z:1/(4*g)≤r-1:=(div_le_iff₀ (show 0<4*g by positivity)).mpr (by linarith)
  linarith

theorem shifted_norm_growth{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    |u|≤2*g*shiftedRadius g a u ∧ (a:ℝ)≤4*g*shiftedRadius g a u:=by
  let z:=shiftedPlus g a u
  let r:=shiftedRadius g a u
  have R:1<r:=(shifted_spec G A u).1
  have H:=congrArg norm (shifted_spec G A u).2.symm
  have P:‖(u:ℂ)+Complex.I*(a:ℂ)/2‖≤2*g*r:=by
    rw [H,rapidity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
    have E:=norm_add_le z z⁻¹
    rw [norm_inv] at E
    change ‖z+z⁻¹‖≤r+r⁻¹ at E
    exact (mul_le_mul_of_nonneg_left E G.le).trans (by
      have J:1≥r⁻¹:=inv_le_one_of_one_le₀ R.le
      nlinarith [mul_le_mul_of_nonneg_left J G.le])
  have U:=Complex.abs_re_le_norm ((u:ℂ)+Complex.I*(a:ℂ)/2)
  have V:=Complex.abs_im_le_norm ((u:ℂ)+Complex.I*(a:ℂ)/2)
  have X:(a:ℝ)≥0:=Nat.cast_nonneg a
  have Ur:((u:ℂ)+Complex.I*(a:ℂ)/2).re=u:=by simp [Complex.add_re,Complex.mul_re,Complex.div_re]
  have Vr:((u:ℂ)+Complex.I*(a:ℂ)/2).im=(a:ℝ)/2:=by simp [Complex.add_im,Complex.mul_im,Complex.div_im]
  rw [Ur] at U
  rw [Vr,abs_of_nonneg (by positivity)] at V
  exact ⟨U.trans P,by linarith [V.trans P]⟩

theorem shifted_denominator_lower{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    (a:ℝ)/(2*g)≤‖shiftedPlus g a u-(shiftedPlus g a u)⁻¹‖:=by
  have T:=shifted_im_gap G A u
  have R:=norm_sub_norm_le (shiftedPlus g a u) (shiftedPlus g a u)⁻¹
  rw [norm_inv] at R
  change shiftedRadius g a u-(shiftedRadius g a u)⁻¹≤_ at R
  exact ((div_le_iff₀ (show 0<2*g by positivity)).mpr (by linarith [T])).trans R

theorem shiftedPlus_cont{g:ℝ}(G:0<g){a:ℕ}(A:0<a):Continuous (shiftedPlus g a):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  have A0:0<(a:ℝ):=Nat.cast_pos.mpr A
  have P:((u:ℂ)+Complex.I*(a:ℂ)/2)∈slit g:=by
    intro H
    have E:((u:ℂ)+Complex.I*(a:ℂ)/2).im=0:=H.1
    simp [Complex.add_im,Complex.div_im,Complex.mul_im] at E
    linarith
  have F:Continuous (fun v:ℝ=>(v:ℂ)+Complex.I*(a:ℂ)/2):=Complex.continuous_ofReal.add continuous_const
  let f:ℝ→ℂ:=fun v=>(v:ℂ)+Complex.I*(a:ℂ)/2
  have J:ContinuousAt (exterior g) (f u):=exterior_continuousAt g G P
  have K:ContinuousAt f u:=F.continuousAt
  change ContinuousAt (exterior g ∘ f) u
  exact J.comp K

theorem shiftedMinus_cont{g:ℝ}(G:0<g){a:ℕ}(A:0<a):Continuous (shiftedMinus g a):=
  Complex.continuous_conj.comp (shiftedPlus_cont G A)

#print axioms shifted_im_gap
#print axioms shifted_floor_bound
#print axioms shifted_denominator_lower
end AdS5CFT4.Perturbative.KonishiSOv
