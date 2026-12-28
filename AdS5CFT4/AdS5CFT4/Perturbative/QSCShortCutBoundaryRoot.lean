import AdS5CFT4.Perturbative.QSCShortCutAnalytic

/-! Exact original short-cut boundary roots and quantitative approach
control from the actual exterior spectral equation. The upper/lower
sheet is selected by imaginary-part sign, not an arbitrary square root
branch choice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Real Complex Set Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def upperRoot(g c:ℝ):ℂ:=⟨c/(2*g),√(1-(c/(2*g))^2)⟩

theorem edge_normalized_lt(g c:ℝ)(G:0<g)(C:|c|<2*g):|c/(2*g)|<1:=by
  rw [abs_div,abs_of_pos (by positivity:0<2*g)]
  exact (div_lt_one (by positivity)).mpr C

theorem upperRoot_im_pos(g c:ℝ)(G:0<g)(C:|c|<2*g):0<(upperRoot g c).im:=by
  have A:=edge_normalized_lt g c G C
  have T:(c/(2*g))^2<1:=by
    rw [←sq_abs]
    simpa using pow_lt_pow_left₀ A (abs_nonneg _) (by decide:2≠0)
  exact sqrt_pos_of_pos (sub_pos.mpr T)

theorem upperRoot_norm(g c:ℝ)(G:0<g)(C:|c|<2*g):‖upperRoot g c‖=1:=by
  have A:=edge_normalized_lt g c G C
  have T:(c/(2*g))^2≤1:=by rw [←sq_abs];simpa using pow_le_pow_left₀ (abs_nonneg _) A.le 2
  have E:Complex.normSq (upperRoot g c)=1:=by
    rw [Complex.normSq_apply]
    change (c/(2*g))*(c/(2*g))+(√(1-(c/(2*g))^2))*(√(1-(c/(2*g))^2))=1
    rw [show (√(1-(c/(2*g))^2))*(√(1-(c/(2*g))^2))=(√(1-(c/(2*g))^2))^2 by ring,Real.sq_sqrt (sub_nonneg.mpr T)]
    ring
  rw [Complex.normSq_eq_norm_sq] at E
  nlinarith [norm_nonneg (upperRoot g c)]

theorem upperRoot_map(g c:ℝ)(G:0<g)(C:|c|<2*g):rapidity g (upperRoot g c)=(c:ℂ):=by
  unfold rapidity
  rw [Complex.inv_eq_conj (upperRoot_norm g c G C)]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.add_re,upperRoot]
    field_simp [G.ne']
    ring
  · simp [Complex.mul_im,Complex.add_im,upperRoot]

theorem exterior_im_formula(g:ℝ){z:ℂ}:
    (rapidity g z).im=g*z.im*(1-(Complex.normSq z)⁻¹):=by
  unfold rapidity
  simp [Complex.mul_im,Complex.add_im,Complex.inv_im,div_eq_mul_inv]
  ring

theorem exterior_im_sign(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):
    0<u.im→0<(exterior g u).im:=by
  intro P
  have E:=exterior_spec g u G U
  have A:1<Complex.normSq (exterior g u):=by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [E.1]
  have B:0<1-(Complex.normSq (exterior g u))⁻¹:=
    sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr A)
  rw [←E.2,exterior_im_formula] at P
  by_contra! N
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos G.le N) B.le)) P

theorem exterior_norm_bound(g:ℝ){u:ℂ}(G:0<g)(U:u∈slit g):
    ‖exterior g u‖≤1+‖u‖/g:=by
  let z:=exterior g u
  have E:=exterior_spec g u G U
  have F:z=u/g-z⁻¹:=by
    have H:rapidity g z=u:=E.2
    unfold rapidity at H
    field_simp [Complex.ofReal_ne_zero.mpr G.ne']
    linear_combination H
  have N:‖z⁻¹‖≤1:=by rw [norm_inv];exact inv_le_one_of_one_le₀ E.1.le
  change ‖z‖≤_
  rw [F]
  have T:=norm_sub_le (u/(g:ℂ)) z⁻¹
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G] at T
  linarith

theorem exact_boundary_factorization(g c:ℝ)(G:0<g)(C:|c|<2*g)
    {u:ℂ}(U:u∈slit g):
    ‖u-(c:ℂ)‖*‖exterior g u‖=
      g*‖exterior g u-upperRoot g c‖*‖exterior g u-(upperRoot g c)⁻¹‖:=by
  let x:=exterior g u
  let z:=upperRoot g c
  have X:x≠0:=exterior_ne g u G U
  have Z:z≠0:=norm_ne_zero_iff.mp (by rw [upperRoot_norm g c G C];norm_num)
  have H:=short_difference g X Z
  rw [(exterior_spec g u G U).2,upperRoot_map g c G C] at H
  have E:(u-(c:ℂ))*x=(g:ℂ)*(x-z)*(x-z⁻¹):=by
    calc
      _=((g:ℂ)*(x-z)*(1-x⁻¹*z⁻¹))*x:=by rw [←H]
      _=_:=by field_simp [X,Z]
  have T:=congrArg norm E
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G] using T

theorem upper_boundary_bound(g c:ℝ)(G:0<g)(C:|c|<2*g){u:ℂ}(U:0<u.im):
    g*(upperRoot g c).im*‖exterior g u-upperRoot g c‖≤‖u-(c:ℂ)‖*‖exterior g u‖:=by
  have E:u∈slit g:=fun A=> (ne_of_gt U) A.1
  let x:=exterior g u
  let z:=upperRoot g c
  have Y:0<x.im:=exterior_im_sign g G E U
  have Z:0<z.im:=upperRoot_im_pos g c G C
  have N:z.im≤‖x-z⁻¹‖:=by
    have S:=Complex.abs_im_le_norm (x-z⁻¹)
    rw [Complex.inv_eq_conj (upperRoot_norm g c G C),Complex.sub_im,Complex.conj_im,sub_neg_eq_add,
      abs_of_pos (add_pos Y Z)] at S
    rw [←Complex.inv_eq_conj (upperRoot_norm g c G C)] at S
    exact (le_add_of_nonneg_left Y.le).trans S
  have T:=exact_boundary_factorization g c G C E
  change g*z.im*‖x-z‖≤_
  rw [T,mul_right_comm]
  exact mul_le_mul_of_nonneg_left N (by positivity)

#print axioms upperRoot_map
#print axioms upper_boundary_bound
end AdS5CFT4.Perturbative.QSC.ShortCut
