import AdS5CFT4.Moduli.CoulombYukawaFrame
/-! Actual proper frame through any mass point. Two real
hyperplane reflections suffice to take the ordered reference
normal to a specified unit normal while preserving orientation.
No globally smooth frame is asserted or needed for density. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix Submodule
open scoped Matrix InnerProductSpace

theorem mirror_formula(v x:E6):
    mirror v x=x-(2*inner ℝ v x/‖v‖^2) • v:=by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,neg_sub,two_smul,←add_smul]
  congr 1
  congr 1
  simp [RCLike.ofReal_real_eq_id] <;>ring

theorem mirror_det(v:E6)(hv:v≠0):orientationDet (mirror v) = -1:=by
  change LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton hv]
  norm_num

theorem every_unit_proper_frame(x:E6)(hx:‖x‖=1):
    ∃g:E6≃ₗᵢ[ℝ]E6,orientationDet g=1 ∧ transformedNormal g=x:=by
  let r:=refFrame 0
  have rn:‖r‖=1:=reference_unit
  by_cases he:r=x
  · refine ⟨1,?_,?_⟩
    · exact LinearMap.det.map_one
    · simpa [transformedNormal,r] using he
  · let u:=refFrame 1
    have un:u≠0:=by
      have H:inner ℝ u u=1:=by unfold u;rw [actual_ref_gram];simp
      intro hh;rw [hh,inner_zero_right] at H;norm_num at H
    have ur:inner ℝ u r=0:=by unfold u r;rw [actual_ref_gram];norm_num
    have vn:r-x≠0:=sub_ne_zero.mpr he
    have d:‖r-x‖^2=2*inner ℝ (r-x) r:=by
      rw [norm_sub_sq_real,inner_sub_left,rn,hx,real_inner_self_eq_norm_sq,rn,real_inner_comm x r]
      ring
    have C:2*inner ℝ (r-x) r/‖r-x‖^2=1:=by
      rw [←d,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr vn))]
    have H1:mirror u r=r:=by rw [mirror_formula,ur,mul_zero,zero_div,zero_smul,sub_zero]
    have H2:mirror (r-x) r=x:=by
      rw [mirror_formula,C,one_smul]
      abel
    refine ⟨mirror (r-x)*mirror u,?_,?_⟩
    · rw [orient_mul,mirror_det _ vn,mirror_det _ un]
      norm_num
    · change mirror (r-x) (mirror u r)=x
      rw [H1,H2]

#print axioms every_unit_proper_frame
end AdS5CFT4.Moduli.YukawaWinding
