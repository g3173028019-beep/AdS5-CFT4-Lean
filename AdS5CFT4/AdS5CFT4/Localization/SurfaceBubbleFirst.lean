import AdS5CFT4.Localization.SurfaceBubbleMaster

/-! True first derivatives of the actual single point master and
azimuthal connection; no asserted derivative field. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real

noncomputable def zu (a u y:ℝ) := -2*a^2*y^2/(root a u y)^3
noncomputable def zy (a u y:ℝ) := 2*a^2*y*(u+a^2-y^2)/(root a u y)^3

theorem first_u {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>source a v y) (zu a u y) u := by
  have A : HasDerivAt (fun v:ℝ=>bigA a v y) 1 u := by
    simpa [bigA] using (((hasDerivAt_id u).add_const (y^2)).add_const (a^2))
  have R:= (root_u hd).const_mul 2
  have H := (A.div R (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (root_pos hd)))).sub_const (1/2)
  have hR:=root_pos hd
  have hR2:=root_sq hd
  convert H using 1
  · exact rfl
  · unfold zu
    field_simp [ne_of_gt hR]
    simp only [disc,bigA] at hR2 ⊢
    nlinarith

theorem first_y {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>source a u v) (zy a u y) y := by
  have A : HasDerivAt (fun v:ℝ=>bigA a u v) (2*y) y := by
    simpa [bigA] using ((((hasDerivAt_id y).pow 2).const_add u).add_const (a^2))
  have R:= (root_y hd).const_mul 2
  have H := (A.div R (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (root_pos hd)))).sub_const (1/2)
  have hR:=root_pos hd
  have hR2:=root_sq hd
  convert H using 1
  · exact rfl
  · unfold zy
    field_simp [ne_of_gt hR]
    simp only [disc,bigA] at hR2 ⊢
    linear_combination -y*hR2

theorem conn_u {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>conn a v y) (a^2*(u+a^2-y^2)/(root a u y)^3) u := by
  have A : HasDerivAt (fun v:ℝ=>bigA a v y) 1 u := by
    simpa [bigA] using (((hasDerivAt_id u).add_const (y^2)).add_const (a^2))
  have R:= (root_u hd).const_mul 2
  have H := ((A.sub_const (2*a^2)).div R (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (root_pos hd)))).sub_const (1/2)
  have hR:=root_pos hd
  have hR2:=root_sq hd
  convert H using 1
  · exact rfl
  · field_simp [ne_of_gt hR]
    simp only [disc,bigA] at hR2 ⊢
    nlinarith

theorem conn_y {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>conn a u v) (4*a^2*y*u/(root a u y)^3) y := by
  have A : HasDerivAt (fun v:ℝ=>bigA a u v) (2*y) y := by
    simpa [bigA] using ((((hasDerivAt_id y).pow 2).const_add u).add_const (a^2))
  have R:= (root_y hd).const_mul 2
  have H := ((A.sub_const (2*a^2)).div R (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (root_pos hd)))).sub_const (1/2)
  have hR:=root_pos hd
  have hR2:=root_sq hd
  convert H using 1
  · exact rfl
  · field_simp [ne_of_gt hR]
    simp only [disc,bigA] at hR2 ⊢
    linear_combination -y*hR2

#print axioms first_u
#print axioms first_y
#print axioms conn_u
#print axioms conn_y
end AdS5CFT4.Localization.SurfaceBubble
