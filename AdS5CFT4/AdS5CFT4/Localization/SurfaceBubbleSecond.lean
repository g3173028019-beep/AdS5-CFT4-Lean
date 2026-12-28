import AdS5CFT4.Localization.SurfaceBubbleFirst

/-! Actual second derivatives of the point source and the reduced
weighted Laplacian. The identity includes u=0 away from the center. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter
open scoped Topology

noncomputable def zuu (a u y:ℝ) := 6*a^2*y^2*bigA a u y/(root a u y)^5
noncomputable def zyy (a u y:ℝ) :=
  2*a^2*(u+a^2-3*y^2)/(root a u y)^3-
    12*a^2*y^2*(u+a^2-y^2)*(bigA a u y-2*a^2)/(root a u y)^5

theorem zu_deriv {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>zu a v y) (zuu a u y) u := by
  have hR:=root_pos hd
  have D:=((hasDerivAt_const u (-2*a^2*y^2)).div ((root_u hd).pow 3)
    (pow_ne_zero _ hR.ne'))
  convert D using 1
  · exact rfl
  · unfold zuu
    simp only [Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,zero_mul,zero_sub]
    field_simp [ne_of_gt hR]
    ring

theorem zy_deriv {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>zy a u v) (zyy a u y) y := by
  have hR:=root_pos hd
  have Y := ((hasDerivAt_id y).const_mul (2*a^2))
  have B := ((hasDerivAt_id y).pow 2).const_sub (u+a^2)
  have D := (Y.mul B).div ((root_y hd).pow 3) (pow_ne_zero _ hR.ne')
  convert D using 1
  · exact rfl
  · unfold zyy
    simp only [Pi.pow_apply,Pi.mul_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,id_eq]
    field_simp [ne_of_gt hR]
    ring

theorem reduced_pde {a u y:ℝ} (hy:0<y) (hd:0<disc a u y) :
    4*zu a u y+4*u*zuu a u y+zyy a u y-zy a u y/y=0 := by
  have hR:=root_pos hd
  have hR2:=root_sq hd
  unfold zu zuu zy zyy
  field_simp [ne_of_gt hR,ne_of_gt hy]
  simp only [disc,bigA] at hR2 ⊢
  linear_combination (-12*a^2*y^2)*hR2

theorem disc_u_continuous (a y:ℝ) : Continuous (fun u:ℝ=>disc a u y) := by
  unfold disc bigA;fun_prop

theorem disc_y_continuous (a u:ℝ) : Continuous (fun y:ℝ=>disc a u y) := by
  unfold disc bigA;fun_prop

theorem actual_uu {a u y:ℝ} (hd:0<disc a u y) :
    deriv (fun v:ℝ=>deriv (fun w:ℝ=>source a w y) v) u=zuu a u y := by
  have H : ∀ᶠv in nhds u,0<disc a v y :=
    (disc_u_continuous a y).continuousAt.eventually (lt_mem_nhds hd)
  have hE : (fun v:ℝ=>deriv (fun w:ℝ=>source a w y) v) =ᶠ[nhds u]
      (fun v:ℝ=>zu a v y) := H.mono (fun v hv=>(first_u hv).deriv)
  exact hE.deriv_eq.trans (zu_deriv hd).deriv

theorem actual_yy {a u y:ℝ} (hd:0<disc a u y) :
    deriv (fun v:ℝ=>deriv (fun w:ℝ=>source a u w) v) y=zyy a u y := by
  have H : ∀ᶠv in nhds y,0<disc a u v :=
    (disc_y_continuous a u).continuousAt.eventually (lt_mem_nhds hd)
  have hE : (fun v:ℝ=>deriv (fun w:ℝ=>source a u w) v) =ᶠ[nhds y]
      (fun v:ℝ=>zy a u v) := H.mono (fun v hv=>(first_y hv).deriv)
  exact hE.deriv_eq.trans (zy_deriv hd).deriv

theorem actual_reduced_pde {a u y:ℝ} (hy:0<y) (hd:0<disc a u y) :
    4*deriv (fun v:ℝ=>source a v y) u+
    4*u*deriv (fun v:ℝ=>deriv (fun w:ℝ=>source a w y) v) u+
    deriv (fun v:ℝ=>deriv (fun w:ℝ=>source a u w) v) y-
    deriv (fun v:ℝ=>source a u v) y/y=0 := by
  rw [(first_u hd).deriv,(first_y hd).deriv,actual_uu hd,actual_yy hd]
  exact reduced_pde hy hd

#print axioms actual_reduced_pde
end AdS5CFT4.Localization.SurfaceBubble
