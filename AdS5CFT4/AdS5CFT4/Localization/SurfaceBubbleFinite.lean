import AdS5CFT4.Localization.SurfaceBubbleCartesian

/-! Arbitrary finite source superposition with the original z=1/2
boundary datum, positive interior warp branch, and the full actual
Cartesian weighted PDE away from all point centers. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter Finset
open scoped Topology

noncomputable def totalZ {m:ℕ} (c:Fin m→Center) (x w y:ℝ) : ℝ :=
  1/2+∑i:Fin m,localZ (c i) x w y

theorem total_boundary {m:ℕ} (c:Fin m→Center) (ha:∀i,0<(c i).a) (x w:ℝ) :
    totalZ c x w 0=1/2 := by
  unfold totalZ localZ
  have H : ∑i:Fin m,source (c i).a (radialU (c i) x w) 0=0 := by
    apply sum_eq_zero
    intro i _
    exact source_boundary (ha i) (by unfold radialU;positivity)
  rw [H,add_zero]

theorem total_positive {m:ℕ} (hm:0<m) (c:Fin m→Center) (ha:∀i,0<(c i).a)
    (x w y:ℝ) (hy:0<y) (hd:∀i,0<disc (c i).a (radialU (c i) x w) y) :
    1/2<totalZ c x w y := by
  unfold totalZ localZ
  have H : 0 < ∑i:Fin m,source (c i).a (radialU (c i) x w) y :=
    Finset.sum_pos (fun i _=>source_positive (ha i) (by unfold radialU;positivity) hy (hd i))
      (by exact ⟨⟨0,hm⟩,by simp⟩)
  linarith

theorem actual_sum_deriv {m:ℕ} (f:Fin m→ℝ→ℝ) (x:ℝ)
    (h:∀i,DifferentiableAt ℝ (f i) x) :
    deriv (fun t:ℝ=>(1/2:ℝ)+∑i:Fin m,f i t) x=∑i:Fin m,deriv (f i) x := by
  have H := HasDerivAt.fun_sum (u:=univ) (fun (i:Fin m) _=>(h i).hasDerivAt)
  exact (H.const_add (1/2)).deriv

theorem actual_sum_second {m:ℕ} (f:Fin m→ℝ→ℝ) (x:ℝ)
    (h1:∀ᶠt in nhds x,∀i,DifferentiableAt ℝ (f i) t)
    (h2:∀i,DifferentiableAt ℝ (deriv (f i)) x) :
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>(1/2:ℝ)+∑i:Fin m,f i s) t) x=
      ∑i:Fin m,deriv (deriv (f i)) x := by
  have H : HasDerivAt (fun t:ℝ=>∑i:Fin m,deriv (f i) t)
      (∑i:Fin m,deriv (deriv (f i)) x) x :=
    HasDerivAt.fun_sum (u:=univ) (fun i _=>(h2 i).hasDerivAt)
  have E : (fun t:ℝ=>deriv (fun s:ℝ=>(1/2:ℝ)+∑i:Fin m,f i s) t) =ᶠ[nhds x]
      (fun t:ℝ=>∑i:Fin m,deriv (f i) t) := h1.mono (fun t ht=>actual_sum_deriv f t ht)
  exact (H.congr_of_eventuallyEq E).deriv

theorem all_disc_x {m:ℕ} (c:Fin m→Center) (x w y:ℝ)
    (hd:∀i,0<disc (c i).a (radialU (c i) x w) y) :
    ∀ᶠt in nhds x,∀i,0<disc (c i).a (radialU (c i) t w) y := by
  apply eventually_all.mpr
  intro i
  have C : Continuous (fun t:ℝ=>disc (c i).a (radialU (c i) t w) y) :=
    (disc_u_continuous (c i).a y).comp (by unfold radialU;fun_prop)
  exact C.continuousAt.eventually (lt_mem_nhds (hd i))

theorem all_disc_w {m:ℕ} (c:Fin m→Center) (x w y:ℝ)
    (hd:∀i,0<disc (c i).a (radialU (c i) x w) y) :
    ∀ᶠt in nhds w,∀i,0<disc (c i).a (radialU (c i) x t) y := by
  apply eventually_all.mpr
  intro i
  have C : Continuous (fun t:ℝ=>disc (c i).a (radialU (c i) x t) y) :=
    (disc_u_continuous (c i).a y).comp (by unfold radialU;fun_prop)
  exact C.continuousAt.eventually (lt_mem_nhds (hd i))

theorem all_disc_y {m:ℕ} (c:Fin m→Center) (x w y:ℝ)
    (hd:∀i,0<disc (c i).a (radialU (c i) x w) y) :
    ∀ᶠt in nhds y,∀i,0<disc (c i).a (radialU (c i) x w) t := by
  apply eventually_all.mpr
  intro i
  exact (disc_y_continuous (c i).a (radialU (c i) x w)).continuousAt.eventually (lt_mem_nhds (hd i))

theorem actual_finite_pde {m:ℕ} (c:Fin m→Center) {x w y:ℝ} (hy:0<y)
    (hd:∀i,0<disc (c i).a (radialU (c i) x w) y) :
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>totalZ c s w y) t) x+
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>totalZ c x s y) t) w+
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>totalZ c x w s) t) y-
      deriv (fun s:ℝ=>totalZ c x w s) y/y=0 := by
  have Hx:=actual_sum_second (fun i t=>localZ (c i) t w y) x
    ((all_disc_x c x w y hd).mono (fun t ht i=>(localZ_x (ht i)).differentiableAt))
    (fun i=>(localZ_xx (hd i)).differentiableAt)
  have Hw:=actual_sum_second (fun i t=>localZ (c i) x t y) w
    ((all_disc_w c x w y hd).mono (fun t ht i=>(localZ_w (ht i)).differentiableAt))
    (fun i=>(localZ_ww (hd i)).differentiableAt)
  have Hy:=actual_sum_second (fun i t=>localZ (c i) x w t) y
    ((all_disc_y c x w y hd).mono (fun t ht i=>(first_y (ht i)).differentiableAt))
    (fun i=>(localZ_yy (hd i)).differentiableAt)
  have Dy:=actual_sum_deriv (fun i t=>localZ (c i) x w t) y
    (fun i=>(first_y (hd i)).differentiableAt)
  unfold totalZ
  rw [Hx,Hw,Hy,Dy,←sum_add_distrib,←sum_add_distrib,sum_div,←sum_sub_distrib]
  apply sum_eq_zero
  intro i _
  exact actual_cartesian_pde hy (hd i)

#print axioms total_boundary
#print axioms actual_finite_pde
end AdS5CFT4.Localization.SurfaceBubble
