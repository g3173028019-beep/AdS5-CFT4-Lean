import AdS5CFT4.Localization.SurfaceBubbleSecond

/-! Lift the reduced u-equation to the literal Cartesian derivatives
∂x₁²+∂x₂²+∂y²−y⁻¹∂y, and sum arbitrary finitely many distinct sources
on the complement of their centers. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter Finset
open scoped Topology

def axisU (b v x:ℝ) := (x-b)^2+v
noncomputable def axisZ (a b v y x:ℝ) := source a (axisU b v x) y
noncomputable def axisD (a b v y x:ℝ) := 2*(x-b)*zu a (axisU b v x) y
noncomputable def axisDD (a b v y x:ℝ) :=
  2*zu a (axisU b v x) y+4*(x-b)^2*zuu a (axisU b v x) y

theorem axisU_deriv (b v x:ℝ) :
    HasDerivAt (axisU b v) (2*(x-b)) x := by
  convert (((hasDerivAt_id x).sub_const b).pow 2).add_const v using 1
  · rfl
  · simp

theorem axisZ_deriv {a b v y x:ℝ} (hd:0<disc a (axisU b v x) y) :
    HasDerivAt (axisZ a b v y) (axisD a b v y x) x := by
  have H := (first_u hd).comp x (axisU_deriv b v x)
  change HasDerivAt ((fun v:ℝ=>source a v y) ∘ axisU b v) (2*(x-b)*zu a (axisU b v x) y) x
  convert H using 1
  ring

theorem axisD_deriv {a b v y x:ℝ} (hd:0<disc a (axisU b v x) y) :
    HasDerivAt (axisD a b v y) (axisDD a b v y x) x := by
  have Z := (zu_deriv hd).comp x (axisU_deriv b v x)
  have X := ((hasDerivAt_id x).sub_const b).const_mul 2
  convert X.mul Z using 1
  · rfl
  · unfold axisDD
    simp only [Function.comp_apply,id_eq]
    ring

theorem axis_actual_second {a b v y x:ℝ} (hd:0<disc a (axisU b v x) y) :
    HasDerivAt (fun t:ℝ=>deriv (axisZ a b v y) t) (axisDD a b v y x) x := by
  have C : Continuous (fun t:ℝ=>disc a (axisU b v t) y) :=
    (disc_u_continuous a y).comp (by unfold axisU;fun_prop)
  have H : ∀ᶠt in nhds x,0<disc a (axisU b v t) y :=
    C.continuousAt.eventually (lt_mem_nhds hd)
  have E : (fun t:ℝ=>deriv (axisZ a b v y) t) =ᶠ[nhds x]
      (axisD a b v y) := H.mono (fun t ht=>(axisZ_deriv ht).deriv)
  exact (axisD_deriv hd).congr_of_eventuallyEq E

structure Center where
  a : ℝ
  x1 : ℝ
  x2 : ℝ

def radialU (c:Center) (x w:ℝ) := (x-c.x1)^2+(w-c.x2)^2
noncomputable def localZ (c:Center) (x w y:ℝ) := source c.a (radialU c x w) y

theorem localZ_x {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    HasDerivAt (fun t:ℝ=>localZ c t w y) (axisD c.a c.x1 ((w-c.x2)^2) y x) x :=
  axisZ_deriv hd

theorem localZ_xx {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    HasDerivAt (fun t:ℝ=>deriv (fun s:ℝ=>localZ c s w y) t)
      (axisDD c.a c.x1 ((w-c.x2)^2) y x) x :=
  axis_actual_second hd

theorem localZ_w {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    HasDerivAt (fun t:ℝ=>localZ c x t y) (axisD c.a c.x2 ((x-c.x1)^2) y w) w := by
  have H : (fun t:ℝ=>localZ c x t y)=axisZ c.a c.x2 ((x-c.x1)^2) y := by
    funext t;unfold localZ radialU axisZ axisU;rw [add_comm]
  rw [H]
  apply axisZ_deriv
  simpa [axisU,radialU,add_comm] using hd

theorem localZ_ww {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    HasDerivAt (fun t:ℝ=>deriv (fun s:ℝ=>localZ c x s y) t)
      (axisDD c.a c.x2 ((x-c.x1)^2) y w) w := by
  have H : (fun t:ℝ=>localZ c x t y)=axisZ c.a c.x2 ((x-c.x1)^2) y := by
    funext t;unfold localZ radialU axisZ axisU;rw [add_comm]
  rw [H]
  apply axis_actual_second
  simpa [axisU,radialU,add_comm] using hd

theorem localZ_yy {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    HasDerivAt (fun t:ℝ=>deriv (fun s:ℝ=>localZ c x w s) t)
      (zyy c.a (radialU c x w) y) y := by
  have H : ∀ᶠt in nhds y,0<disc c.a (radialU c x w) t :=
    (disc_y_continuous c.a (radialU c x w)).continuousAt.eventually (lt_mem_nhds hd)
  have E : (fun t:ℝ=>deriv (fun s:ℝ=>localZ c x w s) t) =ᶠ[nhds y]
      (fun t:ℝ=>zy c.a (radialU c x w) t) := H.mono (fun t ht=>(first_y ht).deriv)
  exact (zy_deriv hd).congr_of_eventuallyEq E

theorem local_pde {c:Center} {x w y:ℝ} (hy:0<y) (hd:0<disc c.a (radialU c x w) y) :
    axisDD c.a c.x1 ((w-c.x2)^2) y x+axisDD c.a c.x2 ((x-c.x1)^2) y w+
      zyy c.a (radialU c x w) y-zy c.a (radialU c x w) y/y=0 := by
  have H:=reduced_pde hy hd
  unfold axisDD
  simp only [axisU,radialU] at H ⊢
  rw [add_comm ((w-c.x2)^2) ((x-c.x1)^2)]
  linear_combination H

theorem actual_cartesian_pde {c:Center} {x w y:ℝ} (hy:0<y) (hd:0<disc c.a (radialU c x w) y) :
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>localZ c s w y) t) x+
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>localZ c x s y) t) w+
    deriv (fun t:ℝ=>deriv (fun s:ℝ=>localZ c x w s) t) y-
      deriv (fun s:ℝ=>localZ c x w s) y/y=0 := by
  rw [(localZ_xx hd).deriv,(localZ_ww hd).deriv,(localZ_yy hd).deriv]
  change _+_+_-deriv (fun s:ℝ=>source c.a (radialU c x w) s) y/y=0
  rw [(first_y hd).deriv]
  exact local_pde hy hd

#print axioms actual_cartesian_pde
end AdS5CFT4.Localization.SurfaceBubble
