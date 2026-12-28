import AdS5CFT4.Localization.SurfaceBendingDilation
import AdS5CFT4.Localization.SurfaceDisplacementKernel
/-! The zero-mode anisotropic shape equation from the independently
derived quadratic action after the real radial dilation. Reuse the
original verified separated Poisson kernel (no new ansatz measure). -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBending
open SurfaceDisplacementKernel
def movedK(κ z x y:ℝ):ℝ:=K (slope κ*z) x y
theorem moved_dz(κ:ℝ){z:ℝ}(Z:0<z)(x y:ℝ):
    HasDerivAt (fun t↦movedK κ t x y) (slope κ*kz (slope κ*z) x y) z:=
  actual_source_derivative κ _ z _ (dz (mul_pos (slope_pos κ) Z) x y)
theorem moved_dzz(κ:ℝ){z:ℝ}(Z:0<z)(x y:ℝ):
    HasDerivAt (fun t↦deriv (fun s↦movedK κ s x y) t) (c κ*kzz (slope κ*z) x y) z:=by
  have S:=slope_pos κ
  have D:=actual_source_derivative κ _ z _ (dz2 (mul_pos S Z) x y)
  have E:HasDerivAt (fun t↦slope κ*kz (slope κ*t) x y) (c κ*kzz (slope κ*z) x y) z:=by
    convert D.const_mul (slope κ) using 1
    rw [←slope_sq]
    ring
  apply E.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Z] with t T
  exact (moved_dz κ T x y).deriv
theorem actual_moved_equation(κ:ℝ){z:ℝ}(Z:0<z)(x y:ℝ):
    deriv (fun t↦deriv (fun s↦movedK κ s x y) t) z-
      3/z*deriv (fun t↦movedK κ t x y) z+
      c κ*(deriv (fun t↦deriv (fun s↦movedK κ z s y) t) x+
           deriv (fun t↦deriv (fun s↦movedK κ z x s) t) y)=0:=by
  have S:=slope_pos κ
  have Y:=mul_pos S Z
  have H:=exact_PDE Y x y
  rw [actual_zz Y,actual_xx Y,actual_yy Y,(dz Y x y).deriv] at H
  rw [(moved_dzz κ Z x y).deriv,(moved_dz κ Z x y).deriv]
  change c κ*kzz (slope κ*z) x y-3/z*(slope κ*kz (slope κ*z) x y)+
    c κ*(deriv (fun t↦deriv (fun s↦K (slope κ*z) s y) t) x+
    deriv (fun t↦deriv (K (slope κ*z) x) t) y)=0
  rw [actual_xx Y,actual_yy Y]
  have H2:3/z*(slope κ*kz (slope κ*z) x y)=
      c κ*(3/(slope κ*z)*kz (slope κ*z) x y):=by
    rw [←slope_sq]
    field_simp [S.ne',Z.ne'] <;>ring
  rw [H2]
  linear_combination c κ*H
#print axioms actual_moved_equation
end AdS5CFT4.Localization.SurfaceBending
