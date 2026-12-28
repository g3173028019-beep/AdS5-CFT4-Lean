import AdS5CFT4.Localization.DGWRankHeat
/-! # Actual hyperbolic cell derivatives
At each nonzero lattice vector and interior parameter y>0, the
local hyperbolic Laplacian is a genuine second derivative of the
actual rank-N Laplace transform, not a formal differentiation of a
conditionally convergent sum.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankHyperbolic
open DGWRankHeat DGWRankLattice
def u(a b x y:ℝ):ℝ:=π*((a+b*x)^2+b^2*y^2)/y
def ux(a b x y:ℝ):ℝ:=2*π*b*(a+b*x)/y
def uy(a b x y:ℝ):ℝ:=π*(b^2-(a+b*x)^2/y^2)
def uxx(b y:ℝ):ℝ:=2*π*b^2/y
def uyy(a b x y:ℝ):ℝ:=2*π*(a+b*x)^2/y^3
theorem pos {a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):0 < u a b x y:=by
  unfold u
  apply div_pos (mul_pos pi_pos _) Y
  rcases eq_or_ne b 0 with E|E
  · subst b;simpa using sq_pos_of_ne_zero (Z.resolve_right (not_not_intro rfl))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero E) (sq_pos_of_ne_zero Y.ne'))
theorem xD(a b x y:ℝ):HasDerivAt (fun x ↦u a b x y) (ux a b x y) x:=by
  unfold u ux
  apply (((((hasDerivAt_id' x).const_mul b).const_add a).pow 2).add_const (b^2*y^2) |>.const_mul π |>.div_const y).congr_deriv
  ring
theorem xD2(a b x y:ℝ):HasDerivAt (fun x ↦ux a b x y) (uxx b y) x:=by
  unfold ux uxx
  convert (((hasDerivAt_id' x).const_mul b).const_add a |>.const_mul (2*π*b) |>.div_const y) using 1 <;>ring
theorem yD(a b x:ℝ){y:ℝ}(Y:0 < y):HasDerivAt (fun y ↦u a b x y) (uy a b x y) y:=by
  unfold u uy
  apply (((((hasDerivAt_id' y).pow 2).const_mul (b^2)).const_add ((a+b*x)^2)).const_mul π |>.div (hasDerivAt_id' y) Y.ne').congr_deriv
  dsimp;field_simp [Y.ne'] <;>ring
theorem yD2(a b x:ℝ){y:ℝ}(Y:0 < y):HasDerivAt (fun y ↦uy a b x y) (uyy a b x y) y:=by
  unfold uy uyy
  have D:=((hasDerivAt_id' y).pow 2).inv (pow_ne_zero 2 Y.ne')
  convert (((D.const_mul ((a+b*x)^2)).neg.const_add (b^2)).const_mul π) using 1
  · funext v;rw [div_eq_mul_inv];simp only [Pi.inv_apply,Pi.pow_apply,Pi.neg_apply,id_eq];ring
  · dsimp;field_simp [Y.ne'] <;>ring
theorem trace_id(a b x:ℝ){y:ℝ}(Y:0 < y):y^2*(uxx b y+uyy a b x y)=2*u a b x y:=by
  unfold u uxx uyy;field_simp [Y.ne'] <;>ring
theorem norm_id(a b x:ℝ){y:ℝ}(Y:0 < y):y^2*((ux a b x y)^2+(uy a b x y)^2)= (u a b x y)^2:=by
  unfold u ux uy;field_simp [Y.ne'] <;>ring
def F(n:ℕ)(a b x y:ℝ):ℝ:=rankCell n (u a b x y)
set_option maxHeartbeats 800000 in
theorem first_x {n:ℕ}(N:2 ≤ n){a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):
    HasDerivAt (fun x ↦F n a b x y) (heat n 1 (u a b x y)*ux a b x y) x:=by
  have E:HasDerivAt (rankCell n) (heat n 1 (u a b x y)) (u a b x y):=cell_D N (pos Y Z)
  exact E.comp x (xD a b x y)
set_option maxHeartbeats 800000 in
theorem first_y {n:ℕ}(N:2 ≤ n){a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):
    HasDerivAt (fun y ↦F n a b x y) (heat n 1 (u a b x y)*uy a b x y) y:=by
  have E:HasDerivAt (rankCell n) (heat n 1 (u a b x y)) (u a b x y):=cell_D N (pos Y Z)
  exact E.comp y (yD a b x Y)
set_option maxHeartbeats 800000 in
theorem second_x {n:ℕ}(N:2 ≤ n){a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):
    HasDerivAt (deriv (fun x ↦F n a b x y))
      (heat n 2 (u a b x y)*(ux a b x y)^2+heat n 1 (u a b x y)*uxx b y) x:=by
  have D:=(((heat_D N 1 (pos Y Z)).comp x (xD a b x y)).mul (xD2 a b x y))
  apply (D.congr_deriv (by simp only [Function.comp_apply];ring)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun v ↦(first_x N (x:=v) Y Z).deriv)
set_option maxHeartbeats 800000 in
theorem second_y {n:ℕ}(N:2 ≤ n){a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):
    HasDerivAt (deriv (fun y ↦F n a b x y))
      (heat n 2 (u a b x y)*(uy a b x y)^2+heat n 1 (u a b x y)*uyy a b x y) y:=by
  have D:=(((heat_D N 1 (pos Y Z)).comp y (yD a b x Y)).mul (yD2 a b x Y))
  apply (D.congr_deriv (by simp only [Function.comp_apply];ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Y] with v V
  exact (first_y N (y:=v) V Z).deriv
theorem laplace {n:ℕ}(N:2 ≤ n){a b x y:ℝ}(Y:0 < y)(Z:a≠0∨b≠0):
    y^2*(deriv (deriv (fun x ↦F n a b x y)) x+
         deriv (deriv (fun y ↦F n a b x y)) y)=
       (u a b x y)^2*heat n 2 (u a b x y)+2*u a b x y*heat n 1 (u a b x y):=by
  rw [(second_x N Y Z).deriv,(second_y N Y Z).deriv]
  have H:=trace_id a b x Y
  have K:=norm_id a b x Y
  linear_combination heat n 1 (u a b x y)*H+heat n 2 (u a b x y)*K
#print axioms laplace
end AdS5CFT4.Localization.DGWRankHyperbolic
