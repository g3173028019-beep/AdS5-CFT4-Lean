import Mathlib
/-! # Actual AdS₃ graph-displacement weighted Poisson solution and flux
The quadratic transverse-graph area is T/2 ∫ z⁻³ |∇y|², rather
than the internal-circle scalar or a line displacement. Its equation
in z>0 is y_zz−3y_z/z+y_xx+y_yy=0. The real kernel z⁴/(z²+x²+y²)^3
solves this equation on the actual punctured domain; all partials and
separated boundary normal flux are proved as true derivatives.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceDisplacementKernel
def S(z x y:ℝ):ℝ:=z^2+x^2+y^2
theorem pos {z:ℝ}(H:0 < z)(x y:ℝ):0 < S z x y:=by unfold S;positivity
def K(z x y:ℝ):ℝ:=z^4/(S z x y)^3
def kz(z x y:ℝ):ℝ:=4*z^3/(S z x y)^3-6*z^5/(S z x y)^4
def kx(z x y:ℝ):ℝ:= -6*x*z^4/(S z x y)^4
def ky(z x y:ℝ):ℝ:= -6*y*z^4/(S z x y)^4
def kzz(z x y:ℝ):ℝ:=12*z^2/(S z x y)^3-54*z^4/(S z x y)^4+48*z^6/(S z x y)^5
def kxx(z x y:ℝ):ℝ:= -6*z^4/(S z x y)^4+48*x^2*z^4/(S z x y)^5
def kyy(z x y:ℝ):ℝ:= -6*z^4/(S z x y)^4+48*y^2*z^4/(S z x y)^5
theorem Sz(z x y:ℝ):HasDerivAt (fun u ↦S u x y) (2*z) z:=by
  unfold S;convert (((hasDerivAt_id z).pow 2).add_const (x^2)).add_const (y^2) using 1 <;>simp [id_eq] <;>ring
theorem Sx(z x y:ℝ):HasDerivAt (fun u ↦S z u y) (2*x) x:=by
  unfold S;convert (((hasDerivAt_id x).pow 2).const_add (z^2)).add_const (y^2) using 1 <;>simp [id_eq] <;>ring
theorem Sy(z x y:ℝ):HasDerivAt (S z x) (2*y) y:=by
  unfold S;convert ((hasDerivAt_id y).pow 2).const_add (z^2+x^2) using 1 <;>simp [id_eq] <;>ring
theorem inv3 {f:ℝ→ℝ}{x d:ℝ}(D:HasDerivAt f d x)(P:f x≠0):
    HasDerivAt (fun t ↦1/(f t)^3) (-3*d/(f x)^4) x:=by
  convert (hasDerivAt_const x (1:ℝ)).fun_div (D.pow 3) (pow_ne_zero _ P) using 1
  simp only [Pi.pow_apply];field_simp [P] <;>ring
theorem inv4 {f:ℝ→ℝ}{x d:ℝ}(D:HasDerivAt f d x)(P:f x≠0):
    HasDerivAt (fun t ↦1/(f t)^4) (-4*d/(f x)^5) x:=by
  convert (hasDerivAt_const x (1:ℝ)).fun_div (D.pow 4) (pow_ne_zero _ P) using 1
  simp only [Pi.pow_apply];field_simp [P] <;>ring
theorem dz {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (fun t ↦K t x y) (kz z x y) z:=by
  have P:=(pos Z x y).ne'
  unfold K kz
  convert (((hasDerivAt_id z).pow 4).mul (inv3 (Sz z x y) P)) using 1
  · funext t;simp [Pi.mul_apply,Pi.pow_apply,id_eq,div_eq_mul_inv]
  · simp only [id_eq,Pi.pow_apply];field_simp [P] <;>ring
theorem dx {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (fun t ↦K z t y) (kx z x y) x:=by
  have P:=(pos Z x y).ne'
  unfold K kx
  convert (inv3 (Sx z x y) P).const_mul (z^4) using 1
  · funext t;simp [div_eq_mul_inv]
  · ring
theorem dy {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (K z x) (ky z x y) y:=by
  have P:=(pos Z x y).ne'
  unfold K ky
  convert (inv3 (Sy z x y) P).const_mul (z^4) using 1
  · funext t;simp [div_eq_mul_inv]
  · ring
theorem dz2 {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (fun t ↦kz t x y) (kzz z x y) z:=by
  have P:=(pos Z x y).ne'
  have A:=((((hasDerivAt_id z).pow 3).const_mul 4).mul (inv3 (Sz z x y) P))
  have B:=((((hasDerivAt_id z).pow 5).const_mul 6).mul (inv4 (Sz z x y) P))
  unfold kz kzz
  convert A.sub B using 1
  · funext t;simp [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq,div_eq_mul_inv]
  · simp only [id_eq,Pi.pow_apply];field_simp [P] <;>ring
theorem dx2 {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (fun t ↦kx z t y) (kxx z x y) x:=by
  have P:=(pos Z x y).ne'
  unfold kx kxx
  convert ((((hasDerivAt_id x).const_mul (-6*z^4)).mul (inv4 (Sx z x y) P))) using 1
  · funext t;simp only [Pi.mul_apply,id_eq,div_eq_mul_inv,mul_one];ring
  · simp only [id_eq];field_simp [P] <;>ring
theorem dy2 {z:ℝ}(Z:0 < z)(x y:ℝ):HasDerivAt (ky z x) (kyy z x y) y:=by
  have P:=(pos Z x y).ne'
  unfold ky kyy
  convert ((((hasDerivAt_id y).const_mul (-6*z^4)).mul (inv4 (Sy z x y) P))) using 1
  · funext t;simp only [Pi.mul_apply,id_eq,div_eq_mul_inv,mul_one];ring
  · simp only [id_eq];field_simp [P] <;>ring
theorem actual_zz {z:ℝ}(Z:0 < z)(x y:ℝ):
    deriv (fun t ↦deriv (fun u ↦K u x y) t) z=kzz z x y:=by
  apply HasDerivAt.deriv
  apply (dz2 Z x y).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Z] with t T
  exact (dz T x y).deriv
theorem actual_xx {z:ℝ}(Z:0 < z)(x y:ℝ):
    deriv (fun t ↦deriv (fun u ↦K z u y) t) x=kxx z x y:=by
  have E:(fun t ↦deriv (fun u ↦K z u y) t)=fun t ↦kx z t y:=funext fun t ↦(dx Z t y).deriv
  rw [E,(dx2 Z x y).deriv]
theorem actual_yy {z:ℝ}(Z:0 < z)(x y:ℝ):
    deriv (fun t ↦deriv (K z x) t) y=kyy z x y:=by
  have E:(fun t ↦deriv (K z x) t)=ky z x:=funext fun t ↦(dy Z x t).deriv
  rw [E,(dy2 Z x y).deriv]
theorem exact_PDE {z:ℝ}(Z:0 < z)(x y:ℝ):
    deriv (fun t ↦deriv (fun u ↦K u x y) t) z-
      3/z*deriv (fun u ↦K u x y) z+
      deriv (fun t ↦deriv (fun u ↦K z u y) t) x+
      deriv (fun t ↦deriv (K z x) t) y=0:=by
  rw [actual_zz Z,actual_xx Z,actual_yy Z,(dz Z x y).deriv]
  unfold kzz kz kxx kyy
  field_simp [Z.ne',(pos Z x y).ne']
  unfold S
  ring
def flux(z x y:ℝ):ℝ:=1/z^3*deriv (fun u ↦K u x y) z
theorem flux_exact {z:ℝ}(Z:0 < z)(x y:ℝ):
    flux z x y=4/(S z x y)^3-6*z^2/(S z x y)^4:=by
  unfold flux
  rw [(dz Z x y).deriv];unfold kz
  field_simp [Z.ne',(pos Z x y).ne'] <;>ring
theorem separated_flux {x y:ℝ}(R:0 < x^2+y^2):
    Tendsto (fun z ↦flux z x y) (𝓝[>] 0) (𝓝 (4/(x^2+y^2)^3)):=by
  have C:ContinuousAt (fun z:ℝ ↦4/(S z x y)^3-6*z^2/(S z x y)^4) 0:=by
    unfold S;fun_prop (disch:=norm_num;positivity)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num [S] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  exact (flux_exact Z x y).symm
#print axioms exact_PDE
#print axioms separated_flux
end AdS5CFT4.Localization.SurfaceDisplacementKernel
