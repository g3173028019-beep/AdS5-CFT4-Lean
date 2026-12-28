import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! # Distinct latitude planar contour as a genuinely convergent Bessel sum

GPR arXiv:0905.0665 Eqs.(8.77),(8.79): after scaling the two planar
resolvent circles, their ratio gives a number |r|<1. Opposite
orientations can use negative r. We prove the mathematical contour
identity with the original two exponentials, by absolute integration.
Identification of the matrix-chain planar resolvent with this
specific contour formula is not assumed as a proved theorem here.
-/
noncomputable section
open MeasureTheory Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.LatitudeCylinder
open SchurGas Annular
def weight(u:ℝ)(x:ℝ):ℂ:=Complex.exp ((u:ℂ)*wave x)
@[fun_prop] theorem weight_cont(u:ℝ):Continuous (weight u):=by unfold weight;fun_prop
theorem weight_norm{u:ℝ}(U:0≤u)(x:ℝ):‖weight u x‖≤Real.exp (2*u):=by
  unfold weight
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc _≤‖(u:ℂ)*wave x‖:=Complex.re_le_norm _
    _=u*‖wave x‖:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg U]
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (wave_norm x) U]
def prodCircle:Measure (ℝ×ℝ):=circle.prod circle
instance prodCircleFinite:IsFiniteMeasure prodCircle:=by unfold prodCircle;infer_instance
def z(r:ℝ)(p:ℝ×ℝ):ℂ:=(r:ℂ)*char (-1) p.1*char (-1) p.2
theorem z_norm(r:ℝ)(p:ℝ×ℝ):‖z r p‖=|r|:=by
  unfold z;rw [norm_mul,norm_mul,char_norm,char_norm,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
def contourKernel(r:ℝ)(p:ℝ×ℝ):ℂ:=z r p/(1-z r p)^2
def cylinderContour(r u v:ℝ):ℂ:=∫p,weight u p.1*weight v p.2*contourKernel r p ∂prodCircle
def contourTerm(r u v:ℝ)(d:ℕ)(p:ℝ×ℝ):ℂ:=weight u p.1*weight v p.2*((d:ℂ)*z r p^d)
theorem contour_term_norm{r u v:ℝ}(U:0≤u)(V:0≤v)(d:ℕ)(p:ℝ×ℝ):
    ‖contourTerm r u v d p‖≤Real.exp (2*u)*Real.exp (2*v)*((d:ℝ)*|r|^d):=by
  unfold contourTerm
  rw [norm_mul,norm_mul,norm_mul,norm_natCast,norm_pow,z_norm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (weight_norm U _) (weight_norm V _) (norm_nonneg _) (Real.exp_nonneg _)) (by positivity)
@[fun_prop] theorem contour_term_cont(r u v:ℝ)(d:ℕ):Continuous (contourTerm r u v d):=by
  unfold contourTerm z;fun_prop
theorem contour_term_i{r u v:ℝ}(U:0≤u)(V:0≤v)(d:ℕ):Integrable (contourTerm r u v d) prodCircle:=by
  exact Integrable.mono' (integrable_const _) (contour_term_cont r u v d).aestronglyMeasurable
    (Eventually.of_forall (contour_term_norm U V d))
theorem prod_circle_mass:prodCircle Set.univ=1:=by
  unfold prodCircle
  rw [←Set.univ_prod_univ,Measure.prod_prod,circle_mass,mul_one]
theorem contour_norm_sum{r u v:ℝ}(R:|r|<1)(U:0≤u)(V:0≤v):
    Summable (fun d:ℕ↦∫p,‖contourTerm r u v d p‖ ∂prodCircle):=by
  apply ((hasSum_coe_mul_geometric_of_norm_lt_one (r:=|r|) (by rwa [Real.norm_of_nonneg (abs_nonneg _)] )).summable.mul_left (Real.exp (2*u)*Real.exp (2*v))).of_nonneg_of_le
    (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro d
  calc _≤∫(_p:ℝ×ℝ),Real.exp (2*u)*Real.exp (2*v)*((d:ℝ)*|r|^d) ∂prodCircle:=
      integral_mono (contour_term_i (r:=r) U V d).norm (integrable_const _) (contour_term_norm U V d)
    _=_:=by simp [measureReal_def,prod_circle_mass]
theorem contour_point{r:ℝ}(R:|r|<1)(u v:ℝ)(p:ℝ×ℝ):
    (∑'d:ℕ,contourTerm r u v d p)=weight u p.1*weight v p.2*contourKernel r p:=by
  unfold contourTerm contourKernel
  rw [tsum_mul_left,tsum_coe_mul_geometric_of_norm_lt_one (by rwa [z_norm])]
theorem char_power(d:ℕ)(x:ℝ):char (-1) x^d=char (-(d:ℤ)) x:=by
  induction d with
  | zero=>simp [char_zero]
  | succ d ih=>rw [pow_succ,ih,←char_add];congr 1;push_cast;ring
theorem contour_integral_term{r u v:ℝ}(U:0≤u)(V:0≤v)(d:ℕ):
    (∫p,contourTerm r u v d p ∂prodCircle)=((d:ℝ)*r^d*besselI u d*besselI v d:ℝ):=by
  have E(p:ℝ×ℝ):contourTerm r u v d p=((d:ℂ)*(r:ℂ)^d)*
    ((weight u p.1*char (-(d:ℤ)) p.1)*(weight v p.2*char (-(d:ℤ)) p.2)):=by
    unfold contourTerm z
    rw [mul_pow,mul_pow,char_power,char_power]
    ring
  simp_rw [E]
  rw [integral_const_mul]
  unfold prodCircle
  rw [integral_prod_mul (fun x↦weight u x*char (-(d:ℤ)) x) (fun x↦weight v x*char (-(d:ℤ)) x)]
  unfold weight
  rw [actual_fourier U d,actual_fourier V d]
  push_cast;ring
def cylinderSeries(r u v:ℝ):ℝ:=∑'d:ℕ,(d:ℝ)*r^d*besselI u d*besselI v d
theorem exact_contour_bessel{r u v:ℝ}(R:|r|<1)(U:0≤u)(V:0≤v):
    cylinderContour r u v=(cylinderSeries r u v:ℂ):=by
  unfold cylinderContour cylinderSeries
  simp_rw [←contour_point R u v]
  rw [←integral_tsum_of_summable_integral_norm (contour_term_i U V) (contour_norm_sum R U V)]
  simp_rw [contour_integral_term U V]
  rw [Complex.ofReal_tsum]
#print axioms contour_norm_sum
#print axioms exact_contour_bessel
end AdS5CFT4.Localization.LatitudeCylinder
