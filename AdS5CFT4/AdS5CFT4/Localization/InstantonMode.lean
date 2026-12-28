import AdS5CFT4.Localization.InstantonResidue
/-! # Absolute one-instanton response as a measured rank-two integral
Y=π Im τ, b=(x₀−x₁)²/16. The two Y derivatives are taken after the
original finite-dimensional eigenvalue integral, with a local integrable
bound. Both the exponential and Fourier angular factors matter: without
∂θ² the radial operator would contain a spurious 4F. -/
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonMode
open InstantonResidue

def f (y z : ℝ) := y/(y+z)
def f1 (y z : ℝ) := z/(y+z)^2
def f2 (y z : ℝ) := -2*z/(y+z)^3

def H (y : ℝ) := -4+avg (fun x ↦f y (b x))
def H1 (y : ℝ) := avg (fun x ↦f1 y (b x))
def H2 (y : ℝ) := avg (fun x ↦f2 y (b x))
def A (y : ℝ) := y^2/4*(H2 y-4*H1 y)

theorem d0 {y z : ℝ} (hy : 0<y) (hz : 0≤z) : HasDerivAt (fun t ↦f t z) (f1 y z) y := by
  have n : y+z≠0 := by positivity
  apply ((hasDerivAt_id' y).div ((hasDerivAt_id' y).add_const z) n).congr_deriv
  unfold f1;ring

theorem d1 {y z : ℝ} (hy : 0<y) (hz : 0≤z) : HasDerivAt (fun t ↦f1 t z) (f2 y z) y := by
  have n : y+z≠0 := by positivity
  apply ((hasDerivAt_const y z).div (((hasDerivAt_id' y).add_const z).pow 2) (pow_ne_zero 2 n)).congr_deriv
  simp only [Pi.pow_apply] ;unfold f2;field_simp [n];ring

theorem bound {y z l : ℝ} (hl : 0<l) (hy : l≤y) (hz : 0≤z) :
    |f y z|≤1 ∧ |f1 y z|≤ z/l^2 ∧ |f2 y z|≤ 2*z/l^3 := by
  have yp : 0<y := hl.trans_le hy
  have a : l≤y+z := by linarith
  unfold f f1 f2;rw [abs_of_nonneg (by positivity : 0≤y/(y+z)),abs_of_nonneg (by positivity : 0≤z/(y+z)^2),
    abs_of_nonpos (by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity) : -2*z/(y+z)^3≤0)]
  refine ⟨(div_le_one (by positivity)).2 (by linarith),?_,?_⟩
  · gcongr
  · rw [←neg_div];simp only [neg_mul,neg_neg];gcongr

theorem intB : Integrable b (weylMeasure 2) := by simpa using int_bpow 1

instance rank_two_finite : IsFiniteMeasure (weylMeasure 2) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).1 (by simpa using int_bpow 0)

private theorem mf (y : ℝ) : Measurable (fun x ↦f y (b x)) := measurable_const.div (measurable_const.add b_meas)
private theorem mf1 (y : ℝ) : Measurable (fun x ↦f1 y (b x)) := b_meas.div ((measurable_const.add b_meas).pow_const 2)
private theorem mf2 (y : ℝ) : Measurable (fun x ↦f2 y (b x)) := (b_meas.const_mul _).div ((measurable_const.add b_meas).pow_const 3)

theorem i0 {y : ℝ} (h : 0<y) : Integrable (fun x ↦ f y (b x)) (weylMeasure 2) := by
  apply (integrable_const (μ:=weylMeasure 2) (1:ℝ)).mono' (mf y).aestronglyMeasurable
  exact Eventually.of_forall (fun x ↦ (bound h le_rfl (b_nn x)).1)
theorem i1 {y : ℝ} (h : 0<y) : Integrable (fun x ↦ f1 y (b x)) (weylMeasure 2) := by
  apply (intB.div_const (y^2)).mono' (mf1 y).aestronglyMeasurable
  exact Eventually.of_forall (fun x ↦ (bound h le_rfl (b_nn x)).2.1)
theorem i2 {y : ℝ} (h : 0<y) : Integrable (fun x ↦ f2 y (b x)) (weylMeasure 2) := by
  apply ((intB.const_mul 2).div_const (y^3)).mono' (mf2 y).aestronglyMeasurable
  exact Eventually.of_forall (fun x ↦ (bound h le_rfl (b_nn x)).2.2)

theorem H_d {y : ℝ} (h : 0<y) : HasDerivAt H (H1 y) y := by
  have p : 0<y/2 := by positivity
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x ↦f t (b x)) (F':=fun t x ↦f1 t (b x)) (Ici_mem_nhds (show y/2<y by linarith))
    (Eventually.of_forall (fun t ↦ (mf t).aestronglyMeasurable))
    (i0 h) (i1 h).aestronglyMeasurable (Eventually.of_forall (fun x t (ht : t∈Ici (y/2)) ↦
      (bound p ht (b_nn x)).2.1)) (intB.div_const ((y/2)^2))
    (Eventually.of_forall (fun x t (ht : t∈Ici (y/2)) ↦d0 (p.trans_le ht) (b_nn x)))).2
  exact (D.div_const _).const_add (-4)

theorem H1_d {y : ℝ} (h : 0<y) : HasDerivAt H1 (H2 y) y := by
  have p : 0<y/2 := by positivity
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x ↦f1 t (b x)) (F':=fun t x ↦f2 t (b x)) (Ici_mem_nhds (show y/2<y by linarith))
    (Eventually.of_forall (fun t ↦ (mf1 t).aestronglyMeasurable))
    (i1 h) (i2 h).aestronglyMeasurable (Eventually.of_forall (fun x t (ht : t∈Ici (y/2)) ↦
      (bound p ht (b_nn x)).2.2)) ((intB.const_mul 2).div_const ((y/2)^3))
    (Eventually.of_forall (fun x t (ht : t∈Ici (y/2)) ↦d1 (p.trans_le ht) (b_nn x)))).2
  exact D.div_const _

theorem hessian_average {y : ℝ} (hy : 0<y) : avg (fun x ↦hess ((x 0-x 1)/(2*sqrt y)))=H y := by
  unfold avg H; simp_rw [scaled _ hy];unfold avg
  change (∫ x : cartan 2,(-4:ℝ)+f y (b x) ∂weylMeasure 2)/partition 2=_
  rw [integral_add (integrable_const (-4:ℝ)) (i0 hy),show (∫ _ : cartan 2,(-4:ℝ) ∂weylMeasure 2)=-4*partition 2 by
    rw [←MassLinear.measure_one 2,←integral_const_mul];simp only [mul_one] ]
  field_simp [(partition_pos 2).ne'] <;>ring

/-- The real part of a single chiral Fourier mode: τ₁ controls θ=2πτ₁,
τ₂ controls y=πτ₂. Hence Δτ/4=(y²/4)(∂y²+4∂θ²). -/
def wave (y θ : ℝ) := exp (-2*y)*cos θ*H y

theorem fourier_laplacian {y : ℝ} (h : 0<y) (θ : ℝ) :
    y^2/4*(deriv (deriv (fun t ↦wave t θ)) y+4*deriv (deriv (wave y)) θ)=exp (-2*y)*cos θ*A y := by
  have E (t : ℝ) : HasDerivAt (fun u : ℝ ↦exp (-2*u)) (-2*exp (-2*t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-2:ℝ)).exp) using 1;ring
  have D (t : ℝ) (ht : 0<t) := (((E t).mul_const (cos θ)).fun_mul (H_d ht))
  have eqD : deriv (fun t ↦wave t θ) =ᶠ[𝓝 y] (fun t ↦exp (-2*t)*cos θ*(H1 t-2*H t)) := by
    filter_upwards [lt_mem_nhds h] with t ht;exact (D t ht).deriv.trans (by ring)
  have dt := (((E y).mul_const (cos θ)).fun_mul ((H1_d h).sub ((H_d h).const_mul 2)))
  have c1 (t : ℝ) := (((Real.hasDerivAt_cos t).const_mul (exp (-2*y))).mul_const (H y))
  have c2 := (((Real.hasDerivAt_sin θ).neg.const_mul (exp (-2*y))).mul_const (H y))
  have eqC : deriv (wave y) = fun t ↦(exp (-2*y)*(-sin t))*H y := funext (fun t ↦(c1 t).deriv)
  rw [eqD.deriv_eq,eqC];change y^2/4*(deriv _ y+4*deriv _ θ)=_
  erw [dt.deriv,c2.deriv];simp only [Pi.sub_apply];unfold A;ring
#print axioms hessian_average
#print axioms fourier_laplacian
end AdS5CFT4.Localization.InstantonMode
