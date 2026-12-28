import AdS5CFT4.Perturbative.CoulombMassiveMoments

/-! # Uniform subthreshold domain of the actual massive W integral

Use M=m²>0 and rho=max(|s|,|t|)/(4M)<1. The original
Symanzik denominator is strictly positive throughout the physical
parameter cube, with a uniform positive margin. Unlike the massless
on-shell box it is genuinely finite before the low-energy expansion.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set MeasureTheory Filter
open scoped Topology

def boxRegion : Set Cube := Icc (0:ℝ) 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem region_ae : ∀ᵐ z ∂cubeMeasure, z∈boxRegion := by
  unfold boxRegion
  apply (Measure.ae_prod_mem_iff_ae_ae_mem
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have E : ∀ᵐ z ∂ν.prod ν,z∈Icc (0:ℝ) 1 ×ˢ Icc 0 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩
  filter_upwards [E] with z hz
  exact ⟨Ioo_subset_Icc_self hr,hz⟩

def delta (s t : ℝ) (z : Cube) := s*U z+t*V z
def rho (M s t : ℝ) := max |s| |t|/(4*M)
def den (M s t : ℝ) (z : Cube) := M-delta s t z
def boxDensity (M s t : ℝ) (z : Cube) := weight z/(den M s t z)^2
def boxIntegral (M s t : ℝ) := ∫ z,boxDensity M s t z ∂cubeMeasure

theorem weight_nonneg {z : Cube} (hz : z∈boxRegion) : 0≤weight z :=
  mul_nonneg hz.1.1 (sub_nonneg.mpr hz.1.2)

theorem UV_bounds {z : Cube} (hz : z∈boxRegion) :
    0≤U z ∧ 0≤V z ∧ U z+V z≤1/4 := by
  have r0 := hz.1.1
  have r1 := hz.1.2
  have x0 := hz.2.1.1
  have x1 := hz.2.1.2
  have y0 := hz.2.2.1
  have y1 := hz.2.2.2
  have R : (1-z.1)^2+z.1^2≤1 := by nlinarith [mul_nonneg r0 (sub_nonneg.mpr r1)]
  have X : z.2.1*(1-z.2.1)≤1/4 := by nlinarith [sq_nonneg (z.2.1-1/2)]
  have Y : z.2.2*(1-z.2.2)≤1/4 := by nlinarith [sq_nonneg (z.2.2-1/2)]
  refine ⟨by unfold U;positivity,by unfold V;positivity,?_⟩
  have A : U z≤(1-z.1)^2/4 := by unfold U; nlinarith [mul_le_mul_of_nonneg_left Y (sq_nonneg (1-z.1))]
  have B : V z≤z.1^2/4 := by unfold V; nlinarith [mul_le_mul_of_nonneg_left X (sq_nonneg z.1)]
  linarith

theorem rho_nonneg {M s t : ℝ} (hM : 0<M) : 0≤rho M s t :=
  div_nonneg (le_trans (abs_nonneg s) (le_max_left _ _)) (by positivity)

theorem delta_bound {M s t : ℝ} (hM : 0<M) {z : Cube} (hz : z∈boxRegion) :
    |delta s t z/M|≤rho M s t := by
  obtain ⟨u,v,H⟩:=UV_bounds hz
  have T : 0≤max |s| |t|:=le_trans (abs_nonneg s) (le_max_left _ _)
  rw [abs_div,abs_of_pos hM,rho]
  have R : |delta s t z|≤max |s| |t|/4 := by
    unfold delta
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg v]
    calc
      _ ≤ max |s| |t| *U z+max |s| |t| *V z :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) u)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) v)
      _ = max |s| |t| *(U z+V z) := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left H T]
  exact (div_le_div_of_nonneg_right R hM.le).trans_eq (by ring)

theorem den_lower {M s t : ℝ} (hM : 0<M) {z : Cube} (hz : z∈boxRegion) :
    M*(1-rho M s t)≤den M s t z := by
  have T := le_trans (le_abs_self (delta s t z/M)) (delta_bound (s:=s) (t:=t) hM hz)
  have H := (div_le_iff₀ hM).mp T
  unfold den
  linarith

theorem den_pos {M s t : ℝ} (hM : 0<M) (hρ : rho M s t<1) {z : Cube} (hz : z∈boxRegion) :
    0<den M s t z :=
  (mul_pos hM (sub_pos.mpr hρ)).trans_le (den_lower hM hz)

theorem weight_mass : (∫ z,weight z ∂cubeMeasure)=1/6 := by
  simpa [Nat.factorial] using cube_moment 0 0

theorem weight_L1 : Integrable weight cubeMeasure := by
  apply Integrable.of_integral_ne_zero
  rw [weight_mass]
  norm_num

theorem box_L1 {M s t : ℝ} (hM : 0<M) (hρ : rho M s t<1) :
    Integrable (boxDensity M s t) cubeMeasure := by
  have D : 0<M*(1-rho M s t) := mul_pos hM (sub_pos.mpr hρ)
  apply (weight_L1.const_mul (1/(M*(1-rho M s t))^2)).mono'
  · have H : Measurable (boxDensity M s t) := by
      unfold boxDensity den delta weight U V
      fun_prop
    exact H.aestronglyMeasurable
  · filter_upwards [region_ae] with z hz
    have P : 0<den M s t z := den_pos hM hρ hz
    have W := weight_nonneg hz
    rw [Real.norm_eq_abs,boxDensity,abs_of_nonneg (by positivity)]
    have H := den_lower (s:=s) (t:=t) hM hz
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_left W (sq_pos_of_pos D)
    nlinarith only [sq_nonneg (den M s t z-M*(1-rho M s t)),mul_nonneg D.le (sub_nonneg.mpr H)]

#print axioms den_pos
#print axioms box_L1
end AdS5CFT4.Perturbative.CoulombMassive
