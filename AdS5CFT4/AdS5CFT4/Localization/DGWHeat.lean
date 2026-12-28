import AdS5CFT4.Localization.DGWRows
/-! # Genuine Gaussian Fourier transform of the signed heat kernel
Absolute Fubini first uses the elementary positive t exp(−qt) majorant;
the transform is then exactly the real Gaussian characteristic function. -/
open Real MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWHeat
open DGWLattice DGWRows IIBR4Lattice
open IIBR4Fourier (osc twist)
abbrev unit := IIBR4Constant.unit

theorem w_i {y : ℝ} (hy : 0<y) : Integrable (w y y) :=
  ((integrable_weight hy).const_mul (scale y)).mono' (by apply Measurable.aestronglyMeasurable;unfold w;fun_prop)
    (Eventually.of_forall (fun t ↦by rw [Real.norm_eq_abs];exact weight_bound hy (abs_of_pos hy).ge t))

theorem unfold_one {y : ℝ} (hy : 0<y) : (∫x,osc x*line y 1 x ∂unit)=∫ x : ℝ,osc x*w y y x := by
  let f := fun x : ℝ ↦osc x*w y y x
  have I : Integrable f := twist (w_i hy) measurable_id
  have T (n : ℤ) : Integrable (fun t : ℝ ↦f (t+n)) unit := (I.comp_add_right (n:ℝ)).integrableOn
  have V := I.norm.hasSum_intervalIntegral_comp_add_int.summable
  have K := I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at V K
  have L (x : ℝ) : osc x*line y 1 x=∑' d : ℤ,f (x+d) := by
    have D (n : ℤ) : f (x+n)=osc x*w y y (x+n) := by unfold f osc;rw [show 2*π*(x+n)=2*π*x+(n:ℝ)*(2*π) by ring,Real.cos_add_int_mul_two_pi]
    simp_rw [D];rw [tsum_mul_left];simp [line,periodize]
  simp_rw [L];rw [←integral_tsum_of_summable_integral_norm T V,K.tsum_eq]

def mix (y x t : ℝ) := B₂ t*exp (-(π/y*(x^2+y^2))*t)
theorem positive (y : ℝ) (hy : 0<y) (x : ℝ) : 0<π/y*(x^2+y^2) := by positivity
theorem norm_bound {y : ℝ} (hy : 0<y) (x : ℝ) : (∫ t in Ioi (0:ℝ),‖mix y x t‖)≤scale y*weight y x := by
  let q := x^2+y^2
  have Q : 0<q := by dsimp [q];positivity
  have U : 0<π/y*q := positive y hy x
  have S : y≤sqrt q := (le_sqrt hy.le Q.le).2 (by dsimp [q];linarith [sq_nonneg x])
  calc
    _ ≤ ∫ t in Ioi (0:ℝ),48*(t*exp (-(π/y*q)*t)) := by
      apply integral_mono_ae (meas_i U).norm ((gamma_i U).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (kernel_bound ht.out.le) (exp_pos _).le).trans_eq (by ring)
    _ = (scale y*(y/sqrt q))*weight y x := by
      rw [integral_const_mul,igamma U];unfold scale weight;change _=(_*(y/sqrt q))*(1/(q*sqrt q))
      field_simp [pi_ne_zero,hy.ne',Q.ne',(sqrt_pos.2 Q).ne'];rw [sq_sqrt Q.le] <;>ring
    _ ≤ (scale y*1)*weight y x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one (sqrt_pos.2 Q)).2 S) (by unfold scale;positivity)) (IIBR4Constant.wpos _ _)
    _ = _ := by rw [mul_one]

theorem mix_i {y : ℝ} (hy : 0<y) : Integrable (Function.uncurry (mix y)) (volume.prod (volume.restrict (Ioi 0))) := by
  have M : Measurable (Function.uncurry (mix y)) := by unfold Function.uncurry mix;fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun x ↦meas_i (positive y hy x)),?_⟩
  apply ((integrable_weight hy).const_mul (scale y)).mono' M.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ ↦norm_nonneg _))];exact norm_bound hy x

def schwinger (Y : ℝ) := ∫ t in Ioi (0:ℝ), B₂ t/sqrt t*exp (-Y*(t+1/t))
theorem transformed {y : ℝ} (hy : 0<y) : (∫x : ℝ,osc x*w y y x)=sqrt y*schwinger (π*y) := by
  let F (x t : ℝ) := osc x*mix y x t
  have I : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    exact (mix_i hy).bdd_mul (c:=1) (f:=fun v : ℝ×ℝ ↦osc v.1) (by unfold osc;fun_prop)
      (Eventually.of_forall (fun v ↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have V (x : ℝ) : w y y x=∫t in Ioi (0:ℝ),mix y x t := by rw [w,cell,if_neg (positive y hy x).ne'];rfl
  simp_rw [V,←integral_const_mul];rw [integral_integral_swap I,schwinger,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;have T := ht.out
  let u := π*t/y
  have U : 0<u := by dsimp [u];positivity
  have H (x : ℝ) : osc x*mix y x t=(B₂ t*exp (-π*y*t))*(cos (2*π*x)*exp (-u*x^2)) := by
    unfold osc mix;rw [show -(π/y*(x^2+y^2))*t= -π*y*t+ -u*x^2 by dsimp [u];field_simp [hy.ne'] <;>ring,exp_add];ring
  change (∫ x : ℝ,osc x*mix y x t)=_;simp_rw [H];rw [integral_const_mul,IIBR4Heat.heat_transform U,show π/u=y/t by dsimp [u];field_simp [pi_ne_zero,hy.ne',T.ne'],sqrt_div hy.le,
    show -(2*π)^2/(4*u)=-(π*y/t) by dsimp [u];field_simp [pi_ne_zero,T.ne',hy.ne'] <;>ring,
    show -(π*y)*(t+1/t)= -π*y*t + -(π*y/t) by ring,exp_add];ring

#print axioms transformed
end AdS5CFT4.Localization.DGWHeat
