import AdS5CFT4.Perturbative.BFKLComplexEdgeCore
import AdS5CFT4.Perturbative.BFKLComplexEdgePeriod

/-! True full complex intercept resolvent in a fixed nonzero right-half
plane ray. The real spectral tail uses the actual measured deficit
bound, not the parabolic approximation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Complex Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def complexNearRes(A:ℝ→ℝ)(z:ℂ)(R ν:ℝ):ℂ:=if |ν|≤1 then complexResMode A z R ν else 0
def complexFarRes(A:ℝ→ℝ)(z:ℂ)(R ν:ℝ):ℂ:=if 1 < |ν| then complexResMode A z R ν else 0

theorem complex_res_mode_L1{A:ℝ→ℝ}(M:Measurable A)(I0:Integrable A){z:ℂ}
    (Z:z≠0)(H:0≤z.re)(R:ℝ):Integrable (complexResMode A z R):=by
  apply (I0.norm.const_mul (complexCap z)).mono'
  · exact (complex_res_mode_meas M z R).aestronglyMeasurable
  · apply ae_of_all
    intro ν
    unfold complexResMode
    rw [norm_mul,Complex.norm_real]
    have T:=complex_ray_inv_bound Z H (show 0≤R^2*spectralDeficit ν by positivity [deficit_nonneg ν])
    have B:(complexCap z)/(1+R^2*spectralDeficit ν)≤complexCap z:=
      div_le_self (complexCap_pos Z).le (by linarith [mul_nonneg (sq_nonneg R) (deficit_nonneg ν)])
    exact (mul_le_mul_of_nonneg_left (T.trans B) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem complex_near_L1{A:ℝ→ℝ}(M:Measurable A)(I0:Integrable A){z:ℂ}
    (Z:z≠0)(H:0≤z.re)(R:ℝ):Integrable (complexNearRes A z R):=by
  let S:Set ℝ:={ν| |ν|≤1}
  have MS:MeasurableSet S:=measurableSet_le continuous_abs.measurable measurable_const
  have E:complexNearRes A z R=S.indicator (complexResMode A z R):=by funext ν;rfl
  rw [E]
  exact (complex_res_mode_L1 M I0 Z H R).indicator MS

theorem complex_far_L1{A:ℝ→ℝ}(M:Measurable A)(I0:Integrable A){z:ℂ}
    (Z:z≠0)(H:0≤z.re)(R:ℝ):Integrable (complexFarRes A z R):=by
  let S:Set ℝ:={ν|1 < |ν|}
  have MS:MeasurableSet S:=measurableSet_lt measurable_const continuous_abs.measurable
  have E:complexFarRes A z R=S.indicator (complexResMode A z R):=by funext ν;rfl
  rw [E]
  exact (complex_res_mode_L1 M I0 Z H R).indicator MS

theorem actual_complex_near_scale(A:ℝ→ℝ)(z:ℂ){R:ℝ}(P:0<R):
    (∫x:ℝ,complexResCore A z R x)=(R:ℂ)*(∫ν:ℝ,complexNearRes A z R ν):=by
  have E:complexResCore A z R=(fun x=>complexNearRes A z R (R⁻¹*x)):=by
    funext x
    unfold complexResCore complexNearRes
    rw [show R⁻¹*x=x/R by ring]
  rw [E,Measure.integral_comp_mul_left (complexNearRes A z R) R⁻¹,inv_inv,abs_of_pos P]
  rfl

theorem complex_far_bound{A:ℝ→ℝ}(I0:Integrable A){z:ℂ}(H:0≤z.re){R:ℝ}(P:0<R):
    ‖∫ν:ℝ,complexFarRes A z R ν‖≤R⁻¹^2*(∫ν:ℝ,|A ν|):=by
  have EI:Integrable (fun ν:ℝ=>R⁻¹^2*|A ν|):=by simpa only [Real.norm_eq_abs] using I0.norm.const_mul (R⁻¹^2)
  have E:∀ᵐ ν:ℝ ∂volume,‖complexFarRes A z R ν‖≤R⁻¹^2*|A ν|:=by
    apply ae_of_all
    intro ν
    unfold complexFarRes
    split_ifs with W
    · have D:=mul_le_mul_of_nonneg_left (deficit_outer _ W.le) (sq_nonneg R)
      have J:0≤R^2*spectralDeficit ν:=by positivity [deficit_nonneg ν]
      have B: R^2≤‖z+((R^2*spectralDeficit ν:ℝ):ℂ)‖:=by
        exact (by linarith [sq_nonneg R]:R^2≤R^2*spectralDeficit ν).trans (positive_ray_norm H J).2
      have T:0<‖z+((R^2*spectralDeficit ν:ℝ):ℂ)‖:=(sq_pos_of_pos P).trans_le B
      unfold complexResMode
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_inv]
      exact (mul_le_mul_of_nonneg_left ((inv_le_inv₀ T (sq_pos_of_pos P)).mpr (by exact B)) (abs_nonneg _)).trans_eq (by rw [inv_pow];ring)
    · rw [norm_zero];positivity
  exact (norm_integral_le_of_norm_le EI E).trans_eq (by rw [integral_const_mul])

theorem actual_complex_far_vanish{A:ℝ→ℝ}(I0:Integrable A){z:ℂ}(H:0≤z.re):
    Tendsto (fun R:ℝ=>(R:ℂ)*(∫ν:ℝ,complexFarRes A z R ν)) atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ (show Tendsto (fun R:ℝ=>R⁻¹*(∫ν:ℝ,|A ν|)) atTop (𝓝 0) by
    simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const (∫ν:ℝ,|A ν|))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P]
  exact (mul_le_mul_of_nonneg_left (complex_far_bound I0 H P) P.le).trans_eq (by field_simp [P.ne'])

theorem actual_complex_full_integral{A:ℝ→ℝ}(M:Measurable A)(I0:Integrable A)(HA:ContinuousAt A 0)
    {z:ℂ}(Z:z≠0)(H:0≤z.re){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun R:ℝ=>(R:ℂ)*(∫ν:ℝ,complexResMode A z R ν)) atTop
      (𝓝 ((A 0:ℂ)*(∫x:ℝ,quadraticComplex z diffusionConstant x))):=by
  have A1:=complex_res_core_integral M HA Z H C0 B
  have B1:=actual_complex_far_vanish I0 H
  have T:=A1.add B1
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  rw [actual_complex_near_scale A z P,←mul_add,←integral_add
    (complex_near_L1 M I0 Z H R) (complex_far_L1 M I0 Z H R)]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ν
  change complexNearRes A z R ν+complexFarRes A z R ν=complexResMode A z R ν
  unfold complexNearRes complexFarRes
  by_cases W:|ν|≤1
  · rw [if_pos W,if_neg (not_lt_of_ge W),add_zero]
  · rw [if_neg W,if_pos (lt_of_not_ge W),zero_add]

def complexPhysicalResolvent(A:ℝ→ℝ)(ζ:ℂ):ℂ:=
  (∫ν:ℝ,(A ν:ℂ)*(ζ+(spectralDeficit ν:ℂ))⁻¹)/(2*Real.pi)

theorem actual_complex_res_scale(A:ℝ→ℝ){z:ℂ}(Z:z≠0)(H:0≤z.re){R:ℝ}(P:0<R):
    (R:ℂ)⁻¹*complexPhysicalResolvent A (z/(R:ℂ)^2)=
      ((R:ℂ)*(∫ν:ℝ,complexResMode A z R ν))/(2*Real.pi):=by
  have R0:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr P.ne'
  have E (ν:ℝ): (R:ℂ)⁻¹*((A ν:ℂ)*(z/(R:ℂ)^2+(spectralDeficit ν:ℂ))⁻¹)=
      (R:ℂ)*complexResMode A z R ν:=by
    have K:0≤R^2*spectralDeficit ν:=by positivity [deficit_nonneg ν]
    have N:=complex_ray_nonzero Z H K
    have D: z+(R:ℂ)^2*(spectralDeficit ν:ℂ)≠0:=by exact_mod_cast N
    have M:z/(R:ℂ)^2+(spectralDeficit ν:ℂ)=(z+(R:ℂ)^2*(spectralDeficit ν:ℂ))/(R:ℂ)^2:=by field_simp [R0] <;>ring
    rw [M,inv_div]
    unfold complexResMode
    push_cast
    field_simp [R0,D] <;>ring
  unfold complexPhysicalResolvent
  rw [←mul_div_assoc,←integral_const_mul]
  simp_rw [E,integral_const_mul]

theorem actual_BFKL_complex_edge{A:ℝ→ℝ}(M:Measurable A)(I0:Integrable A)(HA:ContinuousAt A 0)
    {p:ℂ}(P:0<p.im)(H:0≤(-p^2).re){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun R:ℝ=>(R:ℂ)⁻¹*complexPhysicalResolvent A ((-p^2)/(R:ℂ)^2)) atTop
      (𝓝 ((A 0:ℂ)*I/(2*(√diffusionConstant:ℂ)*p))):=by
  have P0:p≠0:=by intro F;rw [F,Complex.zero_im] at P;linarith
  have Z:(-p^2:ℂ)≠0:=neg_ne_zero.mpr (pow_ne_zero _ P0)
  have T:=(actual_complex_full_integral M I0 HA Z H C0 B).div_const (2*Real.pi:ℂ)
  rw [actual_complex_quadratic_period P H diff_constant_pos] at T
  have E:(A 0:ℂ)*((Real.pi:ℂ)*I/((√diffusionConstant:ℂ)*p))/(2*Real.pi)=
      (A 0:ℂ)*I/(2*(√diffusionConstant:ℂ)*p):=by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R R0
  exact (actual_complex_res_scale A Z H R0).symm

#print axioms actual_BFKL_complex_edge
end AdS5CFT4.Perturbative.Regge
