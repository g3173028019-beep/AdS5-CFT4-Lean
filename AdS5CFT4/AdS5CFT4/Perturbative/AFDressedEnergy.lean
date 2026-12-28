import AdS5CFT4.Perturbative.AFDressedInnerLimit

/-! Actual first dressing correction of the physical maximal
filling energy from source (4.35),(5.2). The source E/L uses
4 J_1(2gt)/(2gt) = 2 j1Scaled(gt). Physical anomalous
dimension density is 2g² times this E/L, so the first relative
dressing term computed here is the four-loop correction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real MeasureTheory Set Filter BES BES.Cusp
open scoped Topology

def dressedEnergy(g:ℝ):ℝ:=2*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*afDensity g t)
def bareEnergy(g:ℝ):ℝ:=2*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*bareDensity g t)

theorem bare_density_cont(g:ℝ):Continuous (bareDensity g):=by
  unfold bareDensity
  have E:fermi=Octagon.logistic:=funext fermi_to_logistic
  rw [E]
  exact Octagon.logistic_cont.mul (continuous_bessel0.comp (continuous_const.mul continuous_id))

theorem bare_density_L1(g:ℝ):IntegrableOn (bareDensity g) (Ioi (0:ℝ)):=by
  apply fermi_L1.mono' (bare_density_cont g).aestronglyMeasurable
  filter_upwards [] with t
  unfold bareDensity
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold fermi;positivity)]
  exact (mul_le_mul_of_nonneg_left (bessel0_bound _) (by unfold fermi;positivity)).trans_eq (mul_one _)

theorem weighted_energy_L1(g:ℝ){f:ℝ→ℝ}(I:IntegrableOn f (Ioi 0)):
    IntegrableOn (fun t=>j1Scaled (g*t)*f t) (Ioi 0):=by
  apply I.norm.mono' ((continuous_j1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖j1Scaled (g*t)*f t‖≤‖f t‖
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (j1_bound _) (norm_nonneg _)).trans_eq (one_mul _)

theorem energy_difference_scaled:
    ∀ᶠ g:ℝ in 𝓝[>] 0,(dressedEnergy g-bareEnergy g)/g^6=
      -8*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*t*fermi t*dressingIntegral g t):=by
  have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
  filter_upwards [J,density_first_dressing] with g G H
  have A:=weighted_energy_L1 g (afDensity_L1 g)
  have B:=weighted_energy_L1 g (bare_density_L1 g)
  unfold dressedEnergy bareEnergy
  rw [←mul_sub,←integral_sub A B]
  have E:2*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*afDensity g t-j1Scaled (g*t)*bareDensity g t)/g^6=
      ∫t in Ioi (0:ℝ),(2/g^6)*(j1Scaled (g*t)*afDensity g t-j1Scaled (g*t)*bareDensity g t):=by
    rw [integral_const_mul]
    ring
  rw [E,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  calc _=2*j1Scaled (g*t)*((afDensity g t-bareDensity g t)/g^6):=by ring
       _=_:=by rw [H t];ring

theorem outer_dressing_limit:
    Tendsto (fun g:ℝ=>∫t in Ioi (0:ℝ),j1Scaled (g*t)*t*fermi t*dressingIntegral g t)
      (𝓝[>] 0) (𝓝 (moment 2*log 2*((3/2)*zeta 3))) :=by
  have E:(∫t in Ioi (0:ℝ),t*fermi t*(t*moment 2*log 2))=
      moment 2*log 2*((3/2)*zeta 3):=by
    have R:(fun t:ℝ=>t*fermi t*(t*moment 2*log 2))=fun t=>moment 2*log 2*(t^2*fermi t):=by funext t;ring
    rw [R,integral_const_mul,actual_fermi_second]
  rw [←E]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>2*moment 2*moment 1*(t^2*fermi t))
  · filter_upwards [density_first_dressing] with g H
    have C:Continuous (fun t=>-(1/4)*j1Scaled (g*t)*((afDensity g t-bareDensity g t)/g^6)):=by
      have A:=((afDensity_cont g).sub (bare_density_cont g)).div_const (g^6)
      exact (continuous_const.mul (continuous_j1.comp (continuous_const.mul continuous_id))).mul A
    apply C.aestronglyMeasurable.congr
    apply ae_of_all
    intro t
    change -(1/4)*j1Scaled (g*t)*((afDensity g t-bareDensity g t)/g^6)=j1Scaled (g*t)*t*fermi t*dressingIntegral g t
    rw [H t]
    ring
  · filter_upwards [dressingIntegral_bound] with g G
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have T0:0≤t:=T.le
    have C:0≤fermi t:=by unfold fermi;positivity
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg T0,abs_of_nonneg C]
    have A:|j1Scaled (g*t)|≤1:=j1_bound _
    have B:|dressingIntegral g t|≤2*t*moment 2*moment 1:=by simpa only [abs_of_nonneg T0] using G t
    calc |j1Scaled (g*t)| *t*fermi t*|dressingIntegral g t|≤(1*t*fermi t)*(2*t*moment 2*moment 1):=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A T0) C) B (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_one T0) C)
         _=_:=by ring
  · exact (fermi_weight_L1 2).const_mul _
  · apply ae_of_all
    intro t
    have Z:j1Scaled 0=1:=by
      have M:=j1_deficit 0
      norm_num at M
      linarith
    have A:Continuous (fun g:ℝ=>j1Scaled (g*t)):=continuous_j1.comp (continuous_id.mul continuous_const)
    have L:Tendsto (fun g:ℝ=>j1Scaled (g*t)) (𝓝[>] 0) (𝓝 1):=by
      simpa [Z] using (A.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
    simpa only [one_mul] using (((L.mul_const t).mul_const (fermi t)).mul (actual_inner_limit t))

theorem actual_AF_first_dressing:
    Tendsto (fun g:ℝ=>(dressedEnergy g-bareEnergy g)/g^6) (𝓝[>] 0)
      (𝓝 (-24*log 2*(zeta 3)^2)):=by
  have E:=outer_dressing_limit.const_mul (-8:ℝ)
  have J:(fun g:ℝ=>(dressedEnergy g-bareEnergy g)/g^6)=ᶠ[𝓝[>] 0]
      fun g=>-8*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*t*fermi t*dressingIntegral g t):=energy_difference_scaled
  have F:=E.congr' J.symm
  convert F using 1
  rw [show moment 2=2*zeta 3 by norm_num [moment]]
  ring

-- Actual anomalous dimension density in source Eq.(2.8) units.
theorem actual_AF_physical_four_loop:
    Tendsto (fun g:ℝ=>2*g^2*(dressedEnergy g-bareEnergy g)/g^8) (𝓝[>] 0)
      (𝓝 (-48*log 2*(zeta 3)^2)):=by
  have T:=actual_AF_first_dressing.const_mul (2:ℝ)
  have E:(fun g:ℝ=>2*((dressedEnergy g-bareEnergy g)/g^6))=ᶠ[𝓝[>] 0]
      fun g=>2*g^2*(dressedEnergy g-bareEnergy g)/g^8:=by
    have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
    filter_upwards [J] with g G
    field_simp [(show 0<g from G).ne']
    <;> ring
  convert T.congr' E using 1
  ring

#print axioms actual_AF_first_dressing
#print axioms actual_AF_physical_four_loop
end AdS5CFT4.Perturbative.AF
