import AdS5CFT4.Perturbative.NestedGluonEnergyBessel
import AdS5CFT4.Perturbative.AFDressedEnergy

/-! Actual normalized energy of the selected Tr F^L nested
thermodynamic source, including the two-loop weak coefficient.
Source Eq4.35 energy readout is physical input; first and
second coefficients are derived from the integral equation
with genuine DCT on both kernel and outer energy integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology

def nestedEnergy(g:ℝ):ℝ:=2*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*weakDensity g t)
def energyDifference(g t:ℝ):ℝ:=effectiveWeight t*(energyBessel g t-4*j1Scaled (g*t)*t*weakField g t)

theorem actual_energy_density:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀t:ℝ,0≤t→
      (j1Scaled (g*t)*weakDensity g t-effectiveWeight t)/g^2=energyDifference g t:=by
  filter_upwards [actual_weak_equation,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g H G
  intro t T
  rw [H t T]
  unfold energyDifference energyBessel
  field_simp [(show 0<g from G).ne']
  <;> ring

theorem actual_energy_difference:
    ∀ᶠ g:ℝ in 𝓝[>] 0,(nestedEnergy g-3)/g^2=2*(∫t in Ioi (0:ℝ),energyDifference g t):=by
  filter_upwards [actual_energy_density] with g H
  have W:IntegrableOn effectiveWeight (Ioi 0):=by simpa using weight_L1 0
  have M:(∫t in Ioi (0:ℝ),effectiveWeight t)=3/2:=by
    have J:=weight_moment_two 0
    norm_num at J ⊢
    exact J
  have E:(3:ℝ)=2*(∫t in Ioi (0:ℝ),effectiveWeight t):=by rw [M];ring
  unfold nestedEnergy
  rw [E,←mul_sub,←integral_sub (weighted_energy_L1 g (weak_density_L1 g)) W]
  have J:(2*(∫t in Ioi (0:ℝ),j1Scaled (g*t)*weakDensity g t-effectiveWeight t))/g^2=
    2*(∫t in Ioi (0:ℝ),(j1Scaled (g*t)*weakDensity g t-effectiveWeight t)/g^2):=by
    rw [integral_div]
    ring
  rw [J]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun t T=>H t T.le)

theorem energy_integral_limit:
    Tendsto (fun g:ℝ=>∫t in Ioi (0:ℝ),energyDifference g t) (𝓝[>] 0) (𝓝 (-(51/8))) :=by
  have L:(∫t in Ioi (0:ℝ),(-3/2)*(t^2*effectiveWeight t)-3*(t*exp (-t)))= -(51/8):=by
    have A:IntegrableOn (fun t:ℝ=>t*exp (-t)) (Ioi 0):=by simpa using Octagon.expMoment_L1 1
    have J:(∫t in Ioi (0:ℝ),t*exp (-t))=1:=by simpa using Octagon.expMoment 1
    have M:(∫t in Ioi (0:ℝ),t^2*effectiveWeight t)=9/4:=by norm_num [weight_moment_two]
    rw [integral_sub ((weight_L1 2).const_mul (-3/2)) (A.const_mul 3),integral_const_mul,integral_const_mul,M,J]
    norm_num
  rw [←L]
  let C:=effectiveCap 1*4*moment 1
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>4*(t^2*effectiveWeight t)+4*C*(t*effectiveWeight t))
  · exact Eventually.of_forall (fun g=>by
      have A:Continuous (energyBessel g):=(((continuous_j1.comp (continuous_const.mul continuous_id)).mul
        (continuous_bessel0.comp (continuous_const.mul continuous_id))).sub continuous_const).div_const _
      have B:Continuous (weakField g):=Kact_cont (effectiveKernel_cont g) _ (effectiveKernel_bound g) (weak_density_L1 g)
      have W:Continuous effectiveWeight:=by unfold effectiveWeight;fun_prop
      exact (W.mul (A.sub (((continuous_const.mul (continuous_j1.comp (continuous_const.mul continuous_id))).mul continuous_id).mul B))).aestronglyMeasurable)
  · filter_upwards [weak_field_bound] with g H
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have W:0≤effectiveWeight t:=by unfold effectiveWeight;positivity
    have E:0≤t:=T.le
    have C0:0≤C:=by unfold C effectiveCap;positivity [(moment_pos 1 (by decide)).le,fMoment_nonneg 1]
    unfold energyDifference
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg W]
    have J:=abs_sub_le (energyBessel g t) 0 (4*j1Scaled (g*t)*t*weakField g t)
    rw [sub_zero,zero_sub,abs_neg] at J
    have B:|4*j1Scaled (g*t)*t*weakField g t|≤4*t*C:=by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg E,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
      calc _≤4*1*t*C:=mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (j1_bound _) (by norm_num)) E) (H t) (abs_nonneg _) (by positivity)
           _=_:=by ring
    calc _≤effectiveWeight t*(|energyBessel g t|+|4*j1Scaled (g*t)*t*weakField g t|):=mul_le_mul_of_nonneg_left J W
         _≤effectiveWeight t*(4*t^2+4*t*C):=mul_le_mul_of_nonneg_left (add_le_add (energy_bessel_bound _ _) B) W
         _=_:=by ring
  · have A:IntegrableOn (fun t:ℝ=>t*effectiveWeight t) (Ioi 0):=by simpa using weight_L1 1
    exact ((weight_L1 2).const_mul 4).add (A.const_mul (4*C))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have J:=((energy_bessel_limit t).sub (((j1_weak t).const_mul (4*t)).mul (weak_field_limit t))).const_mul (effectiveWeight t)
    have E:effectiveWeight t*(-(3/2)*t^2-4*t*1*(3*(1-fermi t)/4))=
        (-3/2)*(t^2*effectiveWeight t)-3*(t*exp (-t)):=by
      rw [←weight_fermi t]
      ring
    rw [E] at J
    convert J using 1
    funext g
    unfold energyDifference
    ring

theorem actual_gluon_energy_two_loop:
    Tendsto (fun g:ℝ=>(nestedEnergy g-3)/g^2) (𝓝[>] 0) (𝓝 (-(51/4))):=by
  have F:(fun g:ℝ=>(nestedEnergy g-3)/g^2)=ᶠ[𝓝[>] 0] fun g=>2*(∫t in Ioi (0:ℝ),energyDifference g t):=actual_energy_difference
  have E:=(energy_integral_limit.const_mul (2:ℝ)).congr' F.symm
  convert E using 1
  ring

theorem actual_gluon_anomalous_two_loop:
    Tendsto (fun g:ℝ=>(2*g^2*nestedEnergy g-6*g^2)/g^4) (𝓝[>] 0) (𝓝 (-(51/2))):=by
  have J:=actual_gluon_energy_two_loop.const_mul (2:ℝ)
  have E:(fun g:ℝ=>2*((nestedEnergy g-3)/g^2))=ᶠ[𝓝[>] 0] fun g=>(2*g^2*nestedEnergy g-6*g^2)/g^4:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
    field_simp [(show 0<g from G).ne']
    <;> ring
  convert J.congr' E using 1
  ring

#print axioms actual_gluon_energy_two_loop
#print axioms actual_gluon_anomalous_two_loop
end AdS5CFT4.Perturbative.NestedGluon
