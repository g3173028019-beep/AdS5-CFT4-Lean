import AdS5CFT4.Perturbative.AFDressedWeakState

/-! Actual inner dressing convolution weak limit and global
dominating bound. This is the physical all-t integral, rather
than expanding Kd pointwise and integrating an unchecked series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real MeasureTheory Set Filter BES BES.Cusp
open scoped Topology

def dressingIntegral(g t:ℝ):ℝ:=∫s in Ioi (0:ℝ),scaledDress g t s*afDensity g s

theorem scaledDress_cont(g t:ℝ):Continuous (scaledDress g t):=
  ((continuous_Kd g).comp (continuous_const.prodMk continuous_id)).div_const _

theorem dressingIntegral_bound:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀ t:ℝ,|dressingIntegral g t|≤2*|t| *moment 2*moment 1:=by
  have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
  filter_upwards [J,density_weak_bound] with g G H
  intro t
  have E:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),‖scaledDress g t s*afDensity g s‖≤(2*|t| *moment 2)*z s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc _≤(|t| *moment 2)*(2*z s):=mul_le_mul (scaledDress_bound (show 0<g from G).ne' t s) (H s S) (abs_nonneg _) (by positivity [(moment_pos 2 (by decide)).le])
         _=_:=by ring
  have A:=norm_integral_le_of_norm_le (z_L1.const_mul (2*|t| *moment 2)) E
  rw [Real.norm_eq_abs,integral_const_mul,z_int] at A
  exact A

theorem actual_inner_limit(t:ℝ):
    Tendsto (fun g:ℝ=>dressingIntegral g t) (𝓝[>] 0) (𝓝 (t*moment 2*log 2)):=by
  have E:(∫s in Ioi (0:ℝ),t*moment 2*fermi s)=t*moment 2*log 2:=by rw [integral_const_mul,actual_fermi_mass]
  rw [←E]
  unfold dressingIntegral
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun s=>(2*|t| *moment 2)*z s)
  · exact Eventually.of_forall (fun g=>((scaledDress_cont g t).mul (afDensity_cont g)).aestronglyMeasurable)
  · have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
    filter_upwards [J,density_weak_bound] with g G H
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc _≤(|t| *moment 2)*(2*z s):=mul_le_mul (scaledDress_bound (show 0<g from G).ne' t s) (H s S) (abs_nonneg _) (by positivity [(moment_pos 2 (by decide)).le])
         _=_:=by ring
  · exact z_L1.const_mul _
  · exact ae_of_all _ (fun s=>(scaledDress_limit t s).mul (density_to_fermi s))

theorem dressingIntegral_scaled(g t:ℝ):
    dressingIntegral g t=(∫s in Ioi (0:ℝ),Kd g t s*afDensity g s)/g^4:=by
  unfold dressingIntegral scaledDress
  rw [div_eq_mul_inv,mul_comm (∫s in Ioi (0:ℝ),Kd g t s*afDensity g s),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  ring

theorem density_first_dressing:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀ t:ℝ,(afDensity g t-bareDensity g t)/g^6=
      -4*t*fermi t*dressingIntegral g t:=by
  have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
  filter_upwards [J,small_AF_neighborhood.filter_mono nhdsWithin_le_nhds] with g G H
  intro t
  have K:contraction g (afKernel g)<1:=H.trans (by norm_num)
  have N:g≠0:=(show 0<g from G).ne'
  have E:=actual_AF_density g K t
  simp_rw [←density_read g K] at E
  rw [E,bareDensity,dressingIntegral_scaled]
  field_simp [N]
  <;> ring

#print axioms dressingIntegral_bound
#print axioms actual_inner_limit
#print axioms density_first_dressing
end AdS5CFT4.Perturbative.AF
