import AdS5CFT4.Perturbative.QSCGammaPrimeCutContinuous
import AdS5CFT4.Perturbative.QSCShortCutSourceBoundary

/-! Genuine two-bank Γ′ boundary values, for any ℓ¹ negative
Laurent source. The symmetric Γ regular term has the same
continuous value on both banks. The simple pole gives exactly
minus one half the actual Cauchy source readout. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set Metric Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem cut_density_split(g:ℝ)(G:0<g){u w:ℂ}(U:u∈safeStrip)(V:u∈slit g)
    (W:w∈sphere (0:ℂ) 1)(c:ℕ→ℂ):
    gammaDensity g u c w-symDensity g u c w=
      (g:ℂ)/(4*Real.pi*I)*(sourceSeries c w*(w^2-1)/(w*(u-rapidity g w))):=by
  have Wn:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  have W0:w≠0:=norm_pos_iff.mp (by rw [Wn];norm_num)
  have N:u-rapidity g w≠0:=by
    intro E
    exact V ((sub_eq_zero.mp E).symm ▸ unit_maps_cut g G Wn)
  have S:u-rapidity g w∈safeStrip:=by
    change |(u-rapidity g w).im|<1
    rw [Complex.sub_im,circle_rapidity_real g W,sub_zero]
    exact U
  unfold gammaDensity symDensity rapidJac
  rw [show kernel (u-rapidity g w)*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2))-
    symKernel (u-rapidity g w)*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2))=
    (kernel (u-rapidity g w)-symKernel (u-rapidity g w))*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2)) by ring,
    kernel_pole_split S N,add_sub_cancel_left]
  field_simp [W0,N,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero] <;> ring

theorem gamma_near_split(g x:ℝ)(G:0<g){u:ℂ}
    (U:u∈closedBall (x:ℂ) (1/2))(V:u.im≠0)
    (c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    gammaPrime g u c=symGamma g u c-sourceContour g u c/2:=by
  have A:=Complex.abs_im_le_norm (u-(x:ℂ))
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at A
  have B:‖u-(x:ℂ)‖≤1/2:=by simpa [mem_closedBall,dist_eq_norm] using U
  have D:|u.im|<1:=by linarith
  have L:u∈slit g:=fun H=>V H.1
  have O:ContinuousOn (gammaDensity g u c) (sphere 0 1):=by
    obtain ⟨L',R'⟩:=abs_lt.mp D
    by_cases H:0<u.im
    · exact gamma_density_continuous g (k:=0) (by constructor <;>norm_num <;>linarith) c C
    · exact gamma_density_continuous g (k:=-1) (by constructor <;>norm_num <;>linarith [lt_of_le_of_ne (le_of_not_gt H) V]) c C
  have P:=sym_density_fixed_cont g x c C U
  have E:(∮w in C(0,1),gammaDensity g u c w-symDensity g u c w)= -sourceContour g u c/2:=by
    have J:(∮w in C(0,1),gammaDensity g u c w-symDensity g u c w)=
        (g:ℂ)/(4*Real.pi*I)*(∮w in C(0,1),sourceSeries c w*(w^2-1)/(w*(u-rapidity g w))):=by
      rw [←circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr zero_le_one
      intro w W
      exact cut_density_split g G D L W c
    rw [J]
    unfold sourceContour
    ring
  rw [circleIntegral.integral_sub (O.circleIntegrable zero_le_one) (P.circleIntegrable zero_le_one)] at E
  unfold gammaPrime symGamma
  linear_combination E

theorem gammaPrime_upper(g x:ℝ)(G:0<g)(X:|x|<2*g)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    Tendsto (fun u=>gammaPrime g u c) (𝓝[upperSide] (x:ℂ))
      (𝓝 (symGamma g (x:ℂ) c-(conj (upperRoot g x)*sourceSeries c (conj (upperRoot g x)))/2)):=by
  have A: Tendsto (fun u=>symGamma g u c) (𝓝[upperSide] (x:ℂ))
      (𝓝 (symGamma g (x:ℂ) c)):=
    (symGamma_continuous_real g x c C).tendsto.mono_left nhdsWithin_le_nhds
  have B:=actual_source_upper g x G X c C
  apply (A.sub (B.div_const (2:ℂ))).congr'
  have near:∀ᶠ u in 𝓝 (x:ℂ),u∈ball (x:ℂ) (1/2):=Metric.ball_mem_nhds (x:ℂ) (show 0<(1/2:ℝ) by positivity)
  filter_upwards [near.filter_mono (nhdsWithin_le_nhds:𝓝[upperSide] (x:ℂ)≤𝓝 (x:ℂ)),self_mem_nhdsWithin] with u U V
  exact (gamma_near_split g x G (ball_subset_closedBall U) (ne_of_gt V) c C).symm

theorem gammaPrime_lower(g x:ℝ)(G:0<g)(X:|x|<2*g)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    Tendsto (fun u=>gammaPrime g u c) (𝓝[lowerSide] (x:ℂ))
      (𝓝 (symGamma g (x:ℂ) c-(upperRoot g x*sourceSeries c (upperRoot g x))/2)):=by
  have A: Tendsto (fun u=>symGamma g u c) (𝓝[lowerSide] (x:ℂ))
      (𝓝 (symGamma g (x:ℂ) c)):=
    (symGamma_continuous_real g x c C).tendsto.mono_left nhdsWithin_le_nhds
  have B:=actual_source_lower g x G X c C
  apply (A.sub (B.div_const (2:ℂ))).congr'
  have near:∀ᶠ u in 𝓝 (x:ℂ),u∈ball (x:ℂ) (1/2):=Metric.ball_mem_nhds (x:ℂ) (show 0<(1/2:ℝ) by positivity)
  filter_upwards [near.filter_mono (nhdsWithin_le_nhds:𝓝[lowerSide] (x:ℂ)≤𝓝 (x:ℂ)),self_mem_nhdsWithin] with u U V
  exact (gamma_near_split g x G (ball_subset_closedBall U) (ne_of_lt V) c C).symm

#print axioms gamma_near_split
#print axioms gammaPrime_upper
#print axioms gammaPrime_lower
end AdS5CFT4.Perturbative.QSC.GammaPrime
