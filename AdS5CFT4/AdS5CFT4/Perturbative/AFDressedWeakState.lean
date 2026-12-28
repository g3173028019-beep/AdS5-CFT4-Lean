import AdS5CFT4.Perturbative.AFDressedSolution
import AdS5CFT4.Perturbative.AFDressedFermiMoments
import AdS5CFT4.Perturbative.BESCuspDressingLeading

/-! Controlled small-g branch of the physical source solution.
Extend the branch outside the proved contraction neighborhood
only to speak of a total Lean function; no physical equation
claimed there. Dominated estimates use the true Bose bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real MeasureTheory Set Filter BES BES.Cusp
open scoped Topology BoundedContinuousFunction

def afBranch(g:ℝ):B:=if H:contraction g (afKernel g)<1 then afSolve g H else afSource g
def afDensity(g t:ℝ):ℝ:=zbar t*afBranch g t

theorem branch_read(g:ℝ)(H:contraction g (afKernel g)<1):afBranch g=afSolve g H:=by simp [afBranch,H]
theorem density_read(g:ℝ)(H:contraction g (afKernel g)<1)(t:ℝ):afDensity g t=density g H t:=by simp [afDensity,density,branch_read g H]

theorem afDensity_L1(g:ℝ):IntegrableOn (afDensity g) (Ioi (0:ℝ)):=by
  apply Integrable.congr (thermal_L1 (afBranch g).continuous.measurable ‖afBranch g‖ (fun t=>by
    simpa only [Real.norm_eq_abs] using (afBranch g).norm_coe_le_norm t))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold afDensity
  rw [zbar_actual T]

theorem afDensity_cont(g:ℝ):Continuous (afDensity g):=
  (mean_cont.inv₀ (fun t=>(mean_pos t).ne')).mul (afBranch g).continuous

theorem small_AF_norm:∀ᶠ g:ℝ in 𝓝[>] 0,‖afBranch g‖≤2:=by
  filter_upwards [small_AF_neighborhood.filter_mono nhdsWithin_le_nhds] with g H
  have K:contraction g (afKernel g)<1:=H.trans (by norm_num)
  rw [branch_read g K]
  exact (af_solve_norm g K).trans (by
    apply (div_le_iff₀ (sub_pos.mpr K)).mpr
    linarith)

theorem branch_difference_limit(t:ℝ):
    Tendsto (fun g:ℝ=>afBranch g t-afSource g t) (𝓝[>] 0) (𝓝 0):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g=>2*contraction g (afKernel g)) (Eventually.of_forall (fun g=>abs_nonneg _))
  · filter_upwards [small_AF_neighborhood.filter_mono nhdsWithin_le_nhds] with g H
    have K:contraction g (afKernel g)<1:=H.trans (by norm_num)
    have C:0≤contraction g (afKernel g):=by rw [af_contraction];positivity
    have D:1-contraction g (afKernel g)≥1/2:=by linarith
    have E:= (afBranch g-afSource g).norm_coe_le_norm t
    rw [Real.norm_eq_abs,BoundedContinuousFunction.sub_apply,branch_read g K] at E
    rw [branch_read g K]
    refine E.trans ((af_solve_delta g K).trans ?_)
    apply (div_le_iff₀ (sub_pos.mpr K)).mpr
    nlinarith [mul_nonneg C (sub_nonneg.mpr D)]
  · have F:Continuous (fun g:ℝ=>2*(8*g^4*(moment 1)^2)):=by fun_prop
    simp_rw [af_contraction]
    simpa using (F.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

theorem branch_limit(t:ℝ):Tendsto (fun g:ℝ=>afBranch g t) (𝓝[>] 0) (𝓝 (ratioF t)):=by
  have A:Continuous (fun g:ℝ=>ratioF t*bessel0 (g*t)):=continuous_const.mul
    (continuous_bessel0.comp (continuous_id.mul continuous_const))
  have B:Tendsto (fun g:ℝ=>afSource g t) (𝓝[>] 0) (𝓝 (ratioF t)):=by
    simp_rw [afSource_eval]
    simpa [bessel0_zero] using (A.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  have C:=branch_difference_limit t
  convert C.add B using 1
  · funext g
    ring
  · ring

theorem density_to_fermi(t:ℝ):Tendsto (fun g:ℝ=>afDensity g t) (𝓝[>] 0) (𝓝 (fermi t)):=by
  have D:=(branch_limit t).const_mul (zbar t)
  rw [actual_fermi_factor] at D
  exact D

theorem density_weak_bound:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀ s:ℝ,0<s→|afDensity g s|≤2*z s:=by
  filter_upwards [small_AF_norm] with g H
  intro s S
  unfold afDensity
  rw [zbar_actual S,abs_mul,abs_of_nonneg (z_pos S)]
  have A:= (afBranch g).norm_coe_le_norm s
  rw [Real.norm_eq_abs] at A
  calc _≤z s*2:=mul_le_mul_of_nonneg_left (A.trans H) (z_pos S)
       _=_:=by ring

def scaledDress(g t s:ℝ):ℝ:=Kd g t s/g^4

theorem scaledDress_bound{g:ℝ}(G:g≠0)(t s:ℝ):|scaledDress g t s|≤|t| *moment 2:=by
  have N:0<g^4:=by
    rw [show g^4=(g^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero _ G)
  unfold scaledDress
  rw [abs_div,abs_of_pos N]
  apply (div_le_iff₀ N).mpr
  simpa [mul_assoc,mul_left_comm,mul_comm] using Kd_small g t s

theorem scaledDress_limit(t s:ℝ):
    Tendsto (fun g:ℝ=>scaledDress g t s) (𝓝[>] 0) (𝓝 (t*moment 2)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g=>8*g^2*|t| *((t^2/6+s^2/8)*moment 2+(7/24)*moment 4)) (Eventually.of_forall (fun g=>abs_nonneg _))
  · have J:∀ᶠ g:ℝ in 𝓝[>] 0,g∈Ioi (0:ℝ):=self_mem_nhdsWithin
    filter_upwards [J] with g G
    have A:0<g:=G
    have E:scaledDress g t s-t*moment 2=(Kd g t s-g^4*t*moment 2)/g^4:=by
      unfold scaledDress
      field_simp [A.ne']
      <;> ring
    rw [E,abs_div,abs_of_pos (pow_pos A _)]
    apply (div_le_iff₀ (pow_pos A _)).mpr
    calc _≤8*g^6*|t| *((t^2/6+s^2/8)*moment 2+(7/24)*moment 4):=Kd_leading g t s
         _= (8*g^2*|t| *((t^2/6+s^2/8)*moment 2+(7/24)*moment 4))*g^4:=by ring
  · have F:Continuous (fun g:ℝ=>8*g^2*|t| *((t^2/6+s^2/8)*moment 2+(7/24)*moment 4)):=by fun_prop
    simpa using (F.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

#print axioms branch_limit
#print axioms density_to_fermi
#print axioms scaledDress_limit
end AdS5CFT4.Perturbative.AF
